"""Reproduce spectral doublet comparisons. Requires NumPy and SciPy."""

from math import asin, ceil, cos, log, log1p, sin, sqrt

import numpy as np
from scipy.stats import binom


def program_overlap(dimension):
    d = dimension
    return ((1 - 2 / (d * (d - 2))) ** -2 + (2 / ((d - 2) ** 2 - 2)) ** 2) ** -0.5


def quantum_fisher(state, derivative):
    values, vectors = np.linalg.eigh(state)
    tangent = vectors.conj().T @ derivative @ vectors
    sums = values[:, None] + values[None, :]
    keep = sums > 1e-13
    return float(np.sum(2 * abs(tangent[keep]) ** 2 / sums[keep]))


def programs(q):
    return {s: np.array([sqrt(1 - q), s * sqrt(q)]) for s in (-1, 1)}


def test_parity(d):
    q = (1 - program_overlap(d)) / 2
    w = 2 * q * (1 - q)
    alpha = w / (1 - w)
    conditional = {}
    vectors = programs(q)
    for t in (-1, 1):
        state = np.zeros((4, 4))
        for s in (-1, 1):
            vector = np.kron(vectors[s], vectors[s * t])
            state += np.outer(vector, vector) / 2
        conditional[t] = state
    for correlation in (-0.4, 0.0, 0.25, 0.6):
        tangent = (conditional[1] - conditional[-1]) / 2
        state = (conditional[1] + conditional[-1]) / 2 + correlation * tangent
        np.testing.assert_allclose(quantum_fisher(state, tangent), alpha / (1 - correlation**2))

    # Each tone phase is uniform. Exact trigonometric quadrature checks the
    # simultaneous doublet, with total power held fixed and independent phases.
    phase = 2 * np.pi * np.arange(24) / 24
    first, second = np.meshgrid(phase, phase)
    amplitude = 1 / sqrt(2)
    def doublet_bias(time):
        return amplitude / sqrt(2) * (np.cos(first + (2*np.pi + 0.5)*time)
                                      + np.cos(second + (2*np.pi - 0.5)*time))
    correlation0 = amplitude**2 / 2
    correlation1 = correlation0 * cos(0.5)
    np.testing.assert_allclose(np.mean(doublet_bias(0) * doublet_bias(1)), correlation1)
    assert np.max(np.abs(doublet_bias(0))) <= 1 + 1e-14
    for half_gap in (0., 0.28, 0.5):
        power, decay = .37, .91
        first, second, third = [power * decay**k * cos(k * half_gap) for k in (1, 2, 3)]
        np.testing.assert_allclose(first * third - second**2,
                                   -power**2 * decay**4 * sin(half_gap)**2, atol=1e-15)
    v = 0.90
    blocks, threshold = 1189, 708
    null_error = binom.cdf(threshold - 1, blocks, (1 + v**2 * correlation0) / 2)
    alt_error = binom.sf(threshold - 1, blocks, (1 + v**2 * correlation1) / 2)
    assert max(null_error, alt_error) < 1/3
    angle = abs(asin(correlation0) - asin(correlation1))
    bound = ceil(4 * asin(1/3)**2 / (alpha * angle**2))
    assert bound == 924064
    print(f"Weak field, {blocks} two-kick bursts: errors {null_error:.6f}, {alt_error:.6f}; "
          f"ordinary lower bound {bound:,}; parity information fraction {alpha:.10f}.")


def test_dark(d):
    overlap = program_overlap(d)
    ceiling = 1 - overlap**2
    beta = d / (d + 1)
    bright, dim = sqrt(1 - beta), sqrt(beta) / d
    flag = bright**2 + dim**2
    achieved = 4 / (d + 1)**2
    states = {s: np.outer([bright, s*dim], [bright, s*dim]) / flag for s in (-1, 1)}
    for p in (0.002, 0.1, 0.5, 0.73):
        information = flag * quantum_fisher((1-p)*states[1] + p*states[-1], states[-1] - states[1])
        np.testing.assert_allclose(information * p * (1-p), achieved)
    null_vector = np.array([dim, -bright]) / sqrt(flag)
    np.testing.assert_allclose(flag * null_vector @ states[1] @ null_vector, 0, atol=1e-15)
    np.testing.assert_allclose(flag * null_vector @ states[-1] @ null_vector, achieved)
    assert achieved < ceiling
    gap_t = 0.40
    p = sin(gap_t / 4)**2
    switched = ceil(log(1/3) / log1p(-p))
    ordinary = ceil(log(8/9) / log1p(-ceiling * p))
    assert (switched, ordinary) == (110, 11723)
    print(f"Dark sign, gap*T={gap_t:.2f}: p={p:.9f}; information fractions "
          f"[{achieved:.9f}, {ceiling:.9f}]; {switched} switched; >= {ordinary:,} ordinary.")

    # A common nuisance centroid rotates both independent photons identically.
    swap = np.eye(4)[[0, 2, 1, 3]]
    projector = (np.eye(4) - swap) / 2
    def packet(center):
        pair = [np.array([1, np.exp(1j*(center + s*gap_t/2))]) / sqrt(2) for s in (-1, 1)]
        return sum(np.outer(psi, psi.conj()) for psi in pair) / 2
    for center in (0., 0.72, 1.77):
        probability = np.trace(projector @ np.kron(packet(center), packet(center))).real
        np.testing.assert_allclose(probability, sin(gap_t/2)**2 / 4)


if __name__ == "__main__":
    test_parity(64)
    test_dark(64)
