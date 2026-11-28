"""Constructive three-contact direction tests for a Poisson mean of 1/5 per cell.

The Cartesian test uses a chronological quantum memory. Its tester weights are
positive and obey the partial-trace normalization at both intermediate stages.
The magnetic test purifies the normalized projector onto total input spin J <= 1
and uses three parallel forward calls. Both tests end with a binary measurement.

Run python ordinary.py in this directory. NumPy proposes a final observable.
Integer arithmetic checks its operator norm and bounds its achieved trace
distance. Half of one plus that distance is the equal-prior success probability.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, isqrt

import numpy as np

from source import _coupling, paths


Q = 10**13
MEASUREMENT_SCALE = 10**6
MEASUREMENT_DENOMINATOR = MEASUREMENT_SCALE + 200

# At leg n, each row lists probabilities in fifths for the new spin k in
# ascending order. Rows within a parent spin j follow the order in paths(n-1).
CARTESIAN_POLICY = {
    3: {
        0: [[5]],
        1: [[3, 1, 1]],
        2: [[2, 2, 1]],
    },
    5: {
        0: [[5]] * 3,
        1: [[1, 1, 3], [1, 1, 3], [3, 2, 0], [1, 2, 2], [1, 1, 3], [0, 2, 3]],
        2: [[1, 1, 3], [5, 0, 0], [3, 2, 0], [5, 0, 0], [2, 3, 0], [5, 0, 0]],
        3: [[5, 0, 0]] * 3,
        4: [[3, 2, 0]],
    },
}


@lru_cache(None)
def root_floor(value):
    return isqrt(value.numerator * Q**2 // value.denominator)


def cartesian_weights():
    """Weights of the positive normalized tester in each coupled path."""
    weights = {(1,): Fraction(1, 3)}
    for n in range(2, 7):
        next_weights = {}
        for j, parents in paths(n-1).items():
            for row, parent in enumerate(parents):
                children = list(range(abs(j-1), j+2))
                counts = CARTESIAN_POLICY[n][j][row] if n in CARTESIAN_POLICY else None
                if counts is not None:
                    assert len(counts) == len(children) and sum(counts) == 5 and min(counts) >= 0
                for index, k in enumerate(children):
                    value = weights[parent]
                    if counts is not None:
                        value *= Fraction((2*j+1) * counts[index], 5*(2*k+1))
                    next_weights[parent + (k,)] = value
                if counts is not None:
                    # Exactly Tr_new_input Xi_n = Xi_(n-2) tensor I_previous_output.
                    marginal = sum(Fraction(2*k+1, 2*j+1) * next_weights[parent + (k,)]
                                   for k in children)
                    assert marginal == weights[parent]
        weights = next_weights
    return weights


@lru_cache(None)
def coupled_coefficients(j):
    """Exact signed square roots rounded towards zero, in units of 1/Q."""
    words = list(product(range(-1, 2), repeat=6))
    rows = []
    for path in paths(6)[j]:
        row = []
        for word in words:
            sign, radicand = _coupling(path, word)
            row.append(sign * root_floor(radicand))
        rows.append(row)
    return np.array(rows, dtype=object)


def gate_vectors(cartesian):
    """Q-scaled real and imaginary parts of each three-contact Choi vector."""
    half_root = root_floor(Fraction(1, 2))
    imag_omega = root_floor(Fraction(3, 4))
    if cartesian:
        basis_real = np.array([[half_root, 0, 0], [0, 0, Q], [-half_root, 0, 0]], dtype=object)
        basis_imag = np.array([[0, half_root, 0], [0, 0, 0], [0, half_root, 0]], dtype=object)
    else:
        basis_real = np.eye(3, dtype=object) * Q
        basis_imag = np.zeros((3, 3), dtype=object)
    phase_real = [Q, -Q//2, -Q//2]
    phase_imag = [0, imag_omega, -imag_omega]
    dual_spin = np.array([[0, 0, 1], [0, -1, 0], [1, 0, 0]], dtype=object)

    gates = []
    for shift in range(3):
        real = np.zeros((3, 3), dtype=object)
        imag = np.zeros((3, 3), dtype=object)
        for k in range(3):
            earlier = (k-shift) % 3
            left = basis_real[:, k], basis_imag[:, k]
            right = basis_real[:, earlier], basis_imag[:, earlier]
            outer_real = np.outer(left[0], right[0]) + np.outer(left[1], right[1])
            outer_imag = np.outer(left[1], right[0]) - np.outer(left[0], right[1])
            real += phase_real[k]*outer_real - phase_imag[k]*outer_imag
            imag += phase_imag[k]*outer_real + phase_real[k]*outer_imag
        gates.append(((dual_spin @ real.T // Q**2).ravel(), (dual_spin @ imag.T // Q**2).ravel()))

    patterns = list(product(range(3), repeat=3))
    all_real, all_imag = [], []
    for pattern in patterns:
        real, imag = np.array([1], dtype=object), np.array([0], dtype=object)
        for shift in pattern:
            gate_real, gate_imag = gates[shift]
            real, imag = (np.kron(real, gate_real) - np.kron(imag, gate_imag),
                          np.kron(imag, gate_real) + np.kron(real, gate_imag))
        if not cartesian:
            # Couple the three input spins first to apply the J <= 1 projector.
            order = (0, 2, 4, 1, 3, 5)
            real = real.reshape((3,)*6).transpose(order).ravel()
            imag = imag.reshape((3,)*6).transpose(order).ravel()
        all_real.append(real // Q**2)
        all_imag.append(imag // Q**2)
    return np.array(all_real).T, np.array(all_imag).T, patterns


def signed_probabilities(patterns):
    # Condition each independent Poisson count on N <= 12. The common
    # exponential cancels, leaving rational probabilities for the three residues.
    masses = [sum(Fraction(1, 5**n * factorial(n)) for n in range(r, 13, 3)) for r in range(3)]
    probs = [mass/sum(masses) for mass in masses]
    return [probs[a]*probs[b]*probs[c] - probs[-a]*probs[-b]*probs[-c] for a, b, c in patterns]


def final_observable(block):
    """Return an integer observable with norm at most MEASUREMENT_DENOMINATOR."""
    eigenvalues, vectors = np.linalg.eigh(block)
    sign = (vectors * np.where(eigenvalues > 1e-12, 1, -1)) @ vectors.conj().T
    real = np.rint(MEASUREMENT_SCALE*sign.real).astype(np.int64)
    imag = np.rint(MEASUREMENT_SCALE*sign.imag).astype(np.int64)
    assert np.all(real == real.T) and np.all(imag == -imag.T)
    assert max(abs(real).max(), abs(imag).max()) <= MEASUREMENT_SCALE+1 and len(real) < 100
    # Exact infinity-norm bound on the square of this Hermitian observable.
    # The size and entry checks above keep products and row sums below 2^63.
    square_real = real @ real - imag @ imag
    square_imag = imag @ real + real @ imag
    assert np.max(np.sum(abs(square_real) + abs(square_imag), axis=1)) <= MEASUREMENT_DENOMINATOR**2
    return real, imag


def attainable_distance(cartesian):
    gate_real, gate_imag, patterns = gate_vectors(cartesian)
    probabilities = signed_probabilities(patterns)
    weights = cartesian_weights() if cartesian else {
        path: Fraction(int(path[2] <= 1), 10) for group in paths(6).values() for path in group
    }
    if not cartesian:
        assert sum((2*j+1)*len(group) for j, group in paths(3).items() if j <= 1) == 10
    totals = np.zeros(len(patterns), dtype=object)
    magnetizations = np.array([sum(word) for word in product(range(-1, 2), repeat=6)])
    for j, group in paths(6).items():
        coefficients = coupled_coefficients(j)
        assert all(0 <= weights[path] < 16 for path in group)
        roots = np.array([root_floor(weights[path]) for path in group], dtype=object)[:, None]
        columns = []
        block = np.zeros((len(group), len(group)), dtype=complex)
        for m in range(-j, j+1):
            selected = np.flatnonzero(magnetizations == m)
            real = (coefficients[:, selected] @ gate_real[selected])*roots // Q**2
            imag = (coefficients[:, selected] @ gate_imag[selected])*roots // Q**2
            columns.append((real, imag))
            vector = (real.astype(float) + 1j*imag.astype(float))/Q
            block += (vector * np.array(probabilities, dtype=float)) @ vector.conj().T
        obs_real, obs_imag = final_observable(block)
        for real, imag in columns:
            applied_real = obs_real @ real - obs_imag @ imag
            applied_imag = obs_imag @ real + obs_real @ imag
            totals += (real*applied_real + imag*applied_imag).sum(axis=0)

    payoff = sum(Fraction(int(total), 2*MEASUREMENT_DENOMINATOR*Q**2)*weight
                 for total, weight in zip(totals, probabilities))
    # Each gate entry sums three products of bounded factors. Replacing the
    # basis and phases by their Q-scaled approximations costs <15/Q per entry.
    # Three tensor factors cost <50/Q. A coupled-basis coefficient has error
    # <1/Q. Each filtered component sums <=729 terms and its weight root is <4.
    # Including the last floor, 200000/Q bounds the complex component error.
    # True filtered vectors have norm one by tester normalization. The error of
    # an expectation of a contraction is at most 2 e + e^2 for vector error e.
    vector_error = Fraction(27*200000, Q)
    score_error = 2*vector_error + vector_error**2
    # For either hypothesis a geometric bound on Pr(any omitted count) is
    # 3*(1/5)^13/(13!)*(1-1/70)^(-1). Account for both signed laws.
    tail = Fraction(3*70, 69 * 5**13 * factorial(13))
    return payoff - score_error - 2*tail


if __name__ == "__main__":
    cartesian = attainable_distance(True)
    magnetic = attainable_distance(False)
    assert cartesian > Fraction(23935, 100000)
    assert magnetic > Fraction(25085, 100000)
    print(f"Cartesian chronological distance >= {float(cartesian):.9f}, success >= {(1+float(cartesian))/2:.9f}")
    print(f"Magnetic parallel distance >= {float(magnetic):.9f}, success >= {(1+float(magnetic))/2:.9f}")
