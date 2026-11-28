"""Exact integer unitary heat-generator construction for a fourth moment.

Numerical matrix exponential uses NumPy and SciPy. Point-pair jump/Brownian
coincidences and the elementary analytic bounds in check_fluctuations.py
provide independent checks. No stochastic simulation is used.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import exp, log
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import expm_multiply

from check_fluctuations import haar_variance, point_gap, qubit_exact


def partitions(dimension):
    def extend(labels, blocks):
        if len(labels) == 8:
            if Counter(labels[:4]) == Counter(labels[4:]):
                yield tuple(labels)
            return
        for value in range(min(blocks + 1, dimension)):
            yield from extend(labels + [value], max(blocks, value + 1))
    return list(extend([], 0))


def pattern(labels):
    lookup = {}
    return tuple(lookup.setdefault(v, len(lookup)) for v in labels)


def generator_times_d(d):
    states = partitions(d)
    labels = {state: j for j, state in enumerate(states)}
    matrix = np.zeros((len(states), len(states)), dtype=np.int64)
    initial = np.zeros(len(states), dtype=np.int64)
    for row, state in enumerate(states):
        # For X(0)=S0 tensor S0, the two rows have labels (a,a,b,b).
        initial[row] = (state[0] == state[1] and state[2] == state[3]
                        and state[:4] == state[4:])
        matrix[row, row] -= 4 * d
        for a, b in list(combinations(range(4), 2)) + list(combinations(range(4, 8), 2)):
            candidate = list(state)
            candidate[a], candidate[b] = candidate[b], candidate[a]
            matrix[row, labels[pattern(candidate)]] -= 1
        blocks = max(state) + 1
        for a in range(4):
            for b in range(4, 8):
                if state[a] != state[b]:
                    continue
                for new in range(min(d, blocks + 1)):
                    candidate = list(state)
                    candidate[a] = candidate[b] = new
                    copies = d - blocks if new == blocks else 1
                    matrix[row, labels[pattern(candidate)]] += copies
    contraction = np.zeros(len(states), dtype=np.int64)
    contraction[labels[(0,) * 8]] = d
    contraction[labels[(0, 0, 1, 1) * 2]] = d * (d - 1)
    return matrix, initial, contraction


def point_coincidences(d, r):
    m, start, end = generator_times_d(d)
    time = -log(r) / (2 * (1 + 1 / d))
    # Conditional dark probability is (1-Y)/2.
    smooth_second = float(end @ expm_multiply(csr_matrix(m) * (time/d), start)) / d**2
    mu = 2 / (d + 1)
    first = mu + (1 - mu) * r
    haar_second = mu**2 + float(haar_variance(d))
    reset_second = r + (1 - r) * haar_second
    common = 1 - 2 * first
    p_reset, p_smooth = (common + reset_second) / 4, (common + smooth_second) / 4
    assert p_reset - p_smooth >= point_gap(d, r) - 1e-12
    if d == 2:
        assert abs(p_reset - p_smooth - qubit_exact(r)) < 1e-12
    return p_reset, p_smooth


def certify_four_mode_spectrum():
    """Prove the finite-dimensional heat expansion on its cyclic subspace."""
    matrix, start, end = (a.astype(object) for a in generator_times_d(4))
    rates = [0, 10, 16, 18, 20, 22, 28]
    certified = {}
    for k in rates:
        vector, denominator = start.copy(), 1
        for j in rates:
            if j != k:
                vector = matrix @ vector + j * vector
                denominator *= j - k
        assert not any(matrix @ vector + k * vector)
        certified[k] = Fraction(int(end @ vector), 16 * denominator)
    assert sum(certified.values()) == 1
    return certified


if __name__ == "__main__":
    weights = certify_four_mode_spectrum()
    print("Exact d=4 smooth E[Y^2] weights for r^(k/10):", weights)
    for d in (2, 3, 4, 8, 16, 32, 64):
        reset, smooth = point_coincidences(d, 0.5)
        delta = reset - smooth
        print(f"d={d:2d}   reset={reset:.9f}   smooth={smooth:.9f}   "
              f"point gap={delta:.9f}   four-time gap={exp(-0.4)*delta:.9f}")
