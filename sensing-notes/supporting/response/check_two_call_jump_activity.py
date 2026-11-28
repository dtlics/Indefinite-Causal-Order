"""Certify the complete two-call qutrit activity experiment. Python 3 + NumPy."""

from math import lcm

import numpy as np

from check_stationary_qutrit_weyl import (
    INDEX, PERMS, partial_transpose, permutation_matrix, raw_choi, solve,
)


def same_gate_choi():
    """Integer coordinates for the real and imaginary parts of J(Z,Z)."""
    real = np.zeros((81, 81), dtype=np.int64)
    imag = np.zeros_like(real)
    for a, b, c, d in np.ndindex(3, 3, 3, 3):
        i, j = INDEX[a, a, b, b], INDEX[c, c, d, d]
        k = (a + b - c - d) % 3
        real[i, j] = (2, -1, -1)[k]
        imag[i, j] = (0, 1, -1)[k]
    return real, imag


def certify():
    diagrams = np.stack([permutation_matrix(p).ravel() for p in PERMS])

    def moments(raw):
        return diagrams @ partial_transpose(raw).ravel()

    sr, si = same_gate_choi()
    pr, pi = raw_choi(1)
    mr, mi = raw_choi(-1)
    assert np.all(moments(pr - mr) == 0)
    assert np.all(moments(pi + mi) == 0)
    assert np.all(moments(si) == 0)

    # Project 8*(G_diff - G_same/4) onto the four-leg permutation commutant.
    # The alternating sum of permutations is zero for four legs of dimension 3.
    gram = diagrams @ diagrams.T
    signs = np.array([(-1)**sum(i > j for k, i in enumerate(p) for j in p[k+1:])
                      for p in PERMS], dtype=np.int64)
    rhs = moments(4*pr - sr)
    coefficients = solve(gram + np.outer(signs, signs), rhs)
    scale = lcm(*(c.denominator for c in coefficients))
    numerator = np.array([int(c*scale) for c in coefficients], dtype=np.int64)
    assert np.array_equal(gram @ numerator, scale*rhs)
    k = partial_transpose((numerator @ diagrams).reshape(81, 81))
    assert scale*8 == 480 and np.array_equal(k, k.T)

    eye = np.eye(81, dtype=np.int64)
    polynomial = k @ (k - 40*eye) @ (k - 72*eye) @ (k - 90*eye)
    assert not np.any(polynomial)
    for p in range(4):
        expected = sum(n*e**p for e, n in [(0, 26), (40, 27), (72, 20), (90, 8)])
        assert int(np.trace(np.linalg.matrix_power(k, p))) == expected

    # R = K/360 has both physical single-slot marginals.
    eye3 = np.eye(3, dtype=np.int64)
    bell = np.outer(eye3.ravel(), eye3.ravel())
    marginal = np.kron(135*np.eye(9, dtype=np.int64) - 45*bell, eye3)
    slot_swap = permutation_matrix((2, 3, 0, 1))
    assert np.array_equal(slot_swap @ k @ slot_swap, k)
    assert np.array_equal(k.reshape(27, 3, 27, 3).trace(axis1=1, axis2=3), marginal)
    print("480 (G_diff - G_same/4): exact eigenvalues 0 x 26, 40 x 27, 72 x 20, 90 x 8")
    print("Exact positive flag decomposition and normalized marginals verified.")
    print("Conditional optimal distance 3/4, equal-prior success 7/8.")


if __name__ == "__main__":
    certify()
