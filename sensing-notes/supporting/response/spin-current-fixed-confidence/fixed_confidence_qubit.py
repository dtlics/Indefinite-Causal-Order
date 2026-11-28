"""Rational bounds on product-qubit Helstrom success via the Schur decomposition."""

from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt

import numpy as np


ENTRY_SCALE = 2**32
VECTOR_SCALE = 2**24


def ceil_sqrt(n):
    x = isqrt(n)
    return x + (x*x != n)


def gram_error(vectors):
    gram = vectors.T @ vectors
    gram -= np.eye(gram.shape[0], dtype=np.int64) * VECTOR_SCALE**2
    return int(max(np.sum(abs(gram), axis=1)))


def norm_bounds(block):
    """Bound the norm of a positive-entry rational square-root matrix.

    Each integer entry is a floor after multiplying by ENTRY_SCALE.
    SVD proposes witnesses. Only exact integer inequalities enter the bounds.
    """
    if block.shape[0] > block.shape[1]:
        block = block.T
    rows, cols = block.shape
    if not rows:
        return Fraction(0), Fraction(0)
    left, _, vh = np.linalg.svd(block.astype(float), full_matrices=False)
    u = np.rint(left * VECTOR_SCALE).astype(np.int64)
    v = np.rint(vh.T * VECTOR_SCALE).astype(np.int64)
    maxint = 2**63 - 1
    assert max(int(abs(u).max()), int(abs(v).max())) <= VECTOR_SCALE
    # These tests cover every integer NumPy product and absolute row sum below.
    assert rows * int(block.max()) * VECTOR_SCALE <= maxint
    assert cols * rows * VECTOR_SCALE**2 + VECTOR_SCALE**2 <= maxint
    left_err, right_err = gram_error(u), gram_error(v)
    assert left_err < VECTOR_SCALE**2
    projected = u.T @ block
    sum_row_norm = sum(ceil_sqrt(sum(int(z)**2 for z in row)) for row in projected)
    minimum_scale = isqrt(VECTOR_SCALE**2-left_err)
    upper = Fraction(sum_row_norm, ENTRY_SCALE * minimum_scale)

    witness_inner = sum(int(a)*int(b) for a,b in zip(projected.flat, v.T.flat))
    upper_witness_norm = ceil_sqrt((VECTOR_SCALE**2 + left_err)
                                   * (VECTOR_SCALE**2 + right_err))
    lower = Fraction(abs(witness_inner), ENTRY_SCALE * upper_witness_norm)
    rounding = Fraction(rows * ceil_sqrt(cols), ENTRY_SCALE)
    return max(0, lower - rounding), upper + rounding


@lru_cache(maxsize=None)
def schur_block(k, entries):
    """Return the integer sector trace and bounds for its normalized parity block."""
    a, b, d = entries
    det = a*d-b*b
    prev, trace = 0, 1
    for _ in range(k):
        prev, trace = trace, (a+d)*trace-det*prev

    block = np.zeros(((k+2)//2, (k+1)//2), dtype=np.int64)
    choose = [comb(k, i) for i in range(k+1)]
    column = [choose[i] * a**(k-i) * b**i for i in range(k+1)]
    for j in range(k+1):
        if j % 2:
            for i in range(0, k+1, 2):
                square = (column[i]*ENTRY_SCALE)**2 * choose[j]
                floored = isqrt(square // (choose[i] * trace**2))
                assert 0 <= floored <= ENTRY_SCALE
                block[i//2,j//2] = floored
        # The coefficients of the next column are obtained by polynomial division.
        # (a+bz) P_{j+1}(z) = (b+dz) P_j(z).
        if j < k:
            old, column = column, []
            for i in range(k+1):
                term = b*old[i] + (d*old[i-1]-b*column[i-1] if i else 0)
                val, rem = divmod(term, a)
                assert rem == 0
                column.append(val)
    return trace, *norm_bounds(block)


def program_success_bounds(n, entries=(1700, 171, 300)):
    """Bound optimal success for n copies of [[a,±b],[±b,d]]/(a+d)."""
    a, b, d = entries
    assert n >= 0 and a > 0 and d > 0 and a*d > b*b and b >= 0
    det = a*d-b*b
    total = Fraction(0)
    low = high = Fraction(1, 2)
    for pairs in range(n//2+1):
        k = n-2*pairs
        t, lo, hi = schur_block(k, entries)
        multiplicity = comb(n, pairs) - (comb(n, pairs-1) if pairs else 0)
        weight = Fraction(multiplicity * det**pairs * t, (a+d)**n)
        total += weight
        low += weight*lo
        high += weight*hi
    assert total == 1 and high-low < Fraction(1, 50000)
    return low, high


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packets", type=int, nargs="*", default=[44, 45, 72, 74, 143, 150])
    for n in parser.parse_args().packets:
        lo, hi = program_success_bounds(n)
        # Print outward-rounded endpoints to eight decimal places.
        scale = 10**8
        lower = lo.numerator*scale // lo.denominator
        upper = -(-hi.numerator*scale // hi.denominator)
        print(f"{n} packets give [{lower//scale}.{lower%scale:08d}, "
              f"{upper//scale}.{upper%scale:08d}]")
