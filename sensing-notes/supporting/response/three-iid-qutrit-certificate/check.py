"""Certify three chronological uses by integer arithmetic. Requires NumPy and SciPy."""

from fractions import Fraction
from itertools import product
from math import sqrt
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_three_kick_parallel import exact_twirl


def partial_trace(a):
    size = len(a) // 3
    return a.reshape(size, 3, size, 3).trace(axis1=1, axis2=3)


def charged_blocks(n):
    labels = {}
    for index, digits in enumerate(product(range(3), repeat=n)):
        charge = tuple(sum((-1)**j for j, k in enumerate(digits) if k == v) for v in range(3))
        labels.setdefault(charge, []).append(index)
    return labels.values()


def certify_positive(real, imag, n):
    """An integer factor plus a diagonally dominant Hermitian remainder certifies each block."""
    assert np.array_equal(real, real.T) and np.array_equal(imag, -imag.T)
    covered = np.zeros(real.shape, dtype=bool)
    for indices in charged_blocks(n):
        block = np.ix_(indices, indices)
        covered[block] = True
        r, s = real[block], imag[block]
        a = r.astype(float) + 1j*s
        margin = np.linalg.eigvalsh(a)[0] / 2
        assert margin > 0
        # The floating-point calculation only proposes a factor. All inequalities below use Python integers.
        factor = np.linalg.cholesky(a - np.eye(len(a))*margin)
        scale = 1 << 28
        u = np.rint(scale*factor.real).astype(np.int64).astype(object)
        v = np.rint(scale*factor.imag).astype(np.int64).astype(object)
        residual_r = r.astype(object)*scale**2 - u@u.T - v@v.T
        residual_i = s.astype(object)*scale**2 - v@u.T + u@v.T
        diagonal = residual_r.diagonal()
        # |x|+|y| upper bounds |x+iy|, so real integer comparisons suffice.
        off_diagonal = (np.abs(residual_r) + np.abs(residual_i)).sum(axis=1) - abs(diagonal)
        assert all(a > b for a, b in zip(diagonal, off_diagonal))
    assert np.all(real[~covered] == 0) and np.all(imag[~covered] == 0)


def certify_real(a, n):
    certify_positive(a, np.zeros_like(a), n)


def main():
    m = exact_twirl()
    assert np.array_equal(m, -m.T)
    with np.load(HERE / 'witnesses.npz', allow_pickle=False) as w:
        x3, x5, q = w['x3'], w['x5'], w['q']
        pk, dk, cap = (int(w[key]) for key in ('pK', 'dK', 'cap'))
        y, b, a = w['top'], w['mid'], w['bottom']
    identity = np.eye(3, dtype=np.int64)
    # All array entries and sums in these small trace operations fit in int64.
    assert pk % 3 == 0 and all(np.max(abs(x)) < 2**40 for x in (m,x3,x5,q,y,b,a))
    assert np.array_equal(partial_trace(x3), np.eye(9, dtype=np.int64)*(pk//3))
    assert np.array_equal(partial_trace(x5), np.kron(x3, identity))
    # Conjugation supplies positivity for the other outcome. Their sum is the normalized tester.
    certify_positive(np.kron(x5, identity), q, 6)
    # Y +/- iM, then the upper three causal inequalities, in units sqrt(3)/(720 dk).
    certify_positive(y, dk*m, 6)
    certify_real(np.kron(b, identity) - partial_trace(y), 5)
    certify_real(np.kron(a, identity) - partial_trace(b), 3)
    certify_real(cap*identity - partial_trace(a), 1)
    # For Hermitian iQ and iM, Tr[(iQ)(iM)] is the ordinary entrywise real inner product.
    pairing=sum(int(u)*int(v) for u,v in zip(q.ravel(),m.ravel()))
    lower = Fraction(pairing, 1440*pk)
    upper = Fraction(cap, 1440*dk)
    assert 3*lower**2 > Fraction(7886737, 10**7)**2
    assert 3*upper**2 < Fraction(7887180, 10**7)**2
    # At the optimal contact mixture the raw TV is this conditional distance divided by 2sqrt(3).
    print('Certified conditional distance', sqrt(3)*float(lower), sqrt(3)*float(upper))
    print('Certified equal-prior ordinary success', float(Fraction(1,2)+lower/4),float(Fraction(1,2)+upper/4))


if __name__ == '__main__':
    main()
