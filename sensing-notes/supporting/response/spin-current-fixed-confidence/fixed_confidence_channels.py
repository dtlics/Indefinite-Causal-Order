"""Two fixed spin-one contacts at opposed one-way jump means 3/4.

channel_matrices returns integer numerators for the real center and the
imaginary part of the half difference of the unnormalized Choi matrices, plus
their common denominator. The registers are input, output, input, output in
the real Cartesian vector basis. Each operator-norm error is below 10^-12.
"""
from fractions import Fraction as F
from itertools import product
from math import factorial, isqrt, lcm, prod

import numpy as np


WEIGHTS = {1: F(1, 126), 2: F(8, 2835), 3: F(9, 280), 5: F(125, 4536)}
POINTS = [v for v in product(range(-2, 3), repeat=3)
          if sum(i*i for i in v) in WEIGHTS]
SCALE = 10**16
CHANNEL_ERROR = F(1, 10**12)


def odd_factorial(n):
    return prod(range(n, 0, -2))


def audit_rule():
    # Sign symmetry integrates every monomial with an odd power exactly.
    for e in product(range(5), repeat=3):
        m = sum(e)
        if m <= 4:
            observed = sum(WEIGHTS[sum(i*i for i in v)] *
                           F(prod(x**(2*n) for x, n in zip(v, e)),
                             sum(i*i for i in v)**m) for v in POINTS)
            expected = F(prod(odd_factorial(2*n-1) for n in e),
                         odd_factorial(2*m+1))
            assert observed == expected


def scalar_integers(bias=F(1)):
    # Conditional on total count k, the directions are independent signs.
    assert isinstance(bias, F) and 0 <= bias <= 1
    t, K = F(3, 4), 28
    a_upper = sum((-t)**k/factorial(k) for k in range(K+1))
    a_lower = a_upper-t**(K+1)/factorial(K+1)
    tail = t**(K+1)/factorial(K+1)/(1-t/(K+2))
    forward, backward = t*(1+bias)/2, t*(1-bias)/2
    residue = [F(0), F(0), F(0)]
    for k in range(K+1):
        for m in range(k+1):
            residue[(2*m-k)%3] += (forward**m/factorial(m) *
                                   backward**(k-m)/factorial(k-m))
    pl = [a_lower*x for x in residue]
    ph = [a_upper*(x+tail) for x in residue]
    intervals = [(a_lower, a_upper), (pl[0], ph[0]),
                 (pl[1]-ph[2], ph[1]-pl[2])]
    rounded = [int(lo*SCALE) for lo, hi in intervals]
    for n, (lo, hi) in zip(rounded, intervals):
        assert F(n, SCALE) <= lo <= hi <= F(n+2, SCALE)
    root = isqrt(3*SCALE*SCALE)
    assert root**2 <= 3*SCALE*SCALE < (root+1)**2
    return (*rounded, root)


def channel_matrices(bias=F(1)):
    audit_rule()
    a, p, d, root = scalar_integers(bias)
    M = SCALE
    LCM = lcm(*(w.denominator*k**4 for k, w in WEIGHTS.items()))
    denom = 16*LCM*M**3
    real = np.zeros((81, 81), dtype=object)
    imag = np.zeros((81, 81), dtype=object)
    eye = np.eye(3, dtype=object)
    eye9 = np.eye(9, dtype=object)
    for v in POINTS:
        x, y, z = v
        k = x*x+y*y+z*z
        N = np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]], dtype=object)
        U = np.outer(v, v).astype(object)
        L = 3*U-k*eye
        D = k*eye-U
        ce = np.outer(L, L)+3*k*np.outer(N, N)
        e0 = 2*np.kron(U, U)+np.kron(D, D)+k*np.kron(N, N)
        ae = a*ce+2*(p-a)*e0+(M-p)*(2*k*k*eye9-e0)
        co = np.outer(L, N)+np.outer(N, L)
        edge = np.kron(L, N)+np.kron(N, L)
        w = WEIGHTS[k]
        coeff = w.numerator*(LCM//(w.denominator*k**4))
        real += coeff*M*(np.kron(ae, ae) +
                        3*k*a*a*np.kron(co, co) +
                        k*d*d*np.kron(edge, edge))
        imag += coeff*k*a*d*root*(np.kron(edge, co)-np.kron(co, edge))
    assert np.array_equal(real, real.T)
    assert np.array_equal(imag, -imag.T)
    assert sum(real.diagonal()) == 9*denom
    # Each of a,p,d changes by <=2/M. Conditional jumps E_j are orthogonal
    # projectors; C=|clock><clock| is rank one with eigenvalue 3 inside E_0.
    # The norms of C-E_0, E_0-(I-E_0)/2 and (E_+-E_-)/2 are 2,1,1/2.
    # Changing the three scalars perturbs either contact by <=7/M. Both the
    # exact and scalar-rounded contacts are positive with operator norm <=3.
    assert 0 <= a <= p <= M and 0 <= d <= M-p
    # The tensor product changes by <=42/M. Replacing sqrt(3) in Im Delta
    # only costs <=3/M: each odd clock part has norm <=3, and the odd jump
    # part including d has norm <=1/2. Absolute root error is <1/M.
    assert F(45, M) < CHANNEL_ERROR
    return real, imag, denom


if __name__ == "__main__":
    real, imag, denominator = channel_matrices()
    center = np.array(real/denominator, dtype=float)
    delta = np.array(imag/denominator, dtype=float)
    print("Choi traces", np.trace(center), np.trace(delta))
    print("Maximum imaginary entry", abs(delta).max())
    print("Certified operator error", float(CHANNEL_ERROR))
