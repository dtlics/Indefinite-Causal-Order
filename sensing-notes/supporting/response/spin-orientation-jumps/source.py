"""Certified fixed-point Choi difference for a shuffled single jump in a spin-1 frame.

The six spin-1 legs are input dual, output, repeated in chronological order.
Each key J is an SO(3) sector. Its two arrays give the real and imaginary
parts of the multiplicity matrix in integer units of 1/SCALE. The full
sector operator repeats this matrix 2J+1 times.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import factorial, isqrt, prod

import numpy as np


SCALE = 10**10
_Q = 10**20


@lru_cache(None)
def paths(n):
    """Ordered intermediate-spin paths, grouped by final spin."""
    if n == 1:
        return {1: [(1,)]}
    return {
        k: [path + (k,) for j, group in paths(n - 1).items()
            if abs(j - 1) <= k <= j + 1 for path in group]
        for k in range(n + 1)
    }


@lru_cache(None)
def _cg(j, m, u, k):
    """Sign and exact squared Condon–Shortley coefficient <j,m;1,u|k,m+u>."""
    total = m + u
    if abs(total) > k:
        return 0, Fraction(0)
    radicand = Fraction(
        (2*k + 1) * factorial(k+j-1) * factorial(k-j+1) * factorial(j+1-k),
        factorial(j+k+2),
    )
    radicand *= prod(factorial(z) for z in (k+total, k-total, j+m, j-m, 1+u, 1-u))
    coefficient = Fraction(0)
    for t in range(3):
        args = (t, j+1-k-t, j-m-t, 1+u-t, k-1+m+t, k-j-u+t)
        if min(args) >= 0:
            coefficient += Fraction((-1)**t, prod(factorial(z) for z in args))
    return (coefficient > 0) - (coefficient < 0), radicand * coefficient**2


@lru_cache(None)
def _coupling(path, legs):
    m, sign, radicand = legs[0], 1, Fraction(1)
    for j, k, u in zip(path, path[1:], legs[1:]):
        local_sign, local_radicand = _cg(j, m, u, k)
        if local_sign == 0:
            return 0, Fraction(0)
        m += u
        sign *= local_sign
        radicand *= local_radicand
    return sign, radicand


@lru_cache(None)
def _root_floor(r):
    """Integer lower approximation to Q sqrt(r), with error less than one."""
    return isqrt((r.numerator * _Q**2) // r.denominator)


@lru_cache(None)
def _basis_column(j, cartesian):
    # Each term is (magnetic row, power of i, squared real amplitude).
    if not cartesian:
        return ((j, 0, Fraction(1)),)
    half = Fraction(1, 2)
    if j == 0:
        return ((0, 0, half), (2, 2, half))
    if j == 1:
        return ((0, 1, half), (2, 1, half))
    return ((1, 0, Fraction(1)),)


@lru_cache(None)
def _gate_terms(shift, cartesian):
    # (Y G^T)_{dual,out}, where Y has anti-diagonal entries +1,-1,+1.
    # Each amplitude is i^q omega^p sqrt(r), omega=exp(2 pi i/3).
    terms = []
    for j in range(3):
        end = (j + shift) % 3
        for inp, phase_i, r_i in _basis_column(j, cartesian):
            for out, phase_o, r_o in _basis_column(end, cartesian):
                sign_phase = 2 if inp == 1 else 0
                terms.append(((1-inp, out-1), (phase_o-phase_i+sign_phase) % 4,
                              end, r_i*r_o))
    return terms


@lru_cache(None)
def _complex_root(r, i_phase, omega_phase):
    if omega_phase == 0:
        real, imag = _root_floor(r), 0
    else:
        real = -_root_floor(r/4)
        imag = (1 if omega_phase == 1 else -1) * _root_floor(3*r/4)
    # Multiplication by i^k only permutes and negates the integer components.
    return ((real, imag), (-imag, real), (-real, -imag), (imag, -real))[i_phase]


def _vectors(orientation, cartesian):
    """Fixed-point multiplicity columns, one per singleton position and M."""
    sectors = paths(6)
    both = {k: np.zeros((len(group), 3*(2*k+1), 2), dtype=object)
            for k, group in sectors.items()}
    for pos in range(3):
        gates = [_gate_terms(orientation if i == pos else 0, cartesian) for i in range(3)]
        for word in product(*gates):
            legs = tuple(z for pair, _, _, _ in word for z in pair)
            m = sum(legs)
            i_phase = sum(q for _, q, _, _ in word) % 4
            omega_phase = sum(p for _, _, p, _ in word) % 3
            r = prod(term[3] for term in word)
            for k, group in sectors.items():
                if abs(m) > k:
                    continue
                column = pos*(2*k+1) + m+k
                for row, path in enumerate(group):
                    sign, cg_r = _coupling(path, legs)
                    if sign:
                        re, im = _complex_root(cg_r*r, i_phase, omega_phase)
                        both[k][row, column, 0] += sign*re
                        both[k][row, column, 1] += sign*im
    return both


def _gram(v):
    re, im = v[:, :, 0], v[:, :, 1]
    return re @ re.T + im @ im.T, im @ re.T - re @ im.T


def _rounded(v, denominator):
    # Round odd symmetric about zero, including exact half-integers.
    return np.array([[(1 if z >= 0 else -1) * ((2*abs(z)*SCALE + denominator)
                     // (2*denominator)) for z in row] for row in v], dtype=np.int64)


@lru_cache(None)
def difference(cartesian: bool):
    """Return {J: (integer real block, integer imaginary block)}.

    A path coefficient is the exact signed square root of a Fraction. Each
    component of a primitive word term is truncated within 1/Q. At most 9^3
    terms contribute per coupled vector component, so its complex error is
    below 1100/Q. Its exact modulus is at most sqrt(27) by normalization
    of the coupling transform and of the three unnormalized unitary kets.
    Thus a product entry differs by less than 13*1100/Q. Each of the two
    Gram sums is an average over 3(2J+1) columns. Rounding the two real
    components of their difference adds less than 1/SCALE in complex modulus.
    The operator-norm error of each returned block is consequently at most
    40*(28600/Q + 1/SCALE) < 1e-7; 40 is the largest spin multiplicity.
    """
    plus = _vectors(1, cartesian)
    minus = _vectors(-1, cartesian)
    blocks = {}
    assert max(map(len, paths(6).values())) == 40
    for k in paths(6):
        re_p, im_p = _gram(plus[k])
        re_m, im_m = _gram(minus[k])
        denominator = 3 * (2*k+1) * _Q**2
        blocks[k] = (_rounded(re_p-re_m, denominator), _rounded(im_p-im_m, denominator))
    return blocks
