"""A posteriori exact integer dual for a spin-one powder with controlled pulses."""
from fractions import Fraction as F
from itertools import permutations, product

import numpy as np


GRID = 2**25
SECTORS = tuple(product((0, 1, -1), repeat=2))
DIMS = (1, 3, 5)
# Positive input filter, in thousandths, in the three total-spin sectors.
FILTERS = np.array([[124, 71, 55], [121, 70, 54], [121, 70, 54],
                    [104, 60, 47], [332, 175, 50], [332, 175, 50],
                    [100, 58, 45], [329, 130, 75], [329, 130, 75]])
EXPECTED_CAP = F(82083, 100000)


def frame_numerators():
    cubic = []
    for coords in permutations(range(3)):
        inversions = sum(coords[i] > coords[j] for i in range(3) for j in range(i + 1, 3))
        for signs in product((-1, 1), repeat=3):
            op = np.eye(3, dtype=np.int64)[list(coords)] @ np.diag(signs)
            if (-1)**inversions * signs[0] * signs[1] * signs[2] == 1:
                cubic.append(op)
    vec = np.array([1, 2, 3])
    separator = np.outer(vec, vec) - 7 * np.eye(3, dtype=np.int64)
    return np.array([a @ separator @ b for a in cubic for b in cubic])


def spin_projectors():
    eye = np.eye(3, dtype=np.int64).ravel()
    swap = np.eye(9, dtype=np.int64).reshape(3, 3, 3, 3).swapaxes(0, 1).reshape(9, 9)
    p0 = 2 * np.outer(eye, eye)
    p1 = 3 * (np.eye(9, dtype=np.int64) - swap)
    return np.array([p0, p1, 6 * np.eye(9, dtype=np.int64) - p0 - p1])


def integer_gram(real, imag):
    n = real.shape[1]
    biggest = int(max(np.abs(real).max(initial=0), np.abs(imag).max(initial=0)))
    assert 2 * n * biggest**2 < 2**62
    mixed = imag @ real.T
    return real @ real.T + imag @ imag.T, mixed - mixed.T


def integer_moments(frames, h, projectors):
    # Each local matrix has denominator 2*7²*15². Only A has a sqrt(3) term.
    ident = np.eye(3)
    vec = np.array([-2-1j, 1+2j, -1-2j])
    basis = 15 * ident - 2 * np.outer(vec, vec.conj())
    g = frames @ basis
    denom = 2 * 7**2 * 15**2
    a0 = g @ np.diag([2, -1, -1]) @ g.conj().transpose(0, 2, 1)
    a1 = g @ np.diag([0, 1j, -1j]) @ g.conj().transpose(0, 2, 1)
    b = 2 * g @ np.roll(ident, h, axis=0) @ g.conj().transpose(0, 2, 1)
    unit = np.broadcast_to(denom * ident, b.shape)
    sqrt3 = float(1_732_050_807_568_877) / 10**15
    assert 1_732_050_807_568_877**2 < 3 * 10**30 < 1_732_050_807_568_878**2
    real_rows, imag_rows = [], []
    for s, (sa, sb) in enumerate(SECTORS):
        bsign = {1: b, -1: b.conj().transpose(0, 2, 1), 0: unit}[sb]
        aparts = (a0, a1) if sa else (unit, np.zeros_like(a1))
        fil = np.einsum('j,jab->ab', FILTERS[s], projectors)
        numerators = []
        for part in aparts:
            if sa == -1:
                part = part.conj().transpose(0, 2, 1)
            paired = np.einsum('gab,gcd->gacbd', part, bsign).reshape(-1, 9, 9)
            num = paired @ fil
            # Gaussian-integer products throughout. Crude intermediate bounds are
            # 3^2*2*105^2 for gDg† and 9*2*(2*22050)^2*6000 < 2^47.
            assert np.all(num.real == np.rint(num.real)) and np.all(num.imag == np.rint(num.imag))
            assert np.max(np.abs(num.real)) < 2**45 and np.max(np.abs(num.imag)) < 2**45
            numerators.append(num)
        physical = (numerators[0] + sqrt3 * numerators[1]) / (denom**2 * 6000)
        # The expression immediately above has absolute rounding error <1e-12
        # per real coordinate from the integer bounds and sqrt(3) interval.
        real_rows.append(np.rint(GRID * physical.real).astype(np.int64).reshape(-1, 81).T)
        imag_rows.append(np.rint(GRID * physical.imag).astype(np.int64).reshape(-1, 81).T)
    return integer_gram(np.vstack(real_rows), np.vstack(imag_rows))


def main():
    assert np.finfo(float).eps == 2**-52
    frames = frame_numerators()
    assert len(frames) == 24**2 and np.all(frames.transpose(0, 2, 1) @ frames == 49*np.eye(3))
    proj = spin_projectors()
    plus = integer_moments(frames, 1, proj)
    minus = integer_moments(frames, -1, proj)
    assert all(int(np.abs(part).max()) < 2**59 for part in (*plus, *minus))
    real, imag = (p - m for p, m in zip(plus, minus))
    scale = 24 * GRID
    approx = (real + 1j * imag) / scale**2
    lam, cols = np.linalg.eigh(approx)
    grams = []
    for sign in (1, -1):
        mask = sign * lam > 0
        factors = cols[:, mask] * np.sqrt(abs(lam[mask])) * scale
        grams.append(integer_gram(np.rint(factors.real).astype(np.int64),
                                  np.rint(factors.imag).astype(np.int64)))
    # The accepted certificate checks integer PSD Gram factors. No accuracy
    # assumption about the eigensolver enters the certified conclusion.
    gr, gi = grams[0]
    hr, hi = grams[1]
    assert all(int(np.abs(part).max()) < 2**59 for part in (gr, gi, hr, hi))
    rr, ri = real - gr + hr, imag - gi + hi
    maximum = int(max(np.abs(rr).max(), np.abs(ri).max()))
    assert 2 * 729 * maximum < 2**62
    residual = F(int((np.abs(rr) + np.abs(ri)).sum(axis=1).max()), scale**2)
    filter_norm2 = sum(F(n * int(k)**2, 1000**2) for row in FILTERS for n, k in zip(DIMS, row))
    assert filter_norm2 < F(11, 10)**2
    # Each 729-component complex amplitude changes by at most 20/GRID in norm:
    # each real coordinate error <=0.51/GRID. Both hypotheses are charged.
    eps = F(20, GRID)
    slack = residual + 2 * (F(22, 10) * eps + eps**2)
    yr = gr + hr
    bounds = []
    for s, row in enumerate(FILTERS):
        sub = yr[s*81:(s+1)*81, s*81:(s+1)*81].reshape(9, 9, 9, 9)
        for j, (rank, weight) in enumerate(zip(DIMS, row)):
            total = sum(int(sub[o, i, o, k]) * int(proj[j, k, i])
                        for o, i, k in product(range(9), repeat=3))
            weight2 = F(int(weight)**2, 1000**2)
            bounds.append((F(total, 6*scale**2) + 9*rank*slack) / (2*rank*weight2))
    certified = max(bounds)
    print('checked frame count', len(frames), 'certificate residual', float(residual))
    print('state discrepancy allowance', float(slack))
    print('certified stationary trace distance <=', float(certified))
    print('stationary success <=', (1 + float(certified))/2)
    assert certified < EXPECTED_CAP


if __name__ == '__main__':
    main()
