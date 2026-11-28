"""Verify finite contrasts and the two-plaquette decision with the standard library."""

from fractions import Fraction
from math import asin, ceil, comb, isclose, sqrt


def character(state, mask):
    return (-1) ** ((state & mask).bit_count())


def moments(spins, supports, coupling):
    law = []
    for state in range(2**spins):
        mass = Fraction(1, 2**spins)
        for mask in supports:
            mass *= 1 + coupling*character(state, mask)
        law.append(mass)
    assert min(law) >= 0 and sum(law) == 1
    out = list(law)
    stride = 1
    while stride < len(out):
        for base in range(0, len(out), 2*stride):
            for index in range(base, base+stride):
                left, right = out[index], out[index+stride]
                out[index], out[index+stride] = left+right, left-right
        stride *= 2
    return out


def coefficient(order, dimension):
    t = 2/((dimension-2)**2-2)
    gamma = ((dimension-1)/((dimension-2)**2*(dimension+1))
             + t*t/(2*(1+sqrt(1-t*t))))
    value = sum(comb(order, j)*gamma**j for j in range(order//2+1, order+1))
    if order % 2 == 0:
        value += comb(order, order//2)*gamma**(order//2)/2
    return value


def count_distribution(coupling, visibility, samples):
    mean = coupling*visibility**4
    joint = coupling**2*visibility**6
    probs = [(1-2*mean+joint)/4, (1-joint)/2, (1+2*mean+joint)/4]
    total = [Fraction(1)]
    for _ in range(samples):
        nxt = [Fraction(0)]*(len(total)+2)
        for n, weight in enumerate(total):
            for increment, prob in enumerate(probs):
                nxt[n+increment] += weight*prob
        total = nxt
    assert sum(total) == 1
    return total


def main():
    lam = Fraction(1, 4)
    p, q = 0b0001111, 0b1111000
    table = moments(7, [p, q], lam)
    assert {i: v for i,v in enumerate(table) if v} == {0: 1, p: lam, q: lam, p^q: lam**2}
    for length in (2, 3, 4, 5):
        n = length+3
        windows = [((1 << length)-1) << i for i in range(n-length+1)]
        pos, neg = moments(n, windows, lam), moments(n, windows, -lam)
        assert min(i.bit_count() for i in range(1, 2**n) if pos[i] != neg[i]) == length
        assert pos[(1 << length) | 1] == lam**2
        if length == 4:
            assert min(i.bit_count() for i in range(1, 2**n) if pos[i]) == 2
    d = 16
    a4, a6 = coefficient(4, d), coefficient(6, d)
    necessary = ceil(asin(1/3)**2/((8*a4+a6)/9*asin(9/16)**2))
    assert necessary == 5871
    null = sum(count_distribution(Fraction(0), Fraction(9, 10), 17)[:19])
    signal = sum(count_distribution(lam, Fraction(9, 10), 17)[19:])
    assert min(null, signal) > Fraction(2, 3)
    assert isclose(float(null), 0.69620431936346) and isclose(float(signal), 0.67485857859480)
    print(f'Open plaquettes and signed chain comparisons pass. A4={a4:.12g}; A6={a6:.12g}')
    print(f'Ordinary: at least {necessary} configurations. Switch on 17: null={float(null):.12f}, '
          f'alternative={float(signal):.12f}.')


if __name__ == '__main__':
    main()
