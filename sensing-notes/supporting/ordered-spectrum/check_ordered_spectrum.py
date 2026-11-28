"""Exact small-register and finite probability checks. Standard library only."""

from fractions import Fraction as F
from itertools import combinations
from math import comb, exp, factorial, log, sqrt


def apply_factor(poly, left, right, both):
    out = {}
    for (i, j), val in poly.items():
        for di, dj, coeff in ((0, 0, 1), (1, 0, left), (0, 1, right), (1, 1, both)):
            key = i + di, j + dj
            out[key] = out.get(key, 0) + val * coeff
    return out


def number_distribution(weights, means, q):
    polynomial = {(0, 0): 1}
    for w, mean in zip(weights, means):
        polynomial = apply_factor(polynomial, w * mean, w * mean, w**2 * q)
    size = len(weights)
    binomial_moments = [factorial(k) * polynomial[k, k] for k in range(size + 1)]
    return [sum((-1) ** (k - n) * comb(k, n) * binomial_moments[k]
                for k in range(n, size + 1)) for n in range(size + 1)]


def annihilation_check(weights, means, q):
    """Compute binomial moments with the collective annihilator on bit strings."""
    size = len(weights)

    def subset_product(values, mask):
        product = F(1)
        for index, value in enumerate(values):
            if mask & (1 << index):
                product *= value
        return product

    def rho(i, j):
        both, neither, offdiag = (i & j).bit_count(), size - (i | j).bit_count(), i ^ j
        return q**both * (1 - q)**neither * subset_product(means, offdiag)

    moments = [F(0)] * (size + 1)
    for retained in range(1 << size):
        available = [i for i in range(size) if not (retained & (1 << i))]
        for k in range(len(available) + 1):
            removed = [sum(1 << i for i in subset) for subset in combinations(available, k)]
            for left in removed:
                for right in removed:
                    moments[k] += (factorial(k) * subset_product(weights, left)
                                   * subset_product(weights, right)
                                   * rho(retained | left, retained | right))
    return moments


def check_exact_registers():
    q = F(1, 32)
    one_tone = [F(1, 16), F(-1, 16)] * 2
    sparse = [F(1, 16), F(1, 32), F(-1, 32), F(-1, 16)]
    for means in (one_tone, sparse):
        for signs in ((1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1)):
            weights = [F(s, 2) for s in signs]
            mu = sum(w * x for w, x in zip(weights, means))
            dist = number_distribution(weights, means, q)
            assert min(dist) >= 0 and sum(dist) == 1
            moments = annihilation_check(weights, means, q)
            for k in range(5):
                assert moments[k] == sum(comb(n, k) * p for n, p in enumerate(dist))
            assert moments[1] - mu**2 == q - sum(x**2 for x in means) / 4
            if mu == 0:
                for k in range(1, 5):
                    tail = sum(dist[k:])
                    assert tail <= 2 * (2*q/(1 + 2*q))**k
                    if means == one_tone:
                        assert tail <= q**k


def entropy(p):
    return -p * log(p) - (1-p) * log(1-p)


def check_finite_examples():
    d, n, a, h, threshold = 16, 65536, 0.5, 0.75, 4
    q, c = 1/(2*d*d), 1/(2*d)
    s = n*c*c*a*a
    count_mean = h*s
    dark = (n-1)*(h*q)**threshold
    miss = exp(-count_mean)*sum(count_mean**k/factorial(k) for k in range(threshold))
    tv = sqrt(h*(q-c*c*a*a))
    sign = exp(-2*(1-h)*s/(1+2*(1-h)*q))
    print(f'One-sweep d={d}, M=N={n}, a={a}, S={s:g}, r={threshold}')
    print(f'wrong={dark:.9f}, Poisson miss={miss:.9f}, TV={tv:.9f}, sign={sign:.9f}')
    print(f'certified worst-case success >= {1-dark-miss-tv-sign:.9f}')
    assert 1-dark-miss-tv-sign > 0.9614
    for d in (4, 8, 16, 64):
        q, c = 1/(2*d*d), 1/(2*d)
        for a in (0.001, 0.01, 0.125, 0.5):
            lam = (1 - sqrt((1-2*q)**2 + 4*c*c*a*a)) / 2
            assert lam >= q/2
            assert entropy(q)-entropy(lam) <= c*c*a*a*log(2/q)/(1-2*q) + 1e-14


if __name__ == '__main__':
    check_exact_registers()
    check_finite_examples()
    print('Exact oscillator moments, probability tails and Holevo bounds passed.')
