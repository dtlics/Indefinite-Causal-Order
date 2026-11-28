"""Exact Haar S4 and causal cap checks for a freshly conjugated Weyl pair.

Python 3, standard library only. All algebraic identities are checked with
integers or fractions. Phases in the raw trace tests are represented as
formal roots of unity; square roots and display values use floats.
"""
import cmath
import itertools
import math
from collections import Counter
from fractions import Fraction


PERMS = list(itertools.permutations(range(4)))
IDENTITY = (0, 1, 2, 3)
PAIR_SWAP = (1, 0, 3, 2)
ALPHA = (2, 3, 1, 0)               # (1 3 2 4), one-based cycle notation


def compose(p, q):
    return tuple(p[i] for i in q)


def inverse(p):
    return tuple(p.index(i) for i in range(4))


def cycles(p):
    visited = set()
    result = []
    for i in range(4):
        cycle = []
        while i not in visited:
            visited.add(i)
            cycle.append(i)
            i = p[i]
        if cycle:
            result.append(cycle)
    return result


def kind(p):
    return tuple(sorted(map(len, cycles(p))))


def weingarten(d, p):
    """Inverse of the four-factor permutation Gram matrix."""
    d2 = d*d
    denominator = d2 * (d2 - 1) * (d2 - 4) * (d2 - 9)
    numerators = {
        (1, 1, 1, 1): d2*d2 - 8*d2 + 6,
        (1, 1, 2): -d * (d2 - 4),
        (2, 2): d2 + 6,
        (1, 3): 2*d2 - 3,
        (4,): -5*d,
    }
    return Fraction(numerators[kind(p)], denominator)


def gram(d, a, b):
    return d ** len(cycles(compose(inverse(a), b)))


def raw_trace(d, k, sigma, bias=0):
    """Tr(K V_sigma^dagger) as integer coefficients of omega^j.

    K=(A^dagger x A x B^dagger x B) V_(12)(34). A=Z and B=X^k Z^bias.
    For each cycle of tau=(12)(34) sigma^-1, trace the product of local
    matrices in reverse cycle order. A Weyl word vanishes in trace unless
    both its total Z and X exponents are zero mod d.
    """
    # Weyl monomials are kept in the order X^b Z^a.
    local = [(-1, 0, 0), (1, 0, 0), (-bias, -k, bias*k), (bias, k, 0)]
    phase, weight = 0, 1
    for cycle in cycles(compose(PAIR_SWAP, inverse(sigma))):
        a = b = 0
        for index in reversed(cycle):
            next_a, next_b, fixed_phase = local[index]
            phase += a * next_b + fixed_phase
            a, b = a + next_a, b + next_b
        if a % d or b % d:
            return Counter()
        weight *= d
    return Counter({phase % d: weight})


def cap_exponent(p):
    bra, ket = [], []
    for i, j in enumerate(p):
        if i % 2 != j % 2:
            (bra if i % 2 else ket).append(tuple(sorted((i, j))))

    def power(edges):
        if not edges:
            return 2
        if len(edges) == 1:
            return 2 if (1, 2) in edges else 0
        return 0 if (1, 2) in edges else -2

    return len(ket) + (power(bra) + power(ket)) // 2


def alpha_coeffs(d, p):
    """Coefficients multiplying z and its conjugate, up to phase orientation."""
    return (d * weingarten(d, compose(inverse(p), ALPHA)),
            d * weingarten(d, compose(inverse(p), inverse(ALPHA))))


def angle_bound(d, z):
    """Adaptive one-pair TV ceiling including the improved paired cap."""
    total = 0.0
    for p in PERMS:
        a, b = alpha_coeffs(d, p)
        c = float(a) * z + float(b) * z.conjugate()
        if p == ALPHA:
            # For x=Tr(DP23)/d^2, the pair contributes at most
            # d[|Re c| x+|c|sqrt((d^2-1)x(1-x))], maximized below.
            total += d/2 * (abs(c.real)
                             + math.hypot(c.real, abs(c) * math.sqrt(d*d-1)))
        elif p != inverse(ALPHA):
            total += d**cap_exponent(p) * abs(c) / 2
    return min(1.0, total)


def coarse(d):
    return Fraction(d**5 + 6*d**4 - d**3 + 8*d*d + 8*d + 2,
                    (d*d - 1)*(d*d - 4)*(d*d - 9))


def uniform(d):
    return coarse(d) - Fraction(d*d - 3, 2*(d+1)*(d*d-9))


def imaginary(d):
    return ((2*d*(d+1) + d*d*math.sqrt(d*d - 1)/2)
            / ((d*d-1)*(d*d-4)))


def check_gram_and_moments(d):
    # Since the Gram kernel is bi-translation invariant, a convolution
    # with its inverse column at identity verifies every inverse column.
    for s in PERMS:
        assert sum(gram(d, s, p) * weingarten(d, p) for p in PERMS) == (s == IDENTITY)
    # Compare all 24 cycle contractions. In these conventions alpha
    # has +k (another orientation simply complex-conjugates all phases).
    for bias, k, other in ((0, 1, 2), (0, d//2, d-1), (0, 1, d-1),
                           (2, 0, 1), (2, 0, d//2), (2, 0, d-1)):
        for sigma in PERMS:
            contrast = raw_trace(d, k, sigma, bias).copy()
            contrast.subtract(raw_trace(d, other, sigma, bias))
            if sigma in (ALPHA, inverse(ALPHA)):
                pos = raw_trace(d, 1, sigma)
                assert pos == Counter({1: d}) or pos == Counter({d-1: d})
                sign = 1 if pos == Counter({1: d}) else -1
                expected = Counter({(sign*k) % d: d})
                expected.subtract({(sign*other) % d: d})
            else:
                expected = Counter()
            assert {i:n for i,n in contrast.items() if n} == {
                i:n for i,n in expected.items() if n}
    assert raw_trace(d, 1, ALPHA) != raw_trace(d, 1, inverse(ALPHA))
    for index, special in enumerate((ALPHA, inverse(ALPHA))):
        for s in PERMS:
            value = sum(gram(d, s, p)*alpha_coeffs(d, p)[index] for p in PERMS)
            assert value == d*(s == special)


def check_caps(d):
    summed, improved = Fraction(), Fraction()
    for p in PERMS:
        a, b = alpha_coeffs(d, p)
        cap = d**cap_exponent(p)
        summed += cap * (abs(a) + abs(b)) / 2
        if p in (ALPHA, inverse(ALPHA)):
            cap = Fraction(d*(d+1), 2)
        improved += cap * (abs(a) + abs(b)) / 2
    assert summed == coarse(d)
    assert improved == uniform(d)
    assert math.isclose(angle_bound(d, 1j), min(1.0, imaginary(d)), rel_tol=1e-13)
    for k in range(1, min(d, 12)):
        for other in range(k + 1, min(d, 12)):
            z = cmath.exp(2j*math.pi*k/d) - cmath.exp(2j*math.pi*other/d)
            bound = angle_bound(d, z)
            assert abs(z)/(2*d) <= bound + 1e-12
            assert bound <= float(uniform(d)) * abs(z) + 1e-12


def pt_entry(p, y, x):
    # Input legs 0 and 2 undergo transpose.
    yy = tuple(x[i] if i%2 == 0 else y[i] for i in range(4))
    xx = tuple(y[i] if i%2 == 0 else x[i] for i in range(4))
    return int(all(yy[p[i]] == xx[i] for i in range(4)))


def check_shared_bell(d=3):
    # Directly verify V_alpha^Gamma P23 = d P14 P23. Multiplication
    # through a Bell link gives the following identity after clearing d.
    basis = list(itertools.product(range(d), repeat=4))
    for y in basis:
        for x in basis:
            lhs = (sum(pt_entry(ALPHA, y, (x[0], t, t, x[3])) for t in range(d))
                   if x[1] == x[2] else 0)
            rhs = int(y[0] == y[3] and y[1] == y[2] and
                      x[0] == x[3] and x[1] == x[2])
            assert lhs == rhs


if __name__ == "__main__":
    check_shared_bell()
    print("Opposite phases k=d/4 or 3d/4; each table entry is one-pair TV.")
    print("    d    ordinary attained   ordinary at most   switch")
    for dim in (4, 8, 16, 32, 64, 128, 256):
        check_gram_and_moments(dim)
        check_caps(dim)
        print(f"{dim:5d}        {1/dim:.8f}         {angle_bound(dim,2j):.8f}     1")
    print("Exact inverse Gram, two-cycle support, cap coefficients and Bell identity passed.")
