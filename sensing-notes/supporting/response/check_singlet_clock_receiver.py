"""Exact qutrit clock receiver checks. Python 3, standard library only."""

from fractions import Fraction
from itertools import combinations, permutations
from math import exp, factorial, pi, sin, sqrt


# Each matrix is four times the corresponding POVM element. Indices 0,1,2
# in this file correspond to physical qutrits 1,2,3 in the derivation.
FOUR_E = (
    ((2, 1, 1), (1, 1, 0), (1, 0, 1)),
    ((1, -1, 0), (-1, 2, 0), (0, 0, 1)),
    ((1, 0, -1), (0, 1, 0), (-1, 0, 2)),
)
PLUS = ((0, 1, 0), (0, 0, 1))
MINUS = ((0, 2, 0), (0, 0, 2))
ZERO = ((0, 1, 2), (0, 2, 1))


def permutation_sign(p):
    return (-1)**sum(x > y for i, x in enumerate(p) for y in p[i+1:])


def check_povm():
    for i in range(3):
        for j in range(3):
            assert sum(e[i][j] for e in FOUR_E) == 4*(i == j)
    for e in FOUR_E:
        assert all(e[i][j] == e[j][i] for i in range(3) for j in range(3))
        for n in range(1, 4):
            for ix in combinations(range(3), n):
                minor = 0
                for p in permutations(range(n)):
                    term = permutation_sign(p)
                    for i, j in enumerate(p):
                        term *= e[ix[i]][ix[j]]
                    minor += term
                assert minor >= 0


def gram12(left, right):
    """Return 12 times the output overlap as a+b*omega, omega^2=-1-omega."""
    count = [0, 0, 0]
    for j, effect in enumerate(FOUR_E):
        for u, row in enumerate(effect):
            for v, value in enumerate(row):
                power = right[j] - left[j] + right[v] - left[u]
                count[power % 3] += value
    return count[0] - count[2], count[1] - count[2]


def norm_squared(value):
    a, b = value
    return a*a - a*b + b*b


def real_inner(x, y):
    # Real part of the product of the conjugate of x and y.
    return Fraction(2*x[0]*y[0] + 2*x[1]*y[1] - x[0]*y[1] - x[1]*y[0], 2)


def class_projection(state, class_rows):
    # The two normalized class kets have mutual overlap 1/4. Their Gram
    # inverse has diagonal 16/15 and off-diagonal -4/15.
    a, b = [gram12(row, state) for row in class_rows]
    return (16*(norm_squared(a) + norm_squared(b)) - 8*real_inner(a, b)) / (15*144)


def decision_plus(state):
    accepted_plus = class_projection(state, PLUS)
    accepted_minus = class_projection(state, MINUS)
    remainder = 1 - accepted_plus - accepted_minus
    assert remainder >= 0
    return accepted_plus + remainder/2


def check_singlet():
    for shift, expected in ((1, PLUS), (-1, MINUS), (0, ZERO)):
        counts = {row: 0 for row in expected}
        for i, j, k in permutations(range(3)):
            first = (i + shift) % 3
            row = (0, (j-first) % 3, (k-first) % 3)
            counts[row] += 1
        assert sorted(counts.values()) == [3, 3]
    rows = PLUS + MINUS
    for i, a in enumerate(rows):
        for j, b in enumerate(rows):
            expected = 12 if i == j else 3 if i//2 == j//2 else 0
            assert gram12(a, b) == (expected, 0)
    assert [decision_plus(row) for row in rows] == [1, 1, 0, 0]
    assert all(gram12(row, row) == (12, 0) for row in ZERO)
    assert tuple((-x) % 3 for x in ZERO[0]) == ZERO[1]
    for row in ZERO:
        assert class_projection(row, PLUS) == class_projection(row, MINUS) == Fraction(9, 20)
    assert sum(decision_plus(row) for row in ZERO) == 1
    overlaps = {Fraction(norm_squared(gram12(row, other)), 144)
                for row in ZERO for other in rows}
    assert Fraction(3, 16) in overlaps  # No perfect readout of all three residues.
    print("informative/control Gram: two orthogonal sign blocks, each with off-diagonal 1/4")
    print("no-shift binary probabilities:", [decision_plus(row) for row in ZERO])
    print("no-shift projections: 9/20 for each sign subspace; 1/10 identifies no shift")
    print("squared overlaps between no-shift and informative kets:", sorted(overlaps))


def poisson_contrast(mean):
    # Independent finite Poisson sum. Beyond k=39 the missing total mass
    # is bounded by the next term times a geometric series with ratio mean/41.
    residue = [sum(exp(-mean)*mean**k/factorial(k) for k in range(i, 40, 3))
               for i in range(3)]
    tail = exp(-mean)*mean**40/factorial(40)/(1 - mean/41)
    assert tail < 1e-55
    contrast = 2*exp(-3*mean/2)*sin(sqrt(3)*mean/2)/sqrt(3)
    assert abs(contrast - (residue[1] - residue[2])) < 1e-14
    return contrast


def poisson_example():
    mean = pi / (3*sqrt(3))
    contrast = poisson_contrast(mean)
    assert abs(contrast - exp(-pi/(2*sqrt(3)))/sqrt(3)) < 1e-14
    print(f"mean {mean:.9f}, contrast {contrast:.9f}, binary success {(1+contrast)/2:.9f}")
    dwell = 0.01
    quiet = exp(-2*dwell)
    robust = quiet*poisson_contrast(mean - 2*dwell) - (1-quiet)
    assert abs(robust - 0.2085618277314777) < 1e-14
    assert robust > sqrt(3)*contrast/2 and robust > 0.81*contrast
    print(f"bias lower bound at positive reference dwell {dwell}: {robust:.9f}")


if __name__ == "__main__":
    check_povm()
    check_singlet()
    poisson_example()
