"""Verify the finite permutation algebra in the fresh-pair converse.

Run with Python 3.10 or later. Only the standard library is used.
The causal tester theorem, Haar twirl and operational hybrid are analytic
inputs. This script verifies the coefficient and contraction calculations.
"""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product


PERMUTATIONS = list(permutations(range(4)))
IDENTITY = (0, 1, 2, 3)


def coset(perm):
    """Images of the first block that are in the second block."""
    return sum(image >= 2 for image in perm[:2])


def cycles(perm):
    seen = set()
    count = 0
    for i in range(4):
        if i in seen:
            continue
        count += 1
        while i not in seen:
            seen.add(i)
            i = perm[i]
    return count


def compose(left, right):
    return tuple(left[i] for i in right)


def bell_links(perm):
    """Cups and caps produced by transposing the two input legs."""
    ket, bra = [], []
    for source, dest in enumerate(perm):
        if source % 2 == dest % 2:
            continue
        links = ket if source % 2 == 0 else bra
        links.append(tuple(sorted((source, dest))))
    return ket, bra


def link_trace_exponent(links):
    # Legs are zero-based. Link (1,2) joins first output to second input.
    if not links:
        return 2
    direct = (1, 2) not in links
    if len(links) == 1:
        return 0 if direct else 2
    assert len(links) == 2
    return -2 if direct else 0


def contraction_exponent(perm):
    ket, bra = bell_links(perm)
    exponent2 = (
        2 * len(ket) + link_trace_exponent(ket) + link_trace_exponent(bra)
    )
    assert exponent2 % 2 == 0
    return exponent2 // 2


def coefficients(d):
    return (
        Fraction(2, d * (d + 1) ** 2 * (d + 2) * (d + 3)),
        -Fraction(1, d * (d + 1) * (d + 2) * (d + 3)),
        Fraction(1, d * (d + 1) * (d + 3)),
    )


def check_moment(d):
    """Check the Haar projection against every permutation moment."""
    coeff = coefficients(d)
    subgroup = [p for p in PERMUTATIONS if coset(p) == 0]
    for sigma in PERMUTATIONS:
        shared = d**2 if coset(sigma) == 0 else d
        independent = Fraction(
            sum(d ** cycles(compose(sigma, p)) for p in subgroup), (d + 1) ** 2
        )
        reconstructed = sum(
            coeff[coset(p)] * d ** cycles(compose(sigma, p))
            for p in PERMUTATIONS
        )
        assert shared - independent == reconstructed


def check_contractions(d):
    totals = [Counter() for _ in range(3)]
    for p in PERMUTATIONS:
        totals[coset(p)][contraction_exponent(p)] += 1
    assert totals == [{0: 1, 1: 2, 2: 1}, {1: 9, 2: 6, 3: 1}, {2: 4}]
    coeff = coefficients(d)
    signed_bound = sum(
        abs(coeff[j]) * sum(n * d**e for e, n in powers.items())
        for j, powers in enumerate(totals)
    )
    beta = Fraction(5 * d**2 + 9 * d + 2, 2 * d * (d + 2) * (d + 3))
    assert signed_bound == 2 * beta
    assert beta < Fraction(5, 2 * d)
    endpoint_gap = Fraction(1, d) - Fraction(2, d * (d + 1))
    assert 0 < endpoint_gap <= beta


def check_partial_isometries(d=2):
    """Independently build the PT permutation and its two Gram matrices."""
    states = list(product(range(d), repeat=4))
    for perm in PERMUTATIONS:
        ket, bra = bell_links(perm)
        transpose = []
        for y in states:
            row = []
            for x in states:
                old_y = tuple(x[k] if k % 2 == 0 else y[k] for k in range(4))
                old_x = tuple(y[k] if k % 2 == 0 else x[k] for k in range(4))
                row.append(int(all(old_y[perm[k]] == old_x[k] for k in range(4))))
            transpose.append(row)
        for rows, links in ((transpose, ket), (list(zip(*transpose)), bra)):
            free = set(range(4)).difference(k for pair in links for k in pair)
            for a, x in enumerate(states):
                for b, y in enumerate(states):
                    equal_links = all(x[i] == x[j] and y[i] == y[j] for i, j in links)
                    equal_free = all(x[i] == y[i] for i in free)
                    # VV* = d^(2m) * normalized Bell-link projectors.
                    expected = d ** len(links) if equal_links and equal_free else 0
                    assert sum(p * q for p, q in zip(rows[a], rows[b])) == expected


if __name__ == "__main__":
    dimensions = list(range(4, 16)) + [64, 256, 1024]
    for dim in dimensions:
        check_moment(dim)
        check_contractions(dim)
    check_partial_isometries()
    print("All 24 permutations pass the exact moment and tester-bound checks.")
    print("Checked the rational formulas in dimensions", dimensions)
    print("Independently checked both Gram matrices for every PT permutation at d=2.")
