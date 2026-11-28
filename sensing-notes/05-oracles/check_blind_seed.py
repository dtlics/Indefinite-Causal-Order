"""Exact four-wise-independent query seeds for sparse phase masks (stdlib only)."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


# Monic irreducible binary polynomials, including the leading coefficient.
MODULUS = {2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}


def multiply(a, b, modulus):
    """Field product in the binary polynomial basis."""
    q = 1 << (modulus.bit_length() - 1)
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= modulus
    return out


def field_trace(a, modulus):
    trace = 0
    term = a
    for unused in range(modulus.bit_length() - 1):
        trace ^= term
        term = multiply(term, term, modulus)
    assert trace in (0, 1)
    return trace


def check_seed(n):
    m = n.bit_length()  # 2^m >= n+1
    q, modulus = 1 << m, MODULUS[m]
    t = list(range(1, n + 1))
    cubes = [multiply(x, multiply(x, x, modulus), modulus) for x in t]

    # Direct generation of distinct coordinates in the sampled n-bit word.
    def words_for(coefficients):
        return [sum(field_trace(multiply(a, x, modulus), modulus) << i
                    for i, x in enumerate(coefficients)) for a in range(q)]

    linear = words_for(t)
    cubic = words_for(cubes)
    counts = Counter(left ^ right for left in linear for right in cubic)
    assert sum(counts.values()) == q * q
    assert len(set(counts.values())) == 1  # Uniform distribution over a linear code.
    matched_power = Fraction(counts[0], q * q)
    assert Fraction(1, q * q) <= matched_power <= Fraction(1, 1 + n + comb(n, 2))

    # The binary characters indexed by supports of weights 1 through 4 vanish.
    # For large n, use the exact field-character criterion on every support.
    # For n<=15, also sum the integer masses over the actually generated words.
    supports = 0
    for weight in range(1, min(n, 4) + 1):
        for indices in combinations(range(n), weight):
            linear_sum, cubic_sum, mask = 0, 0, 0
            for i in indices:
                linear_sum ^= t[i]
                cubic_sum ^= cubes[i]
                mask |= 1 << i
            assert (linear_sum, cubic_sum) != (0, 0)
            if n <= 15:
                odd_mass = sum(mass for z, mass in counts.items() if (z & mask).bit_count() % 2)
                assert 2 * odd_mass == q * q
            supports += 1
    print(f"n={n:2d}, GF({q:2d}), eta={matched_power}, guarantees eta >= 1/{q*q}, "
          f"{supports} low-weight parities exactly balanced")


if __name__ == "__main__":
    for width in (3, 5, 7, 8, 12, 15, 31):
        check_seed(width)
