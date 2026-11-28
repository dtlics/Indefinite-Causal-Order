"""Exact chronological discrimination of the qutrit words (Z, X^h, Z).

All three gates have the same unknown conjugating unitary. This checker
verifies an integer witness for the normalization T = Xi tensor I of a
three-slot tester. The middle slot contains X^h with h = +1 or -1.
The data are a sum of partially transposed permutation diagrams. This makes
the tester invariant under a simultaneous frame change. The final check
certifies that the two entire families of output vectors sqrt(T)|word>
span orthogonal subspaces, so a single frame-independent readout suffices.

Run with Python 3 from any directory. No third-party packages are required.
"""

import json
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path


def index(digits):
    result = 0
    for digit in digits:
        result = 3 * result + digit
    return result


def tester_numerator(witness):
    """Add P_pi + P_pi^T after partial transpose on all input legs."""
    matrix = [[0] * 243 for _ in range(243)]
    for coefficient, permutation in witness["terms"]:
        assert sorted(permutation) == list(range(5))
        for source in product(range(3), repeat=5):
            dest = [source[i] for i in permutation]
            row = index([source[i] if i % 2 == 0 else dest[i] for i in range(5)])
            col = index([dest[i] if i % 2 == 0 else source[i] for i in range(5)])
            matrix[row][col] += coefficient
            matrix[col][row] += coefficient
    return matrix


def verify_positive_block(block):
    """Fraction-free symmetric elimination. Return rank, including zero pivots."""
    n = len(block)
    previous = 1
    for k in range(n):
        assert all(block[i][i] >= 0 for i in range(k, n))
        pivot_index = next((i for i in range(k, n) if block[i][i] > 0), None)
        if pivot_index is None:
            assert all(block[i][j] == 0 for i in range(k, n) for j in range(k, n))
            return k
        if k != pivot_index:
            block[k], block[pivot_index] = block[pivot_index], block[k]
            for row in block:
                row[k], row[pivot_index] = row[pivot_index], row[k]
        pivot = block[k][k]
        for i in range(k + 1, n):
            for j in range(i, n):
                value = pivot * block[i][j] - block[i][k] * block[k][j]
                quotient, residual = divmod(value, previous)
                assert residual == 0
                block[i][j] = block[j][i] = quotient
        previous = pivot
    return n


def verify_positivity(matrix):
    """The diagonal-unitary charges partition Xi into small real blocks."""
    groups = defaultdict(list)
    charges = []
    for i, digits in enumerate(product(range(3), repeat=5)):
        charge = tuple(sum((1 if k % 2 == 0 else -1)
                           for k, digit in enumerate(digits) if digit == value)
                       for value in range(3))
        groups[charge].append(i)
        charges.append(charge)
    assert all(matrix[i][j] == matrix[j][i] and
               (charges[i] == charges[j] or matrix[i][j] == 0)
               for i in range(243) for j in range(243))
    rank = 0
    for indices in groups.values():
        block = [[matrix[i][j] for j in indices] for i in indices]
        rank += verify_positive_block(block)
    return rank


def trace_last(matrix):
    n = len(matrix) // 3
    return [[sum(matrix[3*i+k][3*j+k] for k in range(3))
             for j in range(n)] for i in range(n)]


def verify_normalization(matrix, denominator):
    traced = trace_last(matrix)
    prior = [[traced[3*i][3*j] for j in range(27)] for i in range(27)]
    assert all(traced[i][j] == (prior[i//3][j//3] if i % 3 == j % 3 else 0)
               for i in range(81) for j in range(81))
    first = trace_last(prior)
    assert all(3 * first[i][j] == (denominator if i == j else 0)
               for i in range(9) for j in range(9))


@lru_cache(maxsize=None)
def gate_terms(row, col, shift):
    """Entry of W X^-1 adj(W) or W Z adj(W), over Eisenstein integers."""
    terms = []
    for i in range(3):
        j = (i-1) % 3 if shift else i
        exponent = 0 if shift else i
        rows = [r for r in range(3) if r != col]
        cols = [c for c in range(3) if c != i]
        for flip in (0, 1):
            entries = (3*row+j, 3*rows[0]+cols[flip], 3*rows[1]+cols[1-flip])
            # Nine base-16 digits encode all exponents; total degree is nine.
            monomial = sum(16**entry for entry in entries)
            terms.append((monomial, exponent, (-1)**(col+i+flip)))
    return terms


def verify_orthogonality(matrix):
    """Clear det(W)^3 and verify every coefficient of the overlap is zero."""
    omega = ((1, 0), (0, 1), (-1, -1))
    plus_bra = []
    for i, j, k in product(range(3), repeat=3):
        pos = index([i, i, j, (j+1) % 3, k])
        a, b = omega[(-i-k) % 3]
        plus_bra.append((pos, k, a, b))
    polynomial = defaultdict(lambda: [0, 0])
    for digits in product(range(3), repeat=6):
        col = index(digits[:5])
        a = b = 0
        for pos, final, wa, wb in plus_bra:
            if final == digits[5]:
                value = matrix[pos][col]
                a += value * wa
                b += value * wb
        if a == b == 0:
            continue
        # Coefficients of (a+b*omega) times (1, omega, omega^2).
        phases = ((a, b), (-b, a-b), (b-a, -a))
        gates = [gate_terms(digits[2*i+1], digits[2*i], i == 1) for i in range(3)]
        for (m1, e1, s1), (m2, e2, s2), (m3, e3, s3) in product(*gates):
            coeff = polynomial[m1+m2+m3]
            ca, cb = phases[(e1+e2+e3) % 3]
            sign = s1*s2*s3
            coeff[0] += sign*ca
            coeff[1] += sign*cb
    assert polynomial and all(a == b == 0 for a, b in polynomial.values())
    return len(polynomial)


if __name__ == "__main__":
    witness = json.loads(Path(__file__).with_name("witness.json").read_text())
    denominator = witness["denominator"]
    assert denominator > 0
    matrix = tester_numerator(witness)
    rank = verify_positivity(matrix)
    verify_normalization(matrix, denominator)
    monomials = verify_orthogonality(matrix)
    print(f"Positive chronological tester: rank {rank}/243, denominator {denominator}.")
    print(f"Overlap polynomial: all {monomials} collected monomial coefficients vanish.")
    print("Perfect discrimination for a known middle singleton, all common qutrit frames.")
