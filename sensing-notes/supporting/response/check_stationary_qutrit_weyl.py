"""Exact qutrit Haar moment and stationary trace-distance certificate.

Run with Python 3 and NumPy. All assertions use integers or fractions.
Floating point is used only in the printed success probabilities.
"""

from fractions import Fraction
from itertools import permutations, product
from math import gcd, lcm, sqrt

import numpy as np


D = 3
BASIS = list(product(range(D), repeat=4))
INDEX = {x: k for k, x in enumerate(BASIS)}
PERMS = list(permutations(range(4)))


def permutation_matrix(p):
    matrix = np.zeros((len(BASIS), len(BASIS)), dtype=np.int64)
    pinv = tuple(p.index(i) for i in range(4))
    for k, x in enumerate(BASIS):
        matrix[INDEX[tuple(x[i] for i in pinv)], k] = 1
    return matrix


def partial_transpose(matrix):
    # Leg order: A input, A output, B input, B output.
    return matrix.reshape((D,) * 8).transpose(4, 1, 6, 3, 0, 5, 2, 7).reshape(81, 81)


def raw_choi(h):
    """Return 2 Re(J) and (2/sqrt(3)) Im(J), in integer coordinates."""
    real = np.zeros((81, 81), dtype=np.int64)
    imag = np.zeros_like(real)
    entries = [(INDEX[(a, a, b, (b+h) % D)], a) for a, b in product(range(D), repeat=2)]
    for i, x in entries:
        for j, y in entries:
            k = (x - y) % D
            real[i, j] = (2, -1, -1)[k]
            imag[i, j] = (0, 1, -1)[k]
    return real, imag


def solve(matrix, column):
    rows = [[Fraction(int(x)) for x in row] + [Fraction(int(y))]
            for row, y in zip(matrix, column)]
    for k in range(len(rows)):
        pivot = next(i for i in range(k, len(rows)) if rows[i][k])
        rows[k], rows[pivot] = rows[pivot], rows[k]
        rows[k] = [x / rows[k][k] for x in rows[k]]
        for i, row in enumerate(rows):
            if i != k and row[k]:
                rows[i] = [x - row[k]*y for x, y in zip(row, rows[k])]
    return [row[-1] for row in rows]


def exact_rank(matrix):
    rows = [[int(x) for x in row] for row in matrix]
    rank = 0
    for k in range(len(rows[0])):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][k]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        for i in range(rank + 1, len(rows)):
            p, a = rows[rank][k], rows[i][k]
            if a:
                g = gcd(p, a)
                rows[i] = [(p//g)*x - (a//g)*y for x, y in zip(rows[i], rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return rank


def check_stationary_readout():
    # The normalized input has amplitudes sign(permutation)/sqrt(6).
    for h in (-1, 1):
        amplitude = {}
        for p in permutations(range(3)):
            i, j, k = p
            sign = (-1)**sum(x > y for u, x in enumerate(p) for y in p[u+1:])
            amplitude[i, (j+h) % 3, k] = (sign, i)
        for label in range(3):
            # Sum 18 times the probability as c0 + c1*omega + c2*omega^2.
            coeff = [0, 0, 0]
            for state, (sign, phase) in amplitude.items():
                step = state
                for power in range(3):
                    if step in amplitude:
                        other_sign, other_phase = amplitude[step]
                        coeff[(phase - other_phase - label*power) % 3] += sign*other_sign
                    i, j, k = step
                    step = (k, i, j)
            assert coeff[1] == coeff[2]
            probability = Fraction(coeff[0] - coeff[2], 18)
            assert probability == (Fraction(1, 2) if label in (0, h % 3) else 0)


def check_chronological(m):
    """Give integer upper and attaining lower certificates for the ordered comb."""
    eye = np.eye(27, dtype=np.int64)
    eye3 = np.eye(3, dtype=np.int64)
    bell = np.outer(eye3.ravel(), eye3.ravel())
    early = np.kron(bell, eye3)  # Three times normalized Bell projector on legs 1,2.
    middle = np.kron(eye3, bell)
    f = permutation_matrix((2, 3, 0, 1))
    assert np.array_equal(f @ m @ f, -m)
    assert np.array_equal(m @ m @ m, -45*m)

    # This is 240 times Y/sqrt(3). Partial tracing gives the dual slack below.
    y = -m @ m - 3*f @ m
    marginal = y.reshape(27, 3, 27, 3).trace(axis1=1, axis2=3)
    slack = 60*eye - 20*early - marginal
    assert np.array_equal(slack.T, slack) and np.array_equal(slack @ slack, 48*slack)

    # Integer multiples (48) of four orthogonal three-leg projectors.
    p12 = 16*early
    p3 = 2*(3*eye - early) @ middle @ (3*eye - early)
    p15 = slack
    p6 = 48*eye - p12 - p3 - p15
    for p, rank in zip((p12, p3, p15, p6), (3, 3, 15, 6)):
        assert np.array_equal(p.T, p) and np.array_equal(p @ p, 48*p)
        assert np.trace(p) == 48*rank
    xi = p12 + 2*p6 + 4*p3  # 432 times the normalized tester's three-leg operator.
    assert np.array_equal(xi.reshape(9, 3, 9, 3).trace(axis1=1, axis2=3),
                          144*np.eye(9, dtype=np.int64))
    dm = np.kron(xi, eye3) @ m
    assert np.array_equal(9*m @ dm @ dm, -25*432**2*m)
    assert Fraction(-3*int(np.trace(dm @ dm)), (40*432)**2) == Fraction(1, 12)


def certify():
    operators = np.stack([permutation_matrix(p) for p in PERMS])
    flat = operators.reshape(24, -1)
    gram = flat @ flat.T
    signs = np.array([(-1)**sum(i > j for k, i in enumerate(p) for j in p[k+1:])
                      for p in PERMS], dtype=np.int64)
    assert exact_rank(gram) == 23 and np.all(gram @ signs == 0)
    plus_real, plus_imag = raw_choi(1)
    minus_real, minus_imag = raw_choi(-1)
    assert np.all(flat @ partial_transpose(plus_real - minus_real).ravel() == 0)
    raw = flat @ partial_transpose(plus_imag - minus_imag).ravel()
    assert np.all(raw % 2 == 0)
    mom = raw // 2
    assert sorted(mom[mom != 0]) == [-D, D]
    coeff = solve(gram + np.outer(signs, signs), mom)
    den = lcm(*(x.denominator for x in coeff))
    numer = np.array([int(x * den) for x in coeff], dtype=np.int64)
    assert np.all(gram @ numer == den*mom)
    # M = den (J_+ - J_-)/(i sqrt(3)) after undoing the partial transpose.
    m = partial_transpose((numer @ flat).reshape(81, 81))
    assert np.array_equal(m.T, -m) and exact_rank(m) == 16
    swap = permutation_matrix((2, 1, 0, 3))
    eye = np.eye(81, dtype=np.int64)
    for s in (Fraction(0), Fraction(1, 2), Fraction(1)):
        a, b = s/12, (1-s)/6
        l = lcm(a.denominator, b.denominator)
        rho = int(l*a)*(eye + swap) + int(l*b)*(eye - swap)
        rm = rho @ m
        q = (20 - 28*s + 9*s*s) / 80
        trace_square = Fraction(-3*int(np.trace(rm @ rm)), (l*den)**2)
        assert 4*trace_square == q
        # A degree-two polynomial identity. The three rational nodes suffice.
        t = Fraction(-den*den*l*l, 192)*q
        assert np.array_equal(t.denominator * (m @ rm @ rm), t.numerator*m)
    assert Fraction(20, 80) == Fraction(1, 2)**2
    assert den == 40
    check_stationary_readout()
    check_chronological(m)
    print(f"qutrit Haar Gram rank 23, contrast rank 16, denominator {den}")
    print("D(s)^2 = (20 - 28s + 9s^2)/80, exact optimum D(0) = 1/2")
    print("stationary cyclic readout: common 1/2, right sign 1/2, wrong sign 0")
    print("chronological primal and dual agree at D = 1/sqrt(3)")
    print(f"one-packet balanced success: stationary {0.75:.9f}, "
          f"chronological {(1+1/sqrt(3))/2:.9f}, switch {(2+sqrt(3))/4:.9f}")


if __name__ == "__main__":
    certify()
