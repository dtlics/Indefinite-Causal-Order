"""Exact one-pair fidelity certificate and finite equal-prior tone scores.

Run with Python 3. The rational sparse operators use the standard-library helper
from the same notebook. Decimal approximations occur only in the printed scores.
"""

from fractions import Fraction as F
from itertools import permutations
from math import sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "03-models"))
from check_elliptical_filter_axes import Matrix, embed, eye, permute, symmetric


def positive_rank(matrix):
    """Check positive semidefiniteness by rational Schur complements."""
    assert matrix == matrix.transpose()
    a = [[F(matrix.get((i, j), 0)) for j in range(matrix.cols)]
         for i in range(matrix.rows)]
    rank = 0
    for i in range(len(a)):
        pivot = a[i][i]
        assert pivot >= 0
        if pivot == 0:
            assert all(a[i][j] == 0 for j in range(i + 1, len(a)))
            continue
        rank += 1
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                a[j][k] -= a[j][i] * a[i][k] / pivot
    return rank


def check_cross_matrix():
    q, t, a, c = F(8, 9), F(1, 3), F(1, 3), F(903, 1000)
    assert 1 - a*a == q
    triplet = symmetric(2)
    scalar = eye(4) - triplet
    pair = triplet.kron(triplet)
    odd = F(1, 2) * pair @ (eye(16) - permute([2, 3, 0, 1]))
    spin_two = symmetric(4)
    spin_zero = pair - odd - spin_two
    sectors = [scalar.kron(scalar), scalar.kron(triplet) + triplet.kron(scalar),
               spin_zero, odd, spin_two]
    k = 2 * q*q / 3

    def choi(u, inverse=False):
        weights = [4*(1-q)**2, 4*q*(1-q)/3, 2*k*(1-u), k*u, k*(4-u)/5]
        return sum(((1/w if inverse else w)*p for p, w in zip(sectors, weights)),
                   0*eye(16))

    j0, jt, jt_inv = choi(0), choi(t), choi(t, inverse=True)
    assert jt @ jt_inv == eye(16)
    # Indices are zero-based in the lexicographic list of four-leg permutations.
    indices = [0, 7, 3, 12, 4, 19, 15, 11, 1]
    numerators = [1404, 604, -1886, -671, -671, 854, -1215, 1525, 2740]
    perms = list(permutations(range(4)))
    w = (eye(16) - odd) @ sum(
        (F(n, 6075)*permute(perms[i]) for i, n in zip(indices, numerators)),
        0*eye(16))
    # Equivalent to positivity of the joint 2-by-2 Choi block for cW.
    assert positive_rank(j0 - c*c*w @ jt_inv @ w.transpose()) == 13

    # Lift spin-only matrices to spin plus phase-stable vacuum on both ports.
    e = embed(2)
    lift = e + Matrix(9, 4, {(8, 1): 1/(2*a), (8, 2): -1/(2*a)})
    lift_pair = lift.kron(lift)
    h = Matrix(9, 1, {(1, 0): a, (3, 0): -a, (8, 0): 1})
    single = h @ h.transpose() + (2*q/3)*e @ triplet @ e.transpose()
    assert single.trace_last(3) == eye(3)
    expected = single.kron(eye(3))
    for matrix in (j0, jt, w, w.transpose()):
        lifted = lift_pair @ matrix @ lift_pair.transpose()
        assert lifted.trace_last(3) == expected
    assert c*c > 1 - q*q*t
    return q, t, c


def switch_success(n, q, t, survival, visibility):
    false_alarm = survival*(1-visibility)*q*(1-q)
    power = false_alarm + survival*(1+visibility)*q*q*t/2
    return ((1-false_alarm)**n + 1 - (1-power)**n)/2


def run():
    q, t, c = check_cross_matrix()
    examples = [(8, F(49, 50), F(199, 200), F(95, 100)),
                (10, F(49, 50), F(199, 200), F(97, 100)),
                (10, F(19, 20), F(199, 200), F(969, 1000))]
    for n, survival, visibility, cutoff in examples:
        switched = switch_success(n, q, t, survival, visibility)
        # Compare the squared trace-distance ceiling without square-root rounding.
        assert switched > cutoff > F(1, 2)
        assert 1 - c**(2*n) < (2*cutoff - 1)**2
        ordinary = (1 + sqrt(1-float(c**(2*n))))/2
        print(f"{n} pairs, eta={float(survival):.3f}, V={float(visibility):.3f}: "
              f"switch {float(switched):.10f}, ordinary <= {ordinary:.10f}")


if __name__ == "__main__":
    run()
