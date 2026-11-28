"""Rational certificate for a universal sign herald using forward A, then B.

Legs are Ain,Aout,Bin,Bout. A normalized Pauli Choi vector is
sum_i |i> P|i>/sqrt(2). In this convention the deterministic tester is
T = T3 tensor I, with Tr_Bin T3 = 2 I4 after spin-rotation averaging.

For private role 0 the two traceless factors are -i*s*sin(u) |Z,G>.
Role 1 gives +i*s*sin(u) |G,Z>. Their exchange-antisymmetric parts agree.
This script certifies the largest weight q of the universal clean filter
q*P on that three-dimensional subspace, using ordinary fixed forward order.
"""

from fractions import Fraction
from pathlib import Path
import runpy


# Use the existing standard-library rational matrix functions in this notebook.
helpers = runpy.run_path(str(Path(__file__).resolve().parents[1]
                             / "correlated-rotations" / "check_covariance.py"))
eye, scaled, plus, kron, multiply, trlast, check_positive, inverse = (
    helpers[name] for name in ("eye", "scaled", "plus", "kron", "multiply",
                               "trlast", "check_positive", "inverse"))


def trace(matrix):
    return sum(row[i] for i, row in enumerate(matrix))


def outer(vector):
    return [[x*y for y in vector] for x in vector]


def antisymmetric_projector():
    # Each unnormalized Pauli vector has squared norm 2. Y is rephased to
    # keep the cyclic antisymmetric basis projectors rational and real.
    x, y, z = [0, 1, 1, 0], [0, 1, -1, 0], [1, 0, 0, -1]
    projector = scaled(eye(16), 0)
    for a, b in ((x, y), (y, z), (z, x)):
        direction = [a[i]*b[j] - b[i]*a[j] for i in range(4) for j in range(4)]
        projector = plus(projector, scaled(outer(direction), Fraction(1, 8)))
    assert multiply(projector, projector) == projector and trace(projector) == 3
    # Check p=1/2 for normalized |X,Z> on the raw Choi-pair receiver, and
    # the sign reversal between exchanged private roles after projection.
    xz = [[Fraction(i*j, 2)] for i in x for j in z]
    zx = [[Fraction(i*j, 2)] for i in z for j in x]
    accepted = multiply(projector, xz)
    assert accepted == scaled(multiply(projector, zx), -1)
    assert sum(v[0]*v[0] for v in accepted) == Fraction(1, 2)
    return projector


def main():
    projector = antisymmetric_projector()
    t3 = scaled(eye(8), 0)
    for i, value in enumerate((4, 4, 3, 5, 5, 3, 4, 4)):
        t3[i][i] = Fraction(value, 4)
    for i, j, value in ((0, 3, 1), (1, 4, -1), (3, 6, -1), (4, 7, 1)):
        t3[i][j] = t3[j][i] = Fraction(value, 4)
    check_positive(t3)
    assert trlast(t3) == scaled(eye(4), 2)
    t_inverse = kron(inverse(t3), eye(2))
    assert multiply(projector, multiply(t_inverse, projector)) == scaled(projector, Fraction(8, 9))
    # This compression proves T >= (9/8)P by conjugating with T^(-1/2).
    dual = multiply(t_inverse, multiply(projector, t_inverse))
    dual = scaled(dual, Fraction(1, trace(multiply(projector, dual))))
    bell = outer([1, 0, 0, 1])
    marginal = scaled(plus(eye(4), scaled(bell, Fraction(-1, 2))), Fraction(3, 16))
    assert trlast(dual) == kron(marginal, eye(2))
    assert trace(multiply(projector, dual)) == 1
    assert 2*trace(marginal) == Fraction(9, 8)
    print("Ordinary universal clean-flag weight q = 9/8 (primal and dual exact).")
    print("Forward, same-address success = 9/16 times E[sin(u)^2].")


if __name__ == "__main__":
    main()
