"""Certify the global relative increase in single-pair detection probability.

Use Python 3 and no external packages. The model has a pure vacuum null,
positive real correlation, equal fixed exposures, and zero false alarms.
On 0 <= q <= 1 the optimum ordinary beam splitter is attainable. Above
q = 1 the unit-transmission ordinary comparator suffices for the bound.
"""

from fractions import Fraction as F
from math import prod


# Row j contains the coefficients of x**i q**j in increasing order of i.
NUM = (
    (0, -1, -2, -1), (0, 4, 6, -2),
    (0, -2, 4, 15), (0, 0, -4, -8),
)
DEN = (
    (4, 18, 28, 18, 4), (0, 12, 52, 68, 24),
    (0, 2, 16, 42, 36), (0, 0, 4, 16, 16),
)
# The stationary polynomials after stripping positive derivative factors.
P = (
    (-1, -3, -2, 2, 3, 1), (4, 9, -6, -18, 2, 7),
    (-2, 6, 31, 0, -45, -1), (0, -6, -16, -7, -28, -59),
    (0, 0, 0, -7, -24, -20), (0, 0, 0, 8, 32, 32),
)
Q = (
    (-4, -15, -19, -10, -2), (4, 1, -36, -56, -22),
    (0, 16, 51, 25, -26), (0, 0, 16, 65, 66),
)
T = (-4, -56, -313, -841, -782, 1976, 8261, 13108, 10299, 4800, 2277)
RESULTANT_FACTORS = (
    ((1, 1), 1), ((1, 3), 1), ((1, 2), 5), ((0, 1), 8),
    ((4, 15, 12), 1), ((1, 8, 26, 32, 9), 1),
    ((16, 136, 417, 488, 144), 1), (T, 1),
)


def polynomial(coefficients, x):
    result = 0
    for a in reversed(coefficients):
        result = result * x + a
    return result


def evaluate(table, x, q):
    return polynomial([polynomial(row, x) for row in table], q)


def derivative(table, x, q, axis):
    if axis == "q":
        return polynomial([j * polynomial(row, x)
                           for j, row in enumerate(table) if j], q)
    return polynomial([polynomial([i * a for i, a in enumerate(row) if i], x)
                       for row in table], q)


def exact_determinant(matrix):
    """Fraction-free Bareiss elimination, including row exchanges."""
    mat = [row[:] for row in matrix]
    sign, last_pivot = 1, 1
    for k in range(len(mat) - 1):
        if mat[k][k] == 0:
            choice = next((j for j in range(k + 1, len(mat)) if mat[j][k]), None)
            if choice is None:
                return 0
            mat[k], mat[choice] = mat[choice], mat[k]
            sign = -sign
        pivot = mat[k][k]
        for i in range(k + 1, len(mat)):
            for j in range(k + 1, len(mat)):
                a = pivot * mat[i][j] - mat[i][k] * mat[k][j]
                assert a % last_pivot == 0
                mat[i][j] = a // last_pivot
        last_pivot = pivot
    return sign * mat[-1][-1]


def resultant(x):
    """Sylvester determinant in q of P of degree five and Q of degree three."""
    a = [polynomial(row, x) for row in reversed(P)]
    b = [polynomial(row, x) for row in reversed(Q)]
    matrix = [[0] * j + a + [0] * (2 - j) for j in range(3)]
    matrix += [[0] * j + b + [0] * (4 - j) for j in range(5)]
    return exact_determinant(matrix)


def range_on_rectangle(table, x_interval, q_interval):
    """Rational termwise enclosure for nonnegative x and q."""
    xl, xu = x_interval
    ql, qu = q_interval
    low, high = 0, 0
    for j, row in enumerate(table):
        for i, a in enumerate(row):
            left, right = a * xl**i * ql**j, a * xu**i * qu**j
            low += min(left, right)
            high += max(left, right)
    return low, high


def gain_from_receivers(x, q):
    ordinary_miss = (1 + 2*q*x) / (1 + (1+q)*x)**2
    switch_miss = (1/(1+2*x) + (1+2*q*x)/((1+2*x)*(1+2*q*x) + x*x)) / 2
    return (1 - switch_miss) / (1 - ordinary_miss) - 1


def main():
    # With denominators cleared, the following identities have degree below
    # 12 in each variable, so a 12 x 12 grid certifies polynomial identity.
    for x in range(1, 13):
        for q in range(1, 13):
            n, d = evaluate(NUM, x, q), evaluate(DEN, x, q)
            assert F(n, d) == gain_from_receivers(F(x), F(q))
            nx = derivative(NUM, x, q, "x") * d - n * derivative(DEN, x, q, "x")
            nq = derivative(NUM, x, q, "q") * d - n * derivative(DEN, x, q, "q")
            assert nx == 4 * (1+x+q*x) * evaluate(P, x, q)
            assert nq == -4 * x * (2*x+1) * (1+x+q*x) * evaluate(Q, x, q)
        assert F(evaluate(NUM, x, 0), evaluate(DEN, x, 0)) == F(-x, 2*(x+2)*(2*x+1))
        assert F(evaluate(NUM, x, 1), evaluate(DEN, x, 1)) == F(x, 4*(5*x*x+4*x+1))

    # Degree in x is at most 3*5 + 5*4 = 35 because a determinant
    # monomial has three coefficients of P and five of Q.
    assert sum((len(f)-1)*m for f, m in RESULTANT_FACTORS) == 35
    for x in range(1, 37):
        assert resultant(x) == prod(polynomial(f, x)**m for f, m in RESULTANT_FACTORS)
    assert all(min(f) >= 0 and max(f) > 0 for f, _ in RESULTANT_FACTORS[:-1])
    assert all(v < 0 for v in T[:5]) and all(v > 0 for v in T[5:])

    # Descartes' rule gives exactly one positive root of T. In 0 < x < 1
    # the cubic Q in q has positive leading and quadratic coefficients and
    # a negative constant, hence exactly one positive root whatever its
    # linear coefficient. For the quadratic coefficient, use 51*x²-26*x⁴>0.
    x0 = F(4662784488767381, 10**16)
    x_box = (x0, x0 + F(1, 10**16))
    q0 = F(89315392457493, 10**14)
    q_box = (q0, q0 + F(1, 10**14))
    assert 0 < x_box[0] < x_box[1] < 1 and 0 < q_box[0] < q_box[1] < 1
    assert polynomial(T, x_box[0]) < 0 < polynomial(T, x_box[1])
    assert range_on_rectangle(Q, x_box, (q_box[0], q_box[0]))[1] < 0
    assert range_on_rectangle(Q, x_box, (q_box[1], q_box[1]))[0] > 0

    # On q=0 the gain is negative. On q=1 it peaks at x=1/sqrt(5),
    # with value (sqrt(5)-2)/8 < 3/100. The gain tends uniformly to
    # zero at x=0 and infinity from the coefficients of NUM and DEN.
    # For q>1 the unit-transmission ordinary receiver bounds the gain by
    # x / (4*((1+2*x)*(1+2*q*x)+x*x)), decreasing in q.
    assert F(224,100)**2 > 5
    assert gain_from_receivers(F(47,100), F(9,10)) > F(3,100)
    # Therefore the global maximum is attained in the interior and the
    # unique possible stationary point is the maximizer.
    nlo, nhi = range_on_rectangle(NUM, x_box, q_box)
    dlo, dhi = range_on_rectangle(DEN, x_box, q_box)
    assert nlo > 0 and dlo > 0
    low, high = nlo/dhi, nhi/dlo
    assert F(302320436839, 10**13) < low < high < F(302320436840, 10**13)
    print("Exact polynomial and stationary-point certificates passed.")
    print("Global relative power gain is between 3.02320436839% and 3.02320436840%.")


if __name__ == "__main__":
    main()
