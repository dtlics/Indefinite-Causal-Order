"""Exact finite checks of the thermal-contact proof, using Python 3 only."""
from fractions import Fraction as F
from itertools import product


def mat(a, b, c, d):
    return ((a, b), (c, d))


def diag(a, b):
    return mat(a, 0, 0, b)


def transpose(x):
    return tuple(zip(*x))


def mul(x, y):
    return tuple(tuple(sum(a*b for a, b in zip(row, column))
                       for column in zip(*y)) for row in x)


def scaled(a, x):
    return tuple(tuple(a*v for v in row) for row in x)


def add(*xs):
    return tuple(tuple(sum(v) for v in zip(*rows)) for rows in zip(*xs))


def gram(left, right):
    return add(*(mul(transpose(a), b) for a, b in zip(left, right)))


def check_pair(a, b, s, j):
    """a,b=sqrt(1-p),sqrt(p) and s,j=sqrt(1-g),sqrt(g)."""
    assert a*a+b*b == s*s+j*j == 1
    p, g = b*b, j*j
    assert p < F(1, 2)
    A = 1-g*p
    u = g/(p*A)
    loss = g*(1-2*p)*(1-g)/(p*(1-p)*A*A)

    k = [diag(a, a*s), diag(b*s, b),
         mat(0, a*j, 0, 0), mat(0, 0, b*j, 0)]
    da, db = -1/(2*a), 1/(2*b)
    rotation = s/(2*a*b*A)
    d = [add(diag(da, da*s), scaled(rotation, k[1])),
         add(diag(db*s, db), scaled(-rotation, k[0])),
         mat(0, da*j, 0, 0), mat(0, 0, db*j, 0)]
    assert gram(k, k) == diag(1, 1)
    assert gram(d, k) == diag(0, 0)
    assert scaled(4, gram(d, d)) == diag(u, u-loss)

    # The two control branches have the same Gram matrix by relabeling.
    derivatives = [add(mul(d[n], k[m]), mul(k[n], d[m]))
                   for n, m in product(range(4), repeat=2)]
    upper = scaled(4, gram(derivatives, derivatives))
    assert upper == diag(2*u-g*p*loss, 2*u-(2-g*(1-p))*loss)
    assert max(upper[0][0], upper[1][1]) < 2*u


def main():
    weights = [(F(4, 5), F(3, 5)), (F(12, 13), F(5, 13)),
               (F(24, 25), F(7, 25))]
    for (a, b), (s, j) in product(weights, repeat=2):
        check_pair(a, b, s, j)
        check_pair(a, b, j, s)
    p, g = F(1, 5), F(1, 2)
    u = g/(p*(1-g*p))
    loss = g*(1-2*p)*(1-g)/(p*(1-p)*(1-g*p)**2)
    assert 2*u == F(50, 9) and 2*u-g*p*loss == F(1175, 216)
    print("At p=1/5 and g=1/2: ordered optimum 50/9; bare switch <= 1175/216.")

    for ra, rb in [(F(2, 5), F(4, 5)), (F(1, 3), F(3, 4))]:
        a, b = ra*ra, rb*rb
        x = rb/(ra+rb)
        variance_rate = 1/(x*a)+1/((1-x)*b)
        assert 1/variance_rate == a*b/(ra+rb)**2
        assert -1/(a*x*x)+1/(b*(1-x)**2) == 0
    print("18 rational Kraus gauges, both order branches, and detailed balance passed.")


if __name__ == "__main__":
    main()
