"""Polarities, false-alarm allocation, and finite-pulse robustness with rationals."""

from fractions import Fraction as F
from itertools import product
from math import isqrt


def sqrt_upper(x):
    scale = 10**12
    return F(isqrt(x.numerator*scale**2//x.denominator)+1, scale)


def bounds(r):
    q, s, eta, v = F(3, 4), F(1, 16), F(9, 10), F(99, 100)
    alpha_zero = eta*(1-v)*q*(1-q)
    A = 2*s-3*s*s/2
    alpha = alpha_zero*(1+r)
    geometry = A*F(33, 32)
    B = 2*q*s*F(33, 32)
    l2 = q/(16*(1-q))
    q2m = q*q*F(7, 12)
    assert B > geometry*q2m and B > geometry**2*q2m*l2
    upper = (alpha*(1+geometry*l2) + (1-r)*geometry*q2m + r*B
             + 2*sqrt_upper(alpha*((1-r)*geometry**2*q2m*l2+r*B)))
    switch = alpha_zero*(1-r)+eta*(1+v)*q*q*A/2
    return switch, upper, alpha


def check():
    for rho, c in product((F(-3, 25), F(0), F(3, 25), F(1)), (F(7, 8), F(15, 16), F(1))):
        plus = minus = F(0)
        q = F(3, 4)
        for e1, e2 in product((-1, 1), repeat=2):
            weight = (1+rho*e1*e2)/4
            # Changed Bell weight of the sum/difference of the two ordered products.
            minus += weight*q*q*(e1*e2)**2*(1-c*c)
            plus += weight*q*(1-q)*(e1*e1+e2*e2+2*e1*e2*c)
        assert minus == q*q*(1-c*c)
        assert plus == 2*q*(1-q)*(1+rho*c)
    for r in (F(0), F(1, 20), F(3, 25), F(7, 50)):
        lower, upper, alpha = bounds(r)
        assert lower > upper
        print(f"r={float(r):.3f}, size={float(alpha):.9f}, switch>={float(lower):.9f}, "
              f"ordinary<={float(upper):.9f}")
        if r == F(3, 25):
            assert lower > F(61498, 10**6) and upper < F(58702, 10**6)
        if r == F(1, 20):
            # 355/113 is above pi. Two replacements at sin(beta)=1/4, k=0.10.
            extra = 2*(F(355, 113)/3)*F(1, 4)*F(1, 10)/4
            finite_upper = (sqrt_upper(upper)+extra)**2
            finite_lower = (1-r)*F(61052, 10**6)
            assert finite_lower > F(57999, 10**6) > F(57413, 10**6) > finite_upper
            print(f"finite width 0.10: lower {float(finite_lower):.9f}, upper {float(finite_upper):.9f}")


if __name__ == "__main__":
    check()
