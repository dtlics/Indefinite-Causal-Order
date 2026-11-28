"""Stable spin orientation, universal symmetric comparison and binary-alarm cost."""

from fractions import Fraction as F
from math import comb, cos, pi


def h2(m, l):
    return sum(l**(m-j)*(1-l)**j for j in range(m+1))


def test():
    s, q, limit = F(1, 16), F(3, 4), F(94409, 10**5)
    z = 1-s
    pi_lower = F(31415, 10000)
    transverse = s*(1+1/(2*pi_lower))/2
    lambda_bound = z+s*z/(pi_lower**2*(z-transverse))
    assert lambda_bound < limit
    def miss(n):
        return (limit*(1-q+q*limit)**n-(1-limit)*(1-q+q*(1-limit))**n)/(2*limit-1)
    for n in (0, 1, 6, 12):
        exact = sum(comb(n, m)*q**m*(1-q)**(n-m)*h2(m, limit) for m in range(n+1))
        assert exact == miss(n)
    block_miss = miss(12)**6*miss(8)
    assert miss(72) < F(4865, 10**5)
    assert block_miss < F(4981, 10**5)
    t_max = 4*s*(1-s)
    geometry = (2*s-3*s*s/2)*F(33, 32)
    base, power = 1-q*q*t_max, 40*geometry/t_max
    assert base**power.numerator > F(5158, 10**5)**power.denominator
    # Direct check of the finite-frequency prior at representative lags.
    for l in range(201):
        delta = pi*l/100
        mean = sum(2*(33-j)/(32*33)*(1-(1-float(s)+float(s)*cos(j*delta))**2)
                   for j in range(1, 33))
        assert mean < float(geometry)+1e-12
    print(f"Continual-band largest eigenvalue <= {float(lambda_bound):.9f}")
    print(f"Ordinary miss, 72 pooled contacts <= {float(miss(72)):.9f}; "
          f"80 blocked contacts <= {float(block_miss):.9f}")
    print(f"40 binary switched pairs have worst-case miss >= {float(base)**float(power):.9f}")


if __name__ == "__main__":
    test()
