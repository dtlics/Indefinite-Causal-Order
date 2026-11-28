"""Check the finite guarantees in the passive optical router note."""

from fractions import Fraction as F
from math import asin, ceil, comb, cos, pi, sin, sqrt


def binomial_majority(n, p):
    return sum(comb(n, k) * p**k * (1-p)**(n-k) for k in range(n//2+1, n+1))


def endpoint_overlap_cost(left, right):
    return 1 - (left * right + sqrt((1-left**2)*(1-right**2)))


def main():
    delta_phase = pi/32
    floor_phase = 64 * (1 - 2*sqrt(.1*.9)) / (2*sin(delta_phase/2))
    assert 260.8 < floor_phase < 261
    assert cos(32*delta_phase) == -1
    print("Differential phase: 32 ideal switches versus at least", ceil(floor_phase))

    success = binomial_majority(5, F(7,10))
    assert success == F(20923, 25000)
    coefficient = F(1,2)  # 1 - [(-1/2)(1/2) + (3/4)]
    assert abs(float(coefficient)-endpoint_overlap_cost(-.5,.5)) < 1e-14
    required = ceil((1 - F(4,5))*256/coefficient)
    assert required == 103 and success > F(4,5)
    print("Correlation: five-pair success", float(success), "ordinary floor", required)

    ordinary_success = .5 * (1 + sqrt(1 - (1-2/8)**2))
    assert .830718 < ordinary_success < .830720
    print("Nine optical modes:", ordinary_success, "ordinary upper versus 0.85 switch")

    f, d, delta = .1, 64, pi/2
    c = (1 - cos(2*(1-2*f)*delta))/4
    fi = c/(1-c)
    upper = 4*max(sin(f*delta)**2, sin((1-f)*delta)**2/d)
    assert .825664 < fi < .825666 and .097886 < upper < .097888
    print("Distributed phase: FI for switch", fi, "ordinary upper", upper)


if __name__ == "__main__":
    main()
