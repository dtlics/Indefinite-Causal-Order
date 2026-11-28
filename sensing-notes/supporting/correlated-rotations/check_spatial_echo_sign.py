"""Four live spin samples, spatial echo polarity, and matched ordinary clocks."""

from itertools import product
from math import comb, cos, cosh, exp, log, pi, sin, sinh, sqrt


def rotation(angle, axis):
    x, z = axis
    c, s = cos(angle/2), -1j*sin(angle/2)
    return ((c+s*z, s*x), (s*x, c-s*z))


def multiply(u, v):
    return [[sum(u[i][k]*v[k][j] for k in (0, 1)) for j in (0, 1)] for i in (0, 1)]


def direct_fringe(a, b, c, d):
    n, m = (0, 1), (1, 0)
    forward = multiply(rotation(d, m), rotation(a, n))
    reverse = multiply(rotation(c, n), rotation(b, m))
    return sum(forward[i][j]*reverse[i][j].conjugate()
               for i, j in product((0, 1), repeat=2)).real/2


def local_clocks(a, b, c, d):
    return cos((a-c)/2)*cos((b-d)/2)


def stay_at_site(a, b, c, d):
    return cos((a+c)/2)*cos((b+d)/2)


def gaussian_average(observable, variance, sign):
    """Expand in the exact 16 multilinear half-angle products and average them."""
    total = 0j
    for mask in product((0, 1), repeat=4):
        coefficient = observable(*(pi*entry for entry in mask))
        for eps in product((-1, 1), repeat=4):
            a, b, c, d = eps
            # Four diagonals and three edges: B0--A0--BT--AT.
            quadratic = variance*(4 + a*b + sign*a*d + c*d)
            moment = exp(-quadratic/8)
            for entry, e in zip(mask, eps):
                if entry:
                    moment *= -1j*e
            total += coefficient*moment/16
    assert abs(total.imag) < 1e-12
    return total.real


def binary_error(n, first, second, denominator):
    mass = sum(comb(n, k)*min(first**k*(denominator-first)**(n-k),
                              second**k*(denominator-second)**(n-k)) for k in range(n+1))
    return mass/(2*denominator**n)


def first_95(first, second, denominator):
    lo, hi = 0, 800
    while lo+1 < hi:
        mid = (lo+hi)//2
        if binary_error(mid, first, second, denominator) <= 0.05:
            hi = mid
        else:
            lo = mid
    assert binary_error(hi, first, second, denominator) <= .05 < binary_error(lo, first, second, denominator)
    return hi


def main():
    for v in [.01, .6, log(2), 3, 8*log(2), 9]:
        q = v/8
        for sign in (-1, 1):
            expected = exp(-v/2)*cosh(q)*(1-2*sign*sinh(q)**2)
            assert abs(gaussian_average(direct_fringe, v, sign)-expected) < 1e-12
            for obs, shift in [(local_clocks, -sign), (stay_at_site, sign)]:
                value = gaussian_average(obs, v, sign)
                assert abs(value - exp(-v/2)*cosh((2+shift)*q)) < 1e-12
    v = 8*log(2)
    for name, obs, exact in [("moving spin", direct_fringe, [507, 597]),
                             ("local clocks", local_clocks, [552, 642]),
                             ("same-site paths", stay_at_site, [642, 552])]:
        probs = [(1+gaussian_average(obs, v, s))/2 for s in (1, -1)]
        assert all(abs(p-n/1024) < 1e-12 for p, n in zip(probs, exact))
        n95 = first_95(*exact, 1024)
        print(name, "Pr(X+) =", exact, "/1024, first 95% =", n95,
              "success =", round(1-binary_error(n95, *exact, 1024), 8))
    t = (2*sqrt(2)-1)/7
    print("best equal-power variance", -4*log(t), "TV", sqrt(t)*(1+t)*(1-t)**2/4)
    print("repeated parity success at n=100", 1-binary_error(100, 507, 597, 1024))
    for index in range(-1000, 1001):
        lag, delay, ell = index/100, 3, 1
        def kernel(t):
            return max(1-abs(t)/ell, 0)*cos(50*t)
        plus = (kernel(lag)+kernel(lag-delay))/2
        minus = (kernel(lag)-kernel(lag-delay))/2
        assert abs(plus) == abs(minus)


if __name__ == "__main__":
    main()
