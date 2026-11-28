"""Exact finite packet bounds for the stationary, masked Pauli search.

Python 3 standard library. The Bessel series and square-root enclosures
use rational arithmetic; the integer packet counts are bracketed from
both directions. The vector completion is checked over rational complex
coordinates represented as real vectors of twice the length.
"""

from fractions import Fraction as F
from math import ceil, isqrt


def drive_probability():
    # J0(16/5) = sum_k (-64/25)^k/(k!)^2. After k=1, terms decrease.
    term = value = F(1)
    for k in range(1, 25):
        term *= F(-64, 25*k*k)
        value += term
    other = value + term * F(-64, 25*25*25)
    return (1-max(value, other))/2, (1-min(value, other))/2


def sqrt_interval(value):
    scale = 10**24
    lower = isqrt(value.numerator * scale**2 // value.denominator)
    return F(lower, scale), F(lower + 1, scale)


def required_packets(locations, dimension, delta=F(1, 20), tuned=False):
    low, high = drive_probability()
    assert F(1, 2) < low <= high < F(2, 3)
    x2 = F(locations, dimension**2-1)
    xlow, xhigh = sqrt_interval(x2)
    # q(1-q) decreases throughout this interval.
    clow = 2 + 4*low*xlow + 8*high*(1-high)*x2
    chigh = 2 + 4*high*xhigh + 8*low*(1-low)*x2
    if tuned:
        d2 = dimension**2-1
        sqrt_m_low, sqrt_m_high = sqrt_interval(F(locations))
        sqrt_q_low, _ = sqrt_interval(low)
        _, sqrt_q_high = sqrt_interval(high)
        lambda2_low, lambda2_high = 4*high*(1-high), 4*low*(1-low)
        cross_low = min(4*sqrt_q_low*xlow, 4*low*xlow+2*lambda2_low*sqrt_m_low/d2)
        cross_high = min(4*sqrt_q_high*xhigh, 4*high*xhigh+2*lambda2_high*sqrt_m_high/d2)
        for percent in range(100):
            t = F(percent, 100)
            a = (1-t)/(1+t)
            clow = min(clow, max(2, (low/(1-low)+t*t)/(1-t*t))
                       + cross_low + lambda2_low*x2*a)
            chigh = min(chigh, max(2, (high/(1-high)+t*t)/(1-t*t))
                        + cross_high + lambda2_high*x2*a)
    zlo, zhi = sqrt_interval(1-F(1, locations))
    elo, ehi = sqrt_interval(delta)
    low_count = ceil(locations * max(0, zlo-ehi)**2 / chigh)
    high_count = ceil(locations * max(0, zhi-elo)**2 / clow)
    assert low_count == high_count
    return low_count


def vector_sum(a, b, left, right):
    return tuple(left*x+right*y for x, y in zip(a, b))


def squared(a):
    return sum(x*x for x in a)


def check_vector_identity():
    # This vector identity is coordinatewise the complex-Hilbert-space
    # identity after writing each component as its real and imaginary parts.
    a = tuple(map(F, (2, -7, 4, 3)))
    b = (F(1, 2), F(-4, 3), F(5, 2), F(7, 4))
    y = (F(-5, 9), F(2, 3), F(-7, 3), F(3, 5))
    for i, j in ((1, 1), (3, 4), (7, 2)):
        q = F(i*i, i*i+j*j)
        tau = 1-2*q
        eta = F(2*i*j, i*i+j*j)
        ratio = F(i, j)
        assert eta**2 == 1-tau**2 and eta*ratio == 1-tau
        out = vector_sum(b, y, tau, eta**2)
        change = squared(vector_sum(a, out, 1, -1))-squared(vector_sum(a, b, 1, -1))
        upper = squared(vector_sum(a, y, ratio, -eta))
        optimum = vector_sum(a, y, 1/(1+tau), tau)
        assert upper-change == eta**2*squared(vector_sum(b, optimum, 1, -1))
        c = tuple(reversed(a))
        for t in (F(0), F(1, 2), F(13, 20), F(9, 10)):
            # z=b here is the bare a_m(beta) in the two-row completion.
            null1 = vector_sum(b, y, 1, tau)
            marked1 = vector_sum(b, y, tau, 1)
            null2 = vector_sum(b, y, 0, eta)
            marked2 = vector_sum(b, y, t*eta, 0)
            delta = (squared(vector_sum(a, marked1, 1, -1))
                     + squared(vector_sum(c, marked2, 1, -1))
                     - squared(vector_sum(a, null1, 1, -1))
                     - squared(vector_sum(c, null2, 1, -1)))
            drive = vector_sum(a, c, ratio, -t)
            cross = vector_sum(c, a, 1, -ratio)
            upper = squared(drive)/(1-t*t)+2*eta*sum(x*w for x, w in zip(cross, y))
            opt = vector_sum(drive, b, 1/((1-t*t)*eta), -1)
            assert upper-delta == (1-t*t)*eta**2*squared(opt)


def check_asymptotic():
    low, high = drive_probability()
    # d >= 2 sqrt(M) asymptotically. Conservatively evaluate x=1/2.
    rate_den_upper = 2 + 2*high + 2*low*(1-low)
    _, error_root_upper = sqrt_interval(F(1, 20))
    lower = (1-error_root_upper)**2 / rate_den_upper
    assert lower > F(1599, 10000) > F(158, 1000)
    return float(lower)


def check_partial_row():
    """Upper-bound the denominator using rational rounding at explicit attenuations."""
    qlo, qhi = drive_probability()
    ratio_hi = qhi / (1-qhi)
    lambda2_hi = 4*qlo*(1-qlo)
    for m, d, permille, expected in (
            (1024, 16, 417, 65), (1024, 128, 139, 228),
            (4096, 8, 799, 68), (4096, 32, 416, 262), (4096, 256, 139, 913)):
        t = F(permille, 1000)
        x2 = F(m, d*d-1)
        xhi = sqrt_interval(x2)[1]
        d_lo = sqrt_interval(F(d*d-1))[0]
        cross = min(4*sqrt_interval(qhi)[1], 4*qhi + 2*lambda2_hi/d_lo)
        cost = (max(2, (ratio_hi+t*t)/(1-t*t)) + xhi*cross
                + lambda2_hi*x2*(1-t)/(1+t))
        gap = sqrt_interval(1-F(1, m))[0] - sqrt_interval(F(1, 20))[1]
        floor = ceil(m*gap**2/cost)
        assert floor == expected
        print(f"Partial row, M={m}, d={d}, t={float(t):.3f}: at least {floor}.")
    d_lo = sqrt_interval(F(63))[0]
    cross = min(4*sqrt_interval(qhi)[1], 4*qhi + 2*lambda2_hi/d_lo)
    leading = 2*sqrt_interval(qhi)[1] + cross
    lower = (1-sqrt_interval(F(1, 20))[1])**2 * d_lo / leading
    assert lower > F(1065, 1000)
    # At coefficient 1.0191 the first rising fringe is already above .95.
    angle = 2*qlo*F(10191, 10000)
    term = value = angle
    for n in range(1, 8):
        term *= -angle**2 / ((2*n)*(2*n+1))
        value += term
    assert 0 < angle < F(3, 2) and value**2 > F(95, 100)


if __name__ == "__main__":
    check_vector_identity()
    check_partial_row()
    dims = (8, 16, 32, 64, 128, 256, 512)
    expected = {1024: (15, 43, 96, 164, 223, 262, 284),
                4096: (18, 60, 171, 384, 655, 891, 1047)}
    expected_tuned = {1024: (33, 65, 115, 176, 228, 264, 285),
                      4096: (68, 136, 262, 463, 706, 913, 1055)}
    for m, numbers in expected.items():
        values = tuple(required_packets(m, d) for d in dims)
        assert values == numbers
        tuned = tuple(required_packets(m, d, tuned=True) for d in dims)
        assert tuned == expected_tuned[m]
        print(f"{m} locations, direct: {values}; tuned: {tuned}.")
    for m, deadline, boundary in ((1024, 34, 16), (4096, 67, 8),
                                  (1024, 194, 128), (4096, 780, 256)):
        assert (required_packets(m, boundary//2, tuned=True) <= deadline
                < required_packets(m, boundary, tuned=True))
    low, high = drive_probability()
    print(f"Mark probability {float((low+high)/2):.10f}.")
    print(f"Asymptotic 95% lower coefficient at d/sqrt(M) >= 2: {check_asymptotic():.8f}.")
