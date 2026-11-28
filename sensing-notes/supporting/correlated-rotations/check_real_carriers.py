"""Exact interval bounds for real Lorentzian carriers sampled at odd half periods."""

from fractions import Fraction as F
from functools import lru_cache


SCALE = 10**10
LOG2_LO, LOG2_HI = F(69314718055, 10**11), F(69314718057, 10**11)
atanh_partial = sum(2 * F(1, 3)**(2 * k + 1) / (2 * k + 1) for k in range(16))
assert LOG2_LO < atanh_partial < atanh_partial + 2 * F(1, 3)**33 / (33 * (1 - F(1, 9))) < LOG2_HI


def ceiling(q):
    return -(-q.numerator // q.denominator)


def ceil_div(a, b):
    return -(-a // b)


@lru_cache(maxsize=None)
def exp_positive(z):
    """Enclose exp(z/SCALE) with outward-rounded nonnegative Taylor terms."""
    assert 0 <= z <= 2 * SCALE
    lower_term = upper_term = lower_sum = upper_sum = SCALE
    for k in range(1, 21):
        lower_term = lower_term * z // (SCALE * k)
        upper_term = ceil_div(upper_term * z, SCALE * k)
        lower_sum += lower_term
        upper_sum += upper_term
    tail_bound = 2 * ceil_div(upper_term * z, SCALE * 21)
    return F(lower_sum, SCALE), F(upper_sum + tail_bound, SCALE)


@lru_cache(maxsize=None)
def end_point(index):
    u = F(index, 10000)
    elo, ehi = exp_positive(int(u * SCALE))
    zl, zh = 2 * LOG2_LO / ehi, 2 * LOG2_HI / elo
    exp_zlo = exp_positive(int(zl * SCALE))[0]
    exp_zhi = exp_positive(ceiling(zh * SCALE))[1]
    # Both hyperbolic functions grow with z > 0.
    return (zl, (exp_zlo + 1 / exp_zlo) / 2, (exp_zlo - 1 / exp_zlo) / 2,
            (exp_zhi + 1 / exp_zhi) / 2, (exp_zhi - 1 / exp_zhi) / 2)


@lru_cache(maxsize=None)
def cell_lower(index):
    """Uniform bounds for information per pair and per unit u on this interval."""
    u = F(index, 10000)
    z, c, s, _, _ = end_point(index + 5)
    _, _, _, c_upper, s_upper = end_point(index)
    return_den = 8 + F(5, 4) * c_upper + s_upper
    change_den = 8 - 2 * c - s
    assert 8 - 2 * c_upper - s_upper > 0
    fc_lower = (((F(5, 4) * s + c)**2 / return_den) +
                ((2 * s + c)**2 / change_den) + F(3, 4) * s**2 / c_upper) / 16
    return u**2 * z**2 * fc_lower, u * z**2 * fc_lower


def cover(ratio, left, right, resource, conventional, promised_percent):
    # pi < 22/7 is enough to prove there is an odd half-cycle in [left,right].
    assert F(44, 7 * ratio) <= F(right - left, 10000)
    assert F(left, 10000) > F(22, 7 * ratio) or F(22, 7 * ratio) <= F(right, 10000)
    lower = min(cell_lower(i)[resource] for i in range(left, right, 5))
    gain = lower / conventional - 1
    print(f"{'pair' if resource == 0 else 'lag '} R >= {ratio:3}: "
          f"information > {float(lower):.8f}; gain > {float(100 * gain):.5f}%")
    assert 100 * gain > promised_percent


# Upward-rounded bounds for every chronological receiver from adjustable-lag.md.
ordinary_pair, ordinary_time = F(36789, 10**6), F(118995, 10**6)
for row in [(22, 3270, 6140, 0, ordinary_pair, F(1, 10)),
            (32, 3600, 5600, 0, ordinary_pair, F(3)),
            (64, 4050, 5050, 0, ordinary_pair, F(6)),
            (128, 4300, 4800, 0, ordinary_pair, F(7)),
            (32, 970, 2940, 1, ordinary_time, F(1, 10)),
            (40, 1100, 2700, 1, ordinary_time, F(3)),
            (64, 1300, 2300, 1, ordinary_time, F(8)),
            (128, 1500, 2000, 1, ordinary_time, F(11))]:
    cover(*row)
