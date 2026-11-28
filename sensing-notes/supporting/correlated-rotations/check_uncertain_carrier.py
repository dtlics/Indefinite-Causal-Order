"""Finite nuisance intervals and two-lag local identifiability for spin linewidth sensing."""

from fractions import Fraction
from math import cos, cosh, exp, isclose, log, pi, radians, sin, sinh, sqrt


def overlap(variance, axis_dot, correlation):
    return ((1 + axis_dot) * exp(-variance * (1 - correlation))
            + (1 - axis_dot) * exp(-variance * (1 + correlation))) / 2


def worst_success(phase_degrees, relative_variance=0, axis_degrees=0, loss=0):
    variance = 2 * log(2)
    narrow = overlap(variance * (1 + relative_variance),
                     cos(radians(60 + axis_degrees)), 0.75 * cos(radians(phase_degrees)))
    broad = overlap(variance * (1 - relative_variance),
                    cos(radians(60 - axis_degrees)), 0.25)
    return 0.5 + (1 - loss) * (narrow - broad) / 4


ordinary_ceiling = (1 + sinh(log(2) / 2) * sqrt(0.10501)) / 2
for arguments, expected in [((0,), 0.560766989008219), ((10,), 0.5587771616759141),
                            ((5, 0.01, 0.5), 0.5580347828666559),
                            ((5, 0.01, 0.5, 0.01), 0.5574544350379894)]:
    actual = worst_success(*arguments)
    assert isclose(actual, expected, abs_tol=1e-14) and actual > ordinary_ceiling

# Check the simpler expression against the actual Bell-change/order-plus probability.
for variance in [1, 2 * log(2), 1.7]:
    for axis_dot in [0.2, 0.5, 0.9]:
        for y in [0, 0.25, 0.75, 1]:
            c = -variance * y
            a = (1 - exp(-variance / 2)) / 2
            t = (1 - 2 * exp(-variance / 2) + exp(-variance) * cosh(c)) / 4
            s = exp(-variance) * sinh(c) / 4
            assert isclose(2 * a - 2 * t + 2 * axis_dot * s,
                           (1 - overlap(variance, axis_dot, y)) / 2, abs_tol=1e-14)

assert worst_success(13.2846) > ordinary_ceiling > worst_success(13.2847)
flags_full = [Fraction(k, 256) for k in (165, 76, 15)]
slopes_full = [Fraction(k, 256) for k in (-35, 44, -9)]
flags_half = [Fraction(k, 64) for k in (37, 24, 3)]
slopes_half = [Fraction(k, 16) for k in (-1, 1, 0)]


def fisher(probabilities, slopes):
    assert sum(probabilities) == 1 and sum(slopes) == 0
    return sum(dp * dp / probability for probability, dp in zip(probabilities, slopes))


def covariance(g, k, lag):
    return 2 * log(2) * exp(-g * lag) * cos(k * lag)


for lag in [1, 0.5]:
    g, k = log(2), pi
    dg = -lag * covariance(g, k, lag)
    dk = -2 * log(2) * lag * exp(-g * lag) * sin(k * lag)
    assert abs(dg * dk) < 1e-15
    if lag == 1:
        full_information = dg**2 * fisher(flags_full, slopes_full)
        assert abs(full_information - 0.0718764) < 5e-8
    else:
        half_information = dk**2 * fisher(flags_half, slopes_half)
        assert abs(half_information - 0.00412551) < 5e-9

print(f"worst-case switch {worst_success(5, 0.01, 0.5, 0.01):.9f}, "
      f"chronological ceiling {ordinary_ceiling:.9f}")
print(f"linewidth and carrier information per respective shot: {full_information:.9f}, "
      f"{half_information:.9f}")
