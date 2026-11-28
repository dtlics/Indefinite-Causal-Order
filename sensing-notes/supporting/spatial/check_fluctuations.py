"""Reproduce point/exposure bounds and an independent SU(2) moment check.

Uses the Python standard library. Times below are expressed in 1/lambda.
"""

from fractions import Fraction
from math import exp, log, sinh


def point_gap(d, r):
    c = (d - 1) / (d + 1)
    return (r * (1 - r) * c**2 - (1 - r**2) / (2 * (d + 1))) / 4


def window_gap(d, lag, width):
    if not 0 < width <= lag:
        raise ValueError("Require disjoint positive-width exposures")
    c = (d - 1) / (d + 1)
    h = exp(-(lag + width))

    def averaged_survival(power):
        x = power * width / 2
        return exp(-power * lag) * (sinh(x) / x)**2

    reset = c**2 * h * (1 - averaged_survival(1))**2 / (1 - h)
    smooth = (1 - averaged_survival(2)) / (2 * (d + 1))
    return (reset - smooth) / 4


def four_window_gap(d, gaps, width):
    if len(gaps) != 3 or width < 0 or width > min(gaps):
        raise ValueError("Four time-ordered exposure windows are required")
    left, middle, right = gaps
    c = (d - 1) / (d + 1)

    def moment(k):
        def exposure(weight):
            x = width * weight / 2
            return sinh(x) / x if x else 1
        return (exp(-left - right - k * middle) *
                exposure(1)**2 * exposure(1 - k)**2)

    bound = (c**2 * (moment(1) - moment(2))
             - (moment(0) - moment(2)) / (2 * (d + 1))) / 4
    if not width:
        assert abs(bound - exp(-left - right) * point_gap(d, exp(-middle))) < 1e-14
    return bound


def haar_variance(d):
    """Direct Dirichlet calculation for the same/different rows and columns."""
    fourth = Fraction(24, d * (d + 1) * (d + 2) * (d + 3))
    same = fourth / 6
    distinct = Fraction(2, d * (d - 1)) * (
        Fraction(2, d * (d + 1))
        - Fraction(4, d * (d + 1) * (d + 2))
        + same
    )
    variance = fourth + 2 * (d - 1) * same + (d - 1)**2 * distinct
    variance -= Fraction(4, (d + 1)**2)
    assert variance == Fraction(4 * (d - 1), d**2 * (d + 1)**2 * (d + 3))
    return variance


def qubit_exact(r):
    # For x the relative cosine between Bloch axes, Y=(2+P2(x))/3.
    # P2(x)^2=1/5+(2/7)P2(x)+(18/35)P4(x).
    # For Brownian axes, <P_l(x)>=r^(l(l+1)/6).
    variance_reset = (r + (1 - r) / 5 - r**2) / 9
    variance_smooth = (1 / 5 + 2 * r / 7 + 18 * r**(10 / 3) / 35 - r**2) / 9
    gap = (variance_reset - variance_smooth) / 4
    assert abs(gap - (r - r**(10 / 3)) / 70) < 1e-14
    return gap


if __name__ == "__main__":
    for d in [2, 4, 8, 16, 64, 1024]:
        print(f"d={d:4d}  Haar var={float(haar_variance(d)):.8f}  "
              f"point gap lower={point_gap(d, 0.5):.8f}  "
              f"window gap lower={window_gap(d, log(2), 0.2):.8f}")
    print(f"qubit exact point gap={qubit_exact(0.5):.8f}")
    for width in (0, 0.05, 0.09):
        gap = four_window_gap(8, (0.1, log(2), 0.3), width)
        print(f"d=8 four distinct cells, width={width}: gap lower={gap:.8f}")
    assert point_gap(4, 0.5) > 0
    assert window_gap(8, log(2), 0.2) > 0.0156
