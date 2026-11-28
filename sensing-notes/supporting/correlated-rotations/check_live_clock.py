"""Live Gaussian linewidth. Interval check of the finite clock and high-carrier bounds."""

from decimal import Decimal as D, getcontext
from fractions import Fraction as F


getcontext().prec = 44


class Box:
    """Fixed-point rational intervals, used for the short scalar expressions below."""

    def __init__(self, low, high=None):
        grid = 10**18
        if isinstance(low, Box):
            self.low, self.high = low.low, low.high
            return
        lower, upper = F(low), F(low if high is None else high)
        self.low = F(lower * grid // 1, grid)
        self.high = -F((-upper) * grid // 1, grid)
        assert self.low <= self.high

    def __add__(self, other):
        b = Box(other)
        return Box(self.low + b.low, self.high + b.high)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.high, -self.low)

    def __sub__(self, other):
        return self + -Box(other)

    def __rsub__(self, other):
        return Box(other) - self

    def __mul__(self, other):
        b = Box(other)
        products = [x * y for x in (self.low, self.high) for y in (b.low, b.high)]
        return Box(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = Box(other)
        assert b.low > 0
        return self * Box(1 / b.high, 1 / b.low)

    def exp(self):
        # Decimal.exp is correctly rounded; one ulp outwards encloses the result.
        # Both endpoints are finite decimals on the 10^18 rational grid.
        lo = (D(self.low.numerator) / D(self.low.denominator)).exp().next_minus()
        hi = (D(self.high.numerator) / D(self.high.denominator)).exp().next_plus()
        return Box(F(lo), F(hi))


def fourier_constants():
    # Machin's pi identity and the positive atanh series for ln(2).
    def atan(x):
        partial = sum((-1)**k * x**(2*k+1) / (2*k+1) for k in range(16))
        return Box(partial, partial + x**33 / 33)

    pi = 16 * atan(F(1, 5)) - 4 * atan(F(1, 239))
    partial = sum(2 * F(1, 3)**(2*k+1) / (2*k+1) for k in range(18))
    log2 = Box(partial, partial + 2 * F(1, 3)**37 / (37 * (1 - F(1, 9))))
    return pi, 2 * log2


def live_information(u, variance, visibility):
    z = variance * (-u).exp()
    cosh = (z.exp() + (-z).exp()) / 2
    sinh = (z.exp() - (-z).exp()) / 2
    bell = Box(F(1, 2)) + (F(5, 4) * cosh + sinh) / 16
    d_bell = -(F(5, 4) * sinh + cosh) / 16
    d_plus = F(3, 8) * (z - variance).exp()
    plus = F(3, 8) - d_plus
    minus = 1 - bell - plus
    d_minus = -d_bell - d_plus
    a, b = (1 + visibility) / 2, (1 - visibility) / 2
    probabilities = (bell, a*plus + b*minus, b*plus + a*minus)
    derivatives = (d_bell, a*d_plus + b*d_minus, b*d_plus + a*d_minus)
    score = sum(d*d/p for d, p in zip(derivatives, probabilities))
    return score * u*u*z*z


pi, variance = fourier_constants()
lag = pi / 10
per_pair, per_dwell = F(36789, 10**6), F(118995, 10**6)
z = variance * (-lag).exp()
same_site = (lag*z)*(lag*z) / ((2*(variance-z)).exp()-1)
assert F('0.09102417') < same_site.low and same_site.high < F('0.09102418')
for visibility, surviving, promised in [(1, 1, '1.7485'), ('0.9', '0.9', '1.3445'),
                                       ('0.8', '0.9', '1.1434'), ('0.75', '0.9', '1.0530')]:
    info = F(surviving) * live_information(lag, variance, F(visibility))
    rate = info / lag
    factor = min(info.low / per_pair, rate.low / per_dwell)
    print(f"V={visibility} survival={surviving}: I/pair {float(info.low):.9f}, "
          f"I/dwell {float(rate.low):.9f}, all-clock factor > {float(factor):.8f}")
    assert factor > F(promised)
    if visibility == '0.9':
        assert info.low / per_dwell - lag.high > F('0.1082')
        assert info.low / per_pair - 1 > F('0.3662')

for ratio, factor in [(16, '1.71'), (32, '2.73'), (64, '3.45'), (128, '3.88')]:
    lower = F(3, 8) * variance * (-2 * (1 + variance) * pi / ratio).exp()
    assert lower.low / per_dwell > F(factor)
    print(f"omega/Gamma >= {ratio}: one-bit ideal information/dwell > {float(lower.low):.8f}")
