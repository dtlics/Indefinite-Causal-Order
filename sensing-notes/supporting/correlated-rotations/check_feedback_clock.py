"""One live readout versus both first-contact-feedback limits. Standard library."""
from fractions import Fraction as F
from functools import lru_cache
from check_lag import log_interval, round_out


PAIR = F(".03757662")
DWELL = F(".340312")
V_LOW, V_HIGH = log_interval(F(4))


@lru_cache(maxsize=None)
def exp_bounds(x):
    assert 0 <= x <= 2
    term = total = F(1)
    for k in range(1, 23):
        term = term*x/k
        total += term
    # Successive terms after the first omitted one have ratio at most 2/24.
    upper = total + (term*x/23)/(1-F(2, 24))
    return round_out(total, False), round_out(upper, True)


def one_bit(left, right, visibility, survival):
    """Lower bounds valid for every antinode with u in [left,right]."""
    z = round_out(V_LOW / exp_bounds(right)[1], False)
    ez = exp_bounds(z)[0]
    sinh, cosh = (ez - 1/ez)/2, (ez + 1/ez)/2
    k = F(3, 8)
    flip = (1-visibility)/2
    # For the actual z >= our lower z, both the Bell-return probability and
    # the magnitude of its negative derivative increase as z increases.
    p_return_min = F(1, 2) + (F(5, 4)*cosh + sinh)/16
    negative_slope_min = (F(5, 4)*sinh + cosh)/16
    p_plus_max = k*(1 - ez/4)
    readout_max = visibility*p_plus_max + flip*(1-p_return_min)
    assert 0 < readout_max < F(1, 2)
    rate_slope_min = visibility*k*ez/4 + flip*negative_slope_min
    fc_min = survival * rate_slope_min**2/(readout_max*(1-readout_max))
    rate = left*z*z*fc_min
    return left*rate, rate


def all_overheads(left, right, visibility=F(1), survival=F(1)):
    j, rate = one_bit(left, right, visibility, survival)
    return min(j/PAIR, rate/DWELL)


if __name__ == "__main__":
    u = F(1, 9)
    for visibility, survival, minimum in ((1, 1, "1.09326"), (".99", ".99", "1.05379"),
                                         (".98", ".98", "1.01578")):
        v, s = F(visibility), F(survival)
        factor = all_overheads(u, u, v, s)
        assert factor > F(minimum)
        pair, rate = one_bit(u, u, v, s)
        print(f"R=9pi V={float(v):.2f} eta={float(s):.2f}: J>{float(pair):.8f}, "
              f"J/u>{float(rate):.8f}, ratio>{minimum}")
    for carrier, l, r, promised in [(160, 983, 1377, "1.008"), (200, 1006, 1321, "1.025"),
                                    (256, 1026, 1273, "1.040")]:
        # Adjacent odd half-periods differ by 2*pi/R; pi < 22/7.
        assert F(44, 7*carrier) <= F(r-l, 10000)
        floor = min(all_overheads(F(i, 10000), F(i+1, 10000)) for i in range(l, r))
        print(f"Every real R >= {carrier}: uniform gain factor {float(floor):.7f}")
        assert floor > F(promised)
