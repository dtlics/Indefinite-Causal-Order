"""Mixed preparation time and lag for the two-rotation linewidth model (Python 3)."""

import json
from bisect import bisect_right
from fractions import Fraction as F
from pathlib import Path

from check_lag import information_weights, log_interval
from check_real_carrier import cosine_upper, exponential_upper


def switched(q):
    """Lower bounds on lag, log-linewidth information per pair, and per dwell."""
    z_low, z_high = log_interval(q)
    v_low, v_high = log_interval(F(4))
    u_low = log_interval(v_low / z_high)[0]
    u_high = log_interval(v_high / z_low)[1]
    cosh, sinh = (q + 1/q)/2, (q - 1/q)/2
    return_probability = (8 + 5*cosh/4 + sinh) / 16
    plus_probability = (8 - 2*cosh - sinh) / 16
    minus_probability = 3*cosh/64
    slopes = [-(5*sinh/4 + cosh)/16, (2*sinh + cosh)/16, -3*sinh/64]
    fc = sum(d*d/p for d, p in zip(slopes, [return_probability, plus_probability,
                                             minus_probability], strict=True))
    return u_low, u_high, (u_low*z_low)**2*fc, u_low*z_low**2*fc


def fixed_carrier(cells):
    # Choose the physical carrier so that its first negative antinode has q=8/3.
    u_low, u_high, pair_switch, rate_switch = switched(F(8, 3))
    edges = [log_interval(F(b["lo"]))[0] for b in cells]
    bounds = [F(b["upper_millionths"], 10**6) for b in cells]
    assert bounds == sorted(bounds)
    v_high = log_interval(F(4))[1]
    ticks = 1024
    periods = 11
    max_pair, max_rate = F(0), F(0)
    for i in range(ticks * periods):
        zl, zr = F(i, ticks), F(i+1, ticks)
        distance = min(zl-int(zl), int(zl)+1-zr)
        w = v_high * exponential_upper(zl, u_low) * cosine_upper(distance)
        fc = bounds[bisect_right(edges, w)-1]
        max_pair = max(max_pair, (zr*u_high*w)**2*fc)
        max_rate = max(max_rate, zr*u_high*w**2*fc)
    tail_u = periods*u_high
    assert periods*u_low > 1
    tail_w = v_high * exponential_upper(F(periods), u_low)
    max_pair = max(max_pair, tail_u**2 * tail_w**2 * max(bounds))
    max_rate = max(max_rate, tail_u * tail_w**2 * max(bounds))
    gain = min(pair_switch/max_pair, rate_switch/max_rate)
    print(f"Fixed half-period in linewidth units {float(u_low):.8f}")
    print(f"Switch per pair {float(pair_switch):.8f}, per dwell {float(rate_switch):.8f}")
    print(f"Ordinary per pair {float(max_pair):.8f}, per dwell {float(max_rate):.8f}")
    print(f"Worst guaranteed ratio for any common overhead: {float(gain):.7f}")
    assert gain > F(105, 100)
    return (pair_switch, rate_switch), (max_pair, max_rate)


def adjustable_phase(cells):
    # Each rational q has an exactly specified negative-covariance antinode.
    bank = [switched(F(q, 100)) for q in (260, 269, 278, 284)]
    worst = F(100)
    for b in cells:
        cap = F(b["upper_millionths"], 10**6)
        a, b_rate = [cap*w for w in information_weights(F(b["lo"]), F(b["hi"]))]
        guaranteed = max(min(pair/a, rate/b_rate) for _, _, pair, rate in bank)
        worst = min(worst, guaranteed)
    print(f"Programmable quadrature, uniform ratio: {float(worst):.7f}")
    assert worst > F("1.0209")


if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("lag-cover.json").read_text())["intervals"]
    fixed_carrier(rows)
    adjustable_phase(rows)
