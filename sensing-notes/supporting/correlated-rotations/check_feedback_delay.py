"""First-contact feedback bounds from the verified covariance dual cover. Python 3."""
import json
from fractions import Fraction as F
from pathlib import Path

from check_lag import information_weights, log_interval, matrices


def dual_coordinates(data):
    coordinates = {}
    for label, gauge in data["gauges"].items():
        _, y = matrices(gauge, data["den"])
        scalar = (y[0][0] + y[3][3] + 2*y[0][3]) / 2
        vector = (sum(y[i][i] for i in range(4)) - scalar) / 3
        coordinates[label] = (scalar, vector)
    for cell in data["intervals"]:
        first = []
        for name in ("neg", "pos"):
            label, shift = cell["g"][name]
            first.append(tuple(value + F(shift, data["den"]) for value in coordinates[label]))
        yield cell, tuple(map(max, zip(*first, strict=True)))


def feedback_bounds(data):
    sector_pair = [F(0), F(0)]
    sector_dwell = [F(0), F(0)]
    for cell, values in dual_coordinates(data):
        pair, dwell = information_weights(F(cell["lo"]), F(cell["hi"]))
        for j, value in enumerate(values):
            assert value >= 0
            sector_pair[j] = max(sector_pair[j], pair*value)
            sector_dwell[j] = max(sector_dwell[j], dwell*value)
    pair = (sector_pair[0] + 3*sector_pair[1])/2
    dwell = max(sector_dwell[0]*F(2, 3), sector_dwell[1]*6)
    assert pair < F(".03757662") and dwell < F(".340312")
    print("Current-packet feedback, pair cap and expected dwell cap:",
          f"{float(pair):.10f}, {float(dwell):.10f}")
    return pair, dwell


def live_examples(pair, dwell):
    # Lower numerical roundings from check_live_clock.py for its half-period readout.
    for info, target_gain, threshold in [
            (F(".0653671"), F("1.7395"), F(".1651")),
            (F(".0502628"), F("1.3376"), F(".4931"))]:
        assert info/pair > target_gain
        # Machin's identity and alternating arctangent enclose pi.
        def arctan_bounds(x):
            lower = sum((-1)**n * x**(2*n+1)/(2*n+1) for n in range(16))
            return lower, lower+x**33/33

        a_low, a_high = arctan_bounds(F(1, 5))
        b_low, b_high = arctan_bounds(F(1, 239))
        pi_high = 16*a_high - 4*b_low
        assert 16*a_low - 4*b_high > F("3.14159")
        threshold_needed = (pi_high/10 - info/dwell)/(info/pair - 1)
        assert threshold_needed < threshold
        print("Live gain factor per attempt, sufficient Gamma*t_c:",
              f"{float(info/pair):.7f}, {float(threshold):.4f}")
    assert F(".41128")/dwell > F("1.2085")


def postselected_clock():
    # At the fixed stored half-period, keep only a first triplet before waiting.
    q = F(8, 3)
    t, s = (q+1/q)/32, -(q-1/q)/32
    v_low = log_interval(F(4))[0]
    z_low, z_high = log_interval(q)
    u_low = log_interval(v_low/z_high)[0]
    conditional = s*s/(t*(F(1, 4)-t))
    rate = u_low*z_low*z_low*conditional
    assert rate > F(".115")
    print(f"Ordinary first-triplet-only dwell rate at q=8/3: {float(rate):.9f}")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("lag-cover.json").read_text())
    live_examples(*feedback_bounds(data))
    postselected_clock()
