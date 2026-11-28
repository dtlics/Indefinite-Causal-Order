"""Compare chronological and switched thermometry per two base dwell times."""

import math


BASE_RATE_TIME = -62 * math.log(0.994) / 3
DEPHASING = 0.15
LOW, HIGH = 1 / 3, 31 / 33


def outcome(kind, gap, dwell, log_temp, log_coupling, log_dephasing):
    x = math.atanh(gap) * math.exp(-log_temp)
    polarization = math.tanh(x)
    relaxation = BASE_RATE_TIME * math.exp(log_coupling) * dwell / polarization
    survival = math.exp(-relaxation)
    transverse = math.exp(dwell * (math.log(DEPHASING) + log_dephasing) - relaxation / 2)
    if kind == "mixed":
        output_polarization = polarization * (1 - survival)
        return (1 - output_polarization**2) / 4
    if kind == "bell":
        return (1 + 2 * transverse + survival) / 4
    raise ValueError(kind)


def probability_and_gradient(kind, gap, dwell):
    x = math.atanh(gap)
    du = -x * (1 - gap**2)
    relaxation = BASE_RATE_TIME * dwell / gap
    survival = math.exp(-relaxation)
    transverse = DEPHASING**dwell * math.exp(-relaxation / 2)
    ds_temp = survival * relaxation * du / gap
    ds_rate = -survival * relaxation
    if kind == "mixed":
        displacement = gap * (1 - survival)
        gradient = [-displacement * (du * (1 - survival) - gap * ds_temp) / 2,
                    displacement * gap * ds_rate / 2, 0]
    else:
        gradient = [(ds_temp + transverse * relaxation * du / gap) / 4,
                    (ds_rate - transverse * relaxation) / 4, dwell * transverse / 2]
    p = outcome(kind, gap, dwell, 0, 0, 0)
    delta = 1e-5
    for i in range(3):
        step = [0, 0, 0]
        step[i] = delta
        plus = outcome(kind, gap, dwell, *step)
        step[i] = -delta
        minus = outcome(kind, gap, dwell, *step)
        assert math.isclose((plus - minus) / (2 * delta), gradient[i], abs_tol=3e-10)
    return p, gradient


def information_per_time(schedule):
    matrix = [[0.0] * 3 for _ in range(3)]
    time = 0
    for kind, gap, dwell, pairs in schedule:
        time += dwell * pairs
        p, gradient = probability_and_gradient(kind, gap, dwell)
        copies = (2 if kind == "bell" else 1) * pairs
        for i in range(3):
            for j in range(3):
                matrix[i][j] += copies * gradient[i] * gradient[j] / (p * (1 - p))
    t, a, b = matrix[0]
    c, d, e = matrix[1][1], matrix[1][2], matrix[2][2]
    det = c * e - d * d
    assert det > 0
    return (t - (e * a*a - 2*d*a*b + c*b*b) / det) / time


if __name__ == "__main__":
    bench_lossy, bench_ideal, ordered_bound = 0.0060451043, 0.00748679, 0.005582
    short = [("mixed", HIGH, 20, 1), ("bell", LOW, 1, 11), ("bell", HIGH, 1, 10)]
    long = [("mixed", HIGH, 28, 1), ("bell", LOW, 2, 3), ("bell", HIGH, 1, 1)]
    rate_short = information_per_time(short)
    rate_long = information_per_time(long)
    assert rate_short > 0.00629 > bench_lossy
    assert rate_long > 0.00868 > bench_ideal
    print(f"Ordinary 20:1 menu (41 base time units): {rate_short:.9f}")
    print(f"Ordinary 28:2:1 menu (35 base time units): {rate_long:.9f}")
    print(f"Rate ratios to the published 95% and ideal switched schedules: "
          f"{rate_short/bench_lossy:.6f}, {rate_long/bench_ideal:.6f}")
    print(f"Minimum relative throughput for fixed-dwell certificate: {ordered_bound/bench_lossy:.7f}")
