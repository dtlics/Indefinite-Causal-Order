"""Finite Fourier-bank guarantees and converse checks; Python standard library."""

from math import asin, ceil, cos, cosh, exp, log, log1p, pi, sin, sqrt


SURVIVAL = 0.8
VISIBILITY = 0.9
GAIN = SURVIVAL * VISIBILITY
MIN_AMPLITUDE = 0.10
MAX_AMPLITUDE = 0.12
PHASES = 16
DIMENSION = 16
BINS = 32
GRID_PHASES = BINS * PHASES
OVERSAMPLED_PHASES = 125 * PHASES
MAX_GATE = 5e-6


def sinc(x):
    return sin(x) / x if x else 1.0


def bernstein_width(log_inverse_risk, sum_squared_twice, centered_bound):
    # Variance <= survival * sum(h_j^2).  The argument is twice that sum.
    offset = centered_bound * log_inverse_risk / 3
    return offset + sqrt(offset**2 + SURVIVAL * sum_squared_twice * log_inverse_risk)


def score_bounds(n, decision, finite_gate=False, bias_bound=0.0):
    a = MIN_AMPLITUDE * (sinc(pi * 39 * MAX_GATE) if finite_gate else 1.0)
    cap = MAX_AMPLITUDE
    remainder = sin(bias_bound) * cap**2 / 2 + cap**3 / 6
    dc_leak = 0
    if decision == "grid":
        best = GAIN * (a * cos(bias_bound) * cos(pi / PHASES) / 2 - remainder)
        wrong = GAIN * remainder
        spread, tests, risk = 1, GRID_PHASES, 0.025
    else:
        side = 1 / (n * sin(16 * pi / n))
        if bias_bound:
            dc_leak = 1 / (n * sin(8 * pi / n))
        nearest = (sinc(pi / 8) * cos(pi / PHASES) - side) / 2 - dc_leak**2
        best = GAIN * (a * cos(bias_bound) * nearest - remainder * (1 + dc_leak))
        spread, tests = 1 + side, OVERSAMPLED_PHASES
        if decision == "presence":
            wrong, risk = 0, 0.05
        elif decision == "location":
            far = (1 / (n * sin(pi / n)) + side) / 2 + dc_leak**2
            wrong = GAIN * (cap * far + remainder * (1 + dc_leak))
            risk = 0.025
        else:
            raise ValueError(decision)
    bound = (1 + dc_leak) * (1 + GAIN * sin(bias_bound + cap))
    available = n * (best - wrong)
    threshold = n * wrong + bernstein_width(log(tests / risk), n * spread, bound)
    miss_width = bernstein_width(log(1 / risk), n * spread, bound)
    margin = n * best - threshold - miss_width
    assert abs(margin - (available - (threshold - n * wrong) - miss_width)) < 1e-9
    return threshold, margin


def first_certified(decision, bias_bound=0.0):
    low, high = 200, 250_000
    while high - low > 1:
        mid = (high + low) // 2
        if score_bounds(mid, decision, bias_bound=bias_bound)[1] >= 0:
            high = mid
        else:
            low = mid
    assert score_bounds(high - 1, decision, bias_bound=bias_bound)[1] < 0
    assert score_bounds(high, decision, bias_bound=bias_bound)[1] >= 0
    return high


def entropy(x):
    return -x * log(x) - (1 - x) * log1p(-x)


def coherent_relative_entropy(p, squared_mean):
    small_eigenvalue = 2 * p * (1 - p) * (1 - squared_mean) / (
        1 + sqrt((1 - 2*p)**2 + 4*p*(1-p)*squared_mean)
    )
    return entropy(p) - entropy(small_eigenvalue)


def log_cos_phase_average(a):
    # A = E_phi[-log cos(a cos phi)]. Coefficients of tan(x) are positive.
    # tan'(x)=1+tan(x)^2. Omitting a positive tail gives a lower bound.
    # For orders >= 2m, E cos^(2k) <= E cos^(2m), giving the upper bound.
    coeffs = [1.0]
    moment, endpoint, phase_mean = 1.0, 0.0, 0.0
    for k in range(1, 6):
        if k > 1:
            coeffs.append(sum(coeffs[i] * coeffs[k-2-i] for i in range(k-1)) / (2*k-1))
        moment *= (2*k-1) / (2*k)
        term = coeffs[k-1] * a**(2*k) / (2*k)
        endpoint += term
        phase_mean += term * moment
    upper = phase_mean + max(0, -log(cos(a)) - endpoint) * moment
    return phase_mean, upper + 1e-15


def mixture_chi_square_upper(n):
    # Uniform line frequency and phase. The modified Bessel series has positive terms.
    a, p, m = MIN_AMPLITUDE, DIMENSION**-2, BINS
    x = n*p*a**2/2
    residual = n*p*(a**4/3 + a**6/36)
    bessel, term = 1.0, 1.0
    for k in range(1, 40):
        term *= (x/(2*k))**2
        bessel += term
    tail_ratio = (x/80)**2
    assert tail_ratio < 1
    bessel += term * tail_ratio / (1-tail_ratio)
    return (exp(residual)*bessel + (m-1)*cosh(residual)) / m - 1


def check_projection(n, frequency, trial_frequency, phase, trial_phase):
    def kernel(x):
        return sinc(pi * x) / sinc(pi * x / n)
    direct = sum(
        cos(2*pi*frequency*(j-(n-1)/2)/n + phase)
        * cos(2*pi*trial_frequency*(j-(n-1)/2)/n + trial_phase)
        for j in range(n)
    ) / n
    formula = (
        kernel(frequency - trial_frequency) * cos(phase - trial_phase)
        + kernel(frequency + trial_frequency) * cos(phase + trial_phase)
    ) / 2
    assert abs(direct - formula) < 1e-12


if __name__ == "__main__":
    for decision, expected, rounded in (
        ("grid", 17_182, 17_500),
        ("presence", 18_386, 18_500),
        ("location", 65_880, 66_000),
    ):
        assert first_certified(decision) == expected
        cutoff, margin = score_bounds(rounded, decision, finite_gate=True)
        assert margin > 0
        print(decision, "ideal-gate certificate", expected, "finite-gate N", rounded,
              "decision threshold", round(cutoff, 6), "margin", round(margin, 6))

    for frequency, trial, phase, test_phase in [
        (8.0, 39.0, 0.37, -0.9), (17.125, 17.25, pi/2, 0.2),
        (38.877, 39.0, -0.6, -0.7), (8.0, 8.0, 0.0, 0.0),
    ]:
        check_projection(1024, frequency, trial, phase, test_phase)

    for decision, expected, rounded in [
        ("grid", 26_555, 27_000), ("presence", 25_225, 25_500),
    ]:
        assert first_certified(decision, bias_bound=0.4) == expected
        cutoff, margin = score_bounds(rounded, decision, finite_gate=True, bias_bound=0.4)
        assert margin > 0
        print("uncalibrated static bias", decision, "ideal-gate certificate", expected,
              "finite-gate N", rounded, "decision threshold", round(cutoff, 6),
              "margin", round(margin, 6))

    a, d, error, p = MIN_AMPLITUDE, DIMENSION, 0.05, DIMENSION**-2
    free = ceil((d * asin(1-2*error) / a)**2)
    predetermined = ceil(2 * (d * asin(1-2*error) / a)**2)
    completed = ceil(log((1 + sqrt(1-(1-2*error)**2))/2) /
                     log1p(-(1 - cos(a)) * p / 2))
    assert (free, predetermined, completed) == (32_100, 64_199, 33_960)
    test_kl = (1-2*error) * log((1-error)/error)
    rough = ceil(2*test_kl / (-p*log(cos(a))))
    lo, hi = log_cos_phase_average(a)
    precise = ceil(test_kl / (p*hi))
    assert precise == ceil(test_kl / (p*lo)) == 271_020
    assert rough == 270_907
    assert mixture_chi_square_upper(329_540) < 4*(1-2*error)**2
    assert mixture_chi_square_upper(329_541) > 4*(1-2*error)**2
    fano_target = log(BINS) - entropy(error) - error*log(BINS-1)
    fixed_ident = ceil(fano_target / coherent_relative_entropy(p, sin(a)**2))
    stat_ident = ceil(fano_target / (p*(log(2)-entropy((1+sin(a))/2))))
    print("fixed ideal: free, predetermined, completed", free, predetermined, completed)
    print("stationary presence, elementary / phase-integrated", rough, precise)
    print("stationary presence, uniformly timed line mixture bound", 329_541)
    print("frequency identification, completed fixed / stationary Fano", fixed_ident, stat_ident)
    print("gate attenuation at band edge", 1-sinc(pi * 39 * MAX_GATE))
