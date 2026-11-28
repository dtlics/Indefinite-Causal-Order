"""Check net Poisson translations, the conditional graph bound and the finite test."""

from itertools import product
from math import asin, e, exp, isclose, sqrt


def apply_random_flip(law, derivative, mask, p, dp):
    new_law, new_derivative = [], []
    for index, value in enumerate(law):
        other = index ^ mask
        new_law.append((1 - p) * value + p * law[other])
        new_derivative.append(
            (1 - p) * derivative[index] + p * derivative[other]
            + dp * (law[other] - value)
        )
    return new_law, new_derivative


def endpoint_law(k, beta, gamma, kappa, dwell):
    q = (1 - beta) / 2
    law = [q**j.bit_count() * (1 - q)**(k - j.bit_count()) for j in range(1 << k)]
    derivative = [0.0] * len(law)
    u = exp(-2 * kappa * dwell)
    v = exp(-2 * gamma * dwell / k)
    for j in range(k):
        law, derivative = apply_random_flip(law, derivative, 1 << j, (1-v)/2, dwell*v/k)
        edge = (1 << j) ^ (1 << ((j + 1) % k))
        law, derivative = apply_random_flip(law, derivative, edge, (1-u)/2, 0)
    return law, derivative


def verify_fourier(law, k, b, u):
    for mask in range(1 << k):
        boundary = sum(
            ((mask >> j) ^ (mask >> ((j + 1) % k))) & 1 for j in range(k)
        )
        expected = b**mask.bit_count() * u**boundary
        coefficient = sum(
            (-1)**((index & mask).bit_count()) * p for index, p in enumerate(law)
        )
        assert isclose(coefficient, expected, abs_tol=2e-12)


def graph_information_rate(k, b, u, dwell):
    average = 0.0
    for cut in product([0, 1], repeat=k):
        cut_positions = [i for i, flag in enumerate(cut) if flag]
        lengths = [
            ((end - start) % k) or k for start, end in
            zip(cut_positions, cut_positions[1:] + cut_positions[:1])
        ] or [k]
        assert sum(lengths) == k
        weight = u**sum(cut) * (1-u)**(k-sum(cut))
        rate = sum((m/k)**2 * b**(2*m) / (1-b**(2*m)) for m in lengths)
        average += weight * 4 * dwell * rate
    return average


def check_small_rings():
    total = 0
    for k, gamma, kappa, dwell in product(
        range(3, 9), (0.02, 1.0), (0.07, 3.0), (0.06, 0.79, 2.5)
    ):
        beta = 0.5
        law, derivative = endpoint_law(k, beta, gamma, kappa, dwell)
        u, b = exp(-2*kappa*dwell), beta*exp(-2*gamma*dwell/k)
        verify_fourier(law, k, b, u)
        full = sum(d*d / p for d, p in zip(derivative, law)) / dwell
        observed_sum = [k - 2*j.bit_count() for j in range(1 << k)]
        mean = sum(value*p for value, p in zip(observed_sum, law))
        variance = sum((value - mean)**2*p for value, p in zip(observed_sum, law))
        denominator = 1-b*b*u**4 + 2*b*b*(u*u-u**4)
        assert isclose(k*denominator, variance, abs_tol=2e-11)
        lower = 4*dwell*b*b*u**4/(k*denominator)
        flagged = graph_information_rate(k, b, u, dwell)
        a, c = ordinary_constants(k, kappa)
        assert lower <= full + 2e-12
        assert full <= flagged + 2e-12
        assert flagged <= a + c/gamma + 2e-12
        total += 1
    return total


def ordinary_constants(k, kappa):
    # beta = 1/2 throughout this checker
    return 2/(3*e*k*kappa), 1/(e*(4**k-1))


def minimum_time(k, kappa, alternative, success, leak):
    a, c = ordinary_constants(k, kappa)
    length_bound = alternative*sqrt((1-leak)*a) + 2*sqrt(alternative*((1-leak)*c+leak))
    return (2*asin(2*success-1)/length_bound)**2


if __name__ == "__main__":
    cases = check_small_rings()
    p0, p1 = (0.8*(1-0.9*exp(-2*rate*0.54))/2 for rate in (0, 1))
    null, power = (1-p0)**5, 1-(1-p1)**5
    times = [minimum_time(16, 1, 1, 0.8, leak) for leak in (0, 0.05, 0.10)]
    assert min(null, power) > 0.80 and times[0] / 2.7 > 40
    assert times[1] > 5.1361 and times[2] > 2.9453
    print(f"Checked {cases} rings against all Walsh coefficients and both rate bounds.")
    print(f"Five switch attempts, total 2.7/Gamma: null {null:.9f}, power {power:.9f}")
    print("Ordinary time lower bounds, in 1/Gamma, at leak 0%, 5%, 10%:",
          ", ".join(f"{time:.8f}" for time in times))
