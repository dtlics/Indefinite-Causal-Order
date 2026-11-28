"""Verify the physical edge-jump and random-Weyl descriptions using the standard library."""

from fractions import Fraction
from itertools import product
from math import cos, exp, factorial, pi, sin, sqrt


OMEGA = complex(-0.5, sqrt(3) / 2)
ORDERS = ((0, 1, 2), (1, 2, 0), (2, 0, 1))
ORDINARY_UPPER = 0.788718  # From the separate three-slot tester certificate.


def residues(forward, backward):
    activity = forward + backward
    phase = sqrt(3) * (forward - backward) / 2
    return [(1 + 2 * exp(-1.5 * activity) * cos(phase - 2 * pi * n / 3)) / 3
            for n in range(3)]


def contrast(p, a):
    return a * (p[1] - p[2]) * (3 * p[0] - 1 + a)


def weyl_moment(p, a):
    weights = {}
    for m, n in product(range(3), repeat=2):
        weights[m, n] = (p[n] - (a if n == 0 else 0)) / 3
        if (m, n) == (1, 0):
            weights[m, n] += a
    assert min(weights.values()) >= -1e-14
    return 3 * sum(weight_u ** 2 * weight_v * (0, 1, -1)[(m*n2 - n*m2) % 3]
                   for (m, n), weight_u in weights.items()
                   for (m2, n2), weight_v in weights.items())


def physical_records(forward, backward):
    """A Kraus matrix is stored as (output row, amplitude) for each input column."""
    a = exp(-forward - backward)
    records = [tuple((j, sqrt(a) * OMEGA**j) for j in range(3))]
    for n, probability in enumerate(residues(forward, backward)):
        jump_weight = probability - (a if n == 0 else 0)
        assert jump_weight > -1e-14
        for start in range(3):
            end = (start + n) % 3
            amplitude = sqrt(max(0, jump_weight)) * OMEGA**end
            records.append(tuple((end, amplitude if j == start else 0) for j in range(3)))
    return records


def fourier_probabilities(forward, backward):
    """Trace the three separate edge environments only after summing the routes."""
    records = physical_records(forward, backward)
    result = [0.0] * 3
    for three_records in product(records, repeat=3):
        for initial in range(3):  # Maximally mixed target, in the native frame.
            output = []
            for order in ORDERS:
                state, amplitude = initial, 1
                for cell in order:
                    state, local = three_records[cell][state]
                    amplitude *= local
                output.append((state, amplitude))
            for trit in range(3):
                amplitudes = [0j] * 3
                for route, (state, amplitude) in enumerate(output):
                    amplitudes[state] += OMEGA**((-trit * route) % 3) * amplitude
                result[trit] += sum(abs(z)**2 for z in amplitudes) / 27
    assert abs(sum(result) - 1) < 2e-13
    return result


def tilted_contrast(forward, backward, overlap):
    scale = exp(-3 * (1 - overlap) * (forward + backward))
    a = exp(-overlap * (forward + backward))
    return scale * contrast(residues(overlap * forward, overlap * backward), a)


def direct_timing_contrast(lam, overlap):
    """Independently weight each single-cell fixed-count edge instrument by overlap**count."""
    no_jump = exp(-lam)
    columns = [[0.0] * 3 for _ in range(3)]
    for count in range(1, 40):
        weight = no_jump * lam**count / factorial(count) * overlap**count
        for j in range(3):
            columns[(j + count) % 3][j] += weight
    mass = no_jump + sum(row[0] for row in columns)
    p = [(columns[n][0] + (no_jump if n == 0 else 0)) / mass for n in range(3)]
    return mass**3 * weyl_moment(p, no_jump / mass)


def heterogeneous_example():
    # Each ring bond has its own reverse rate. Adding the same forward excess
    # on all bonds makes the uniform distribution stationary. Dwell equals one.
    backward = (0.02, 0.09, 0.23)
    forward = tuple(0.14 + rate for rate in backward)
    exits = [forward[j] + backward[(j - 1) % 3] for j in range(3)]
    rate = max(exits)
    kernel = [[float(i == j) for j in range(3)] for i in range(3)]
    for j in range(3):
        kernel[j][j] -= exits[j] / rate
        kernel[(j + 1) % 3][j] += forward[j] / rate
        kernel[(j - 1) % 3][j] += backward[(j - 1) % 3] / rate
    p = [0.0] * 3
    for start in range(3):
        state = [float(i == start) for i in range(3)]
        for n in range(40):
            weight = exp(-rate) * rate**n / factorial(n)
            for offset in range(3):
                p[offset] += weight * state[(start + offset) % 3] / 3
            state = [sum(entry * prob for entry, prob in zip(row, state)) for row in kernel]
    a = sum(exp(-(exits[i] + exits[(i + 1) % 3]) / 2) for i in range(3)) / 3
    assert abs(sum(p) - 1) < 1e-14
    assert abs(contrast(p, a) - weyl_moment(p, a)) < 1e-14
    return contrast(p, a)


def certified_benchmark():
    # All interval calculations below are rational and the Poisson tail is bounded.
    lam = Fraction(1, 5)
    terms = [lam**n / factorial(n) for n in range(31)]
    partial = sum(terms)
    tail = terms[-1] * lam / 31 / (1 - lam / 32)
    a_lo, a_hi = 1 / (partial + tail), 1 / partial
    p_lo = [sum(terms[n::3]) * a_lo for n in range(3)]
    p_hi = [(sum(terms[n::3]) + tail) * a_hi for n in range(3)]
    j_lo = a_lo * (p_lo[1] - p_hi[2]) * (3*p_lo[0] - 1 + a_lo)
    j_hi = a_hi * (p_hi[1] - p_lo[2]) * (3*p_hi[0] - 1 + a_hi)
    assert p_lo[1] > p_hi[2] and 3*p_lo[0] - 1 + a_lo > 0
    assert Fraction(27497967, 10**8) < j_lo <= j_hi < Fraction(27497969, 10**8)
    assert Fraction(81, 100) * j_lo > Fraction(788718, 10**6) * j_hi


def main():
    certified_benchmark()
    for forward, backward in ((0, 0), (0.2, 0), (0.3, 0), (0.2, 0.07), (0.11, 0.11)):
        p = residues(forward, backward)
        a = exp(-forward - backward)
        j = contrast(p, a)
        assert abs(weyl_moment(p, a) - j) < 1e-13
        trits = fourier_probabilities(forward, backward)
        reversed_trits = fourier_probabilities(backward, forward)
        # Fourier sign is fixed by OMEGA and the three stated visit orders.
        assert abs((trits[1] - trits[2]) - j) < 2e-13
        assert max(abs(trits[n] - reversed_trits[-n % 3]) for n in range(3)) < 2e-13
        print(f"mean counts {forward:.2f}/{backward:.2f}, trits {trits}, J={j:.9f}")

    lam = 0.2
    ideal = tilted_contrast(lam, 0, 1)
    for overlap in (0, 0.4, 0.75, 0.96, 0.97, 1):
        actual = tilted_contrast(lam, 0, overlap)
        assert abs(actual - direct_timing_contrast(lam, overlap)) < 1e-13
        print(f"event overlap {overlap:.2f}, noisy success {(1 + .81*actual)/2:.9f}")
    for factor, lower, upper in ((1, .75242, .75244), (.81, .96766, .96768)):
        assert factor * tilted_contrast(lam, 0, lower) < ORDINARY_UPPER * ideal
        assert factor * tilted_contrast(lam, 0, upper) > ORDINARY_UPPER * ideal
    print(f"cyclic {(1+ideal)/2:.9f}, two routes {(1+sqrt(3)*ideal/2)/2:.9f}, "
          f"ordinary <= {(1+ORDINARY_UPPER*ideal)/2:.9f}")
    print(f"unequal bonds with private cyclic relabeling, J={heterogeneous_example():.9f}")


if __name__ == "__main__":
    main()
