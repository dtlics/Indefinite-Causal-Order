"""Verify coherent polynomial filtration using Python's standard library."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def flat_coefficients(order, design_visibility):
    """Return coefficients of the odd polynomial normalized by its absolute sum."""
    raw = {
        2 * i + 1: Fraction((-1) ** i * comb(order - 1, i), 2 * i + 1)
        * design_visibility ** (2 * (order - 1 - i))
        for i in range(order)
    }
    scale = sum(abs(value) for value in raw.values())
    return {degree: value / scale for degree, value in raw.items()}


def taylor_coefficient(coefficients, visibility, order):
    return sum(
        value * comb(degree, order) * visibility ** (degree - order)
        for degree, value in coefficients.items()
        if degree >= order
    )


def moments(coefficients, slots, visibility):
    mean = taylor_coefficient(coefficients, visibility, 0)
    variance = sum(
        taylor_coefficient(coefficients, visibility, order) ** 2
        * (1 - visibility**2) ** order / comb(slots, order)
        for order in range(1, max(coefficients) + 1)
    )
    unconditional_coherence = sum(
        abs(value) * visibility ** (2 * degree)
        for degree, value in coefficients.items()
    )
    return mean, variance, unconditional_coherence


def amplitude_given_count(coefficients, slots, negatives):
    """Compute the signed subset products directly at a fixed number of flips."""
    amplitude = 0
    for degree, value in coefficients.items():
        signed_count = sum(
            (-1) ** selected * comb(negatives, selected)
            * comb(slots - negatives, degree - selected)
            for selected in range(max(0, degree - slots + negatives),
                                  min(negatives, degree) + 1)
        )
        amplitude += value * Fraction(signed_count, comb(slots, degree))
    return amplitude


def check_exact_moments():
    design = Fraction(3, 4)
    for order in range(1, 5):
        coefficients = flat_coefficients(order, design)
        assert sum(map(abs, coefficients.values())) == 1
        for derivative in range(1, order):
            assert taylor_coefficient(coefficients, design, derivative) == 0
        for slots in [2 * order - 1, 2 * order + 4]:
            for visibility in [design, Fraction(1, 4), -design]:
                flip = (1 - visibility) / 2
                direct_mean = direct_second = 0
                for negatives in range(slots + 1):
                    weight = (comb(slots, negatives) * flip**negatives
                              * (1 - flip) ** (slots - negatives))
                    amplitude = amplitude_given_count(coefficients, slots, negatives)
                    direct_mean += weight * amplitude
                    direct_second += weight * amplitude**2
                mean, variance, unconditional = moments(coefficients, slots, visibility)
                assert direct_mean == mean
                assert direct_second == mean**2 + variance
                assert mean**2 <= unconditional <= 1 - variance


def check_complex_phases():
    """Explicit selector contractions for two addresses with complex unit phases."""
    slots = 4
    visibility = Fraction(3, 5)
    coefficients = flat_coefficients(2, visibility)
    mean, variance, unconditional = map(float, moments(coefficients, slots, visibility))
    rails = []
    for degree, coefficient in coefficients.items():
        for subset in combinations(range(slots), degree):
            rails.append((subset, float(coefficient / comb(slots, degree))))
    # Either unit phase has real part 3/5. This distribution differs from bit flips.
    histories = list(product([complex(.6, .8), complex(.6, -.8)], repeat=slots))
    signals = [[prod(history[i] for i in subset) for subset, _ in rails]
               for history in histories]
    amplitudes = [sum(value * entry for (_, value), entry in zip(rails, row))
                  for row in signals]
    scale = len(histories)
    bright_diagonal = sum(abs(a)**2 for a in amplitudes) / scale
    bright_cross = total_cross = 0j
    for left, a in zip(signals, amplitudes):
        for right, b in zip(signals, amplitudes):
            # The second address is marked, accounting for the minus sign.
            bright_cross -= a * b.conjugate() / scale**2
            total_cross -= sum(
                abs(weight) * x * y.conjugate()
                for (_, weight), x, y in zip(rails, left, right)
            ) / scale**2
    assert abs(bright_diagonal - (mean**2 + variance)) < 1e-12
    assert abs(bright_cross + mean**2) < 1e-12
    assert abs(total_cross + unconditional) < 1e-12
    assert abs((total_cross - bright_cross) + unconditional - mean**2) < 1e-12


def robust_cubic_bound(design, tolerance, slots, sectors):
    lower, upper = design - tolerance, design + tolerance
    scale = 1 + 3 * design**2
    coefficients = flat_coefficients(2, design)
    mean_min = min(taylor_coefficient(coefficients, x, 0) for x in (lower, upper))
    max_square_offset = max(design**2 - lower**2, upper**2 - design**2)
    variance_max = (
        9 * max_square_offset**2 * (1 - lower**2) / slots
        + 9 * upper**2 * (1 - lower**2)**2 / comb(slots, 2)
        + (1 - lower**2)**3 / comb(slots, 3)
    ) / scale**2
    success_min = mean_min**2
    distance_max = (1 - Fraction(1, sectors)) * variance_max / (success_min + variance_max)
    nominal_mean = taylor_coefficient(coefficients, design, 0)
    nominal_reference_distance = (nominal_mean - mean_min) / (2 * mean_min) + variance_max / success_min
    return success_min, distance_max, nominal_reference_distance


def print_operating_points():
    sectors = 65
    design = Fraction(19, 20)**4
    for order, slots in [(1, 50), (2, 12), (2, 50)]:
        coefficients = flat_coefficients(order, design)
        mean, variance, _ = moments(coefficients, slots, design)
        success = mean**2 + variance
        error = (1 - Fraction(1, sectors)) * variance / success
        active = sum(degree * abs(weight) for degree, weight in coefficients.items())
        print(f"degree {2 * order - 1}, K={slots:2d}: success={float(success):.9f}, "
              f"half-diamond={float(error):.9f}, active={float(active):.6f}, "
              f"captures per accepted re-preparation={float(4 * slots / success):.3f}")
    tolerance = Fraction(1, 50)
    success_min, error_max, nominal_error = robust_cubic_bound(design, tolerance, 50, sectors)
    coefficients = flat_coefficients(2, design)
    nominal_mean, nominal_variance, _ = moments(coefficients, 50, design)
    for i in range(201):
        actual = design + tolerance * Fraction(i - 100, 100)
        mean, variance, _ = moments(coefficients, 50, actual)
        success = mean**2 + variance
        assert success >= success_min
        assert (1 - Fraction(1, sectors)) * variance / success <= error_max
        min_mean = min(mean, nominal_mean)
        distortion = abs(mean - nominal_mean) / (2 * min_mean)
        assert distortion + max(variance, nominal_variance) / min_mean**2 <= nominal_error
    print(f"cubic K=50, calibration +/-0.02: success >= {float(success_min):.9f}, "
          f"matched half-diamond <= {float(error_max):.9f}, "
          f"nominal reference conditional distance <= {float(nominal_error):.9f}")


if __name__ == "__main__":
    check_exact_moments()
    check_complex_phases()
    print_operating_points()
    print("PASS: signed histories, complex phases, full instrument and calibration bounds")
