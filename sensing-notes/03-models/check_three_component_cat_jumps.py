"""Finite-energy cat-qutrit loss, Fourier receiver and calibrated benchmark."""

from cmath import exp as cexp
from itertools import product
from math import cos, erfc, exp, pi, sqrt


def residue_weights(mean):
    return [
        (1 + 2 * exp(-1.5 * mean) * cos(sqrt(3) * mean / 2 - 2 * pi * r / 3)) / 3
        for r in range(3)
    ]


def number_weights(mean, cutoff=160):
    weights = [exp(-mean)]
    for n in range(1, cutoff + 1):
        weights.append(weights[-1] * mean / n)
    return weights


def verify_loss_amplitudes(mean, loss):
    """Direct binomial loss of each input Fock component, through 105."""
    from math import comb

    transmission = 1 - loss / mean
    input_fock = number_weights(mean)
    output_fock = number_weights(mean - loss)
    lost_fock = number_weights(loss)
    before = residue_weights(mean)
    after = residue_weights(mean - loss)
    for r in range(3):
        assert abs(sum(input_fock[r::3]) - before[r]) < 2e-14
        assert abs(sum(output_fock[r::3]) - after[r]) < 2e-14
        for n in range(r, 105, 3):
            for lost in range(n + 1):
                k = n - lost
                transmitted = comb(n, lost) * transmission**k * (1 - transmission)**lost
                measured = sqrt(input_fock[n] * transmitted / before[r])
                slot = sqrt(lost_fock[lost] * after[k % 3] / before[r])
                predicted = slot * sqrt(output_fock[k] / after[k % 3])
                assert abs(measured - predicted) < 4e-14


def slot_amplitudes(mean, loss):
    before, after, counts = map(residue_weights, (mean, mean - loss, loss))
    # Keep the residue in its own bath register. Counts in a residue have
    # proportional Kraus operators, and their conditional bath vector is fixed.
    amps = [
        [sqrt(counts[j] * after[(r - j) % 3] / before[r]) for j in range(3)]
        for r in range(3)
    ]
    for row in amps:
        assert abs(sum(v * v for v in row) - 1) < 8e-15
    delta = sqrt(max(sum((v - sqrt(p)) ** 2 for v, p in zip(row, counts)) for row in amps))
    return amps, delta


def route_law(amps, sign):
    omega = cexp(2j * pi / 3)
    probabilities = [0.0] * 3
    for losses in product(range(3), repeat=3):
        for initial in range(3):
            branches = []
            for first in range(3):
                residue = initial
                amplitude = 1
                for relative_position in range(3):
                    lost = losses[(first + relative_position) % 3]
                    amplitude *= amps[residue][lost]
                    residue = (residue - lost) % 3
                    amplitude *= omega ** (sign * residue)
                branches.append(amplitude)
            for m in range(3):
                fourier = sum(v * omega ** (-m * k) for k, v in enumerate(branches))
                probabilities[m] += abs(fourier) ** 2 / 27
    assert abs(sum(probabilities) - 1) < 1e-13
    return probabilities


def compare(mean, loss=0.2):
    verify_loss_amplitudes(mean, loss)
    amps, delta = slot_amplitudes(mean, loss)
    pos, neg = (route_law(amps, sign) for sign in (1, -1))
    assert max(abs(pos[r] - neg[-r % 3]) for r in range(3)) < 2e-14
    distance = sum(abs(a - b) for a, b in zip(pos, neg)) / 2
    ideal_law = residue_weights(3 * loss)
    ideal_distance = abs(ideal_law[1] - ideal_law[2])
    ideal_success = (1 + ideal_distance) / 2
    upper = (1 + 0.788718 * ideal_distance) / 2 + 3 * delta
    actual_success = (1 + distance) / 2
    noisy_floor = (1 + 0.81 * ideal_distance) / 2 - 3 * delta
    assert abs(ideal_success - actual_success) <= 3 * delta + 1e-14
    assert ideal_success - 3 * delta > upper
    if mean >= 6:
        assert noisy_floor > upper
    # Equal-variance phase-quadrature homodyne, one unmasked bare pulse.
    ordinary_error = erfc(sqrt(3 * (mean - loss) / 2)) / 2
    print(f"mu={mean:2}  slot norm={delta:.10g}  ideal-route floor={ideal_success-3*delta:.9f}"
          f"  exact route={actual_success:.9f}  ordered ceiling={upper:.9f}"
          f"  lossy-route floor={noisy_floor:.9f}  bare homodyne error={ordinary_error:.5g}")


if __name__ == "__main__":
    for mean_photons in (4, 6, 8, 12):
        compare(mean_photons)
