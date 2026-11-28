"""Check continuum force-search channels with Python 3 and NumPy."""

from math import comb, factorial

import numpy as np


def square_endpoint(detuning, strength, sideband=1):
    offset = sideband * np.asarray(detuning)
    first = np.sqrt(strength) * np.sinc(offset) * np.exp(1j * np.pi * offset)
    ratio = 1j * np.exp(2j * np.pi * offset)
    return first * sum(ratio**j for j in range(4))


def double_square_probabilities(bins, mark, offset):
    d = mark + offset - np.arange(bins)
    x = np.pi / 4
    angle = 2 * np.pi * d
    phase = x * np.sinc(d)**2 * (6 * np.cos(angle) - 2 * np.cos(3 * angle))
    kernel = np.exp(1j * (phase[:, None] - phase[None, :]))
    for sideband in (1, -1):
        endpoint = square_endpoint(d, x, sideband)
        energy = abs(endpoint)**2
        overlap = np.exp(
            endpoint[:, None] * endpoint.conj()[None, :] - (energy[:, None] + energy[None, :]) / 2
        )
        kernel *= overlap
    np.testing.assert_allclose(kernel.diagonal(), 1, atol=1e-13)
    density = np.ones((bins, bins), dtype=complex) / bins
    steps = int(np.pi / (4 * np.arcsin(1 / np.sqrt(bins))))
    for _ in range(steps):
        density *= kernel
        density = (
            density - 2 * density.mean(axis=0, keepdims=True)
            - 2 * density.mean(axis=1, keepdims=True) + 4 * density.mean()
        )
    np.testing.assert_allclose(np.trace(density), 1, atol=5e-12)
    return density.diagonal().real


def pulse_weights(p, winding=1):
    scale = np.sqrt(float(comb(2 * p - 2, p - 1)))
    coefficients = np.array([(-1)**m * comb(p - 1, m) / scale for m in range(p)])
    np.testing.assert_allclose(coefficients @ coefficients, 1, atol=2e-14)
    square = (1j * winding)**np.arange(4)
    return np.outer(coefficients, square).ravel()


def physical_block(detuning, weights):
    """Integrate each rectangle exactly and multiply displacements in time order."""
    angle = 2 * np.pi * detuning
    integrated = np.sinc(detuning) * np.exp(1j * angle / 2)
    if abs(angle) < 1e-3:
        self_phase = angle / 6 - angle**3 / 120
    else:
        self_phase = (angle - np.sin(angle)) / angle**2
    displacement = 0j
    phase = 0.
    for index, weight in enumerate(weights):
        step = weight * integrated * np.exp(1j * angle * index)
        phase += abs(weight)**2 * self_phase + (step * displacement.conjugate()).imag
        displacement += step
    return displacement, phase


def paired_polynomial(detuning, weights):
    frequencies, lower = np.tril_indices(len(weights), k=-1)
    coefficients = (weights[frequencies] * weights[lower].conj()).imag
    arguments = 2 * np.pi * (frequencies - lower) * detuning
    return 2 * np.sinc(detuning)**2 * np.dot(coefficients, np.cos(arguments))


def interpolation_weights(p):
    return np.array([
        (-1)**(scale - 1) * 2 * factorial(p)**2
        / (factorial(p - scale) * factorial(p + scale))
        for scale in range(1, p + 1)
    ])


def shaped_phase(p, detuning):
    weights = pulse_weights(p)
    coefficients = interpolation_weights(p)
    return (np.pi / 4) * sum(
        weight * paired_polynomial(scale * detuning, weights)
        for scale, weight in enumerate(coefficients, start=1)
    )


def check_shaping():
    for p in (1, 2, 3, 4, 6):
        weights = pulse_weights(p)
        node = np.arange(1, p + 1, dtype=float)
        coefficients = interpolation_weights(p)
        np.testing.assert_allclose(coefficients.sum(), 1, atol=2e-14)
        assert abs(coefficients).max() <= 2
        for power in range(1, p):
            # Rescale the moment to avoid ill-conditioned high powers.
            np.testing.assert_allclose(coefficients @ (node / p)**(2 * power), 0, atol=2e-14)
        for d in (0, .005, -1.06, 2.024, -.28):
            endpoint, plus = physical_block(d, weights)
            _, minus = physical_block(-d, weights)
            predicted_end = (
                square_endpoint(d, 1) * (1 - np.exp(8j * np.pi * d))**(p - 1)
                / np.sqrt(float(comb(2 * p - 2, p - 1)))
            )
            np.testing.assert_allclose(endpoint, predicted_end, atol=1e-12)
            predicted = paired_polynomial(d, weights)
            np.testing.assert_allclose(plus + minus, predicted, atol=3e-12)
            np.testing.assert_allclose(paired_polynomial(d, pulse_weights(p, -1)), -predicted, atol=2e-12)
            np.testing.assert_allclose(paired_polynomial(-d, weights), predicted, atol=2e-12)
        np.testing.assert_allclose(shaped_phase(p, 0), np.pi, atol=3e-12)
    reference = [.004387210963, -.000075014898, .000002566923, -.000000133993]
    for p, expected in enumerate(reference, start=1):
        np.testing.assert_allclose(shaped_phase(p, .005) - np.pi, expected, atol=2e-12)


def check_scan():
    offsets = np.linspace(0, 1, 1001)
    neighbors = np.sinc(offsets)**2 + np.sinc(1 - offsets)**2
    np.testing.assert_allclose(neighbors.min(), 8 / np.pi**2, atol=1e-12)
    bound = (1 - np.exp(-np.pi)) * 8 / np.pi**2
    centers = np.arange(-1, 65)
    for position in np.linspace(-.5, 63.5, 511):
        weights = np.sinc(position - centers)**2
        bracket = (centers == np.floor(position)) | (centers == np.ceil(position))
        accepted = -np.expm1(-np.pi * weights.sum()) * weights[bracket].sum() / weights.sum()
        assert accepted >= bound - 1e-12
    print(f"Uniform native-scan lower success bound {bound:.9f}")


if __name__ == "__main__":
    check_shaping()
    check_scan()
    for offset, expected in ((0, .996585681), (.010, .958286840), (.020, .850676931), (.030, .705567783)):
        scores = [double_square_probabilities(64, mark, offset)[mark] for mark in range(64)]
        np.testing.assert_allclose(min(scores), expected, rtol=0, atol=1e-9)
        print(f"Offset {offset:.3f} bins: lowest six-step success {min(scores):.9f}")
