"""Reproduce quantum-force-source.md using Python 3 and NumPy."""

from itertools import product
from math import factorial

import numpy as np


LABELS = np.array(list(product((1, -1), repeat=2)))
ODD_BELL = np.array([0, 1, 1, 0]) / np.sqrt(2)
X_ON_B = np.eye(4)[[1, 0, 3, 2]]


def displacement(z, dimension):
    annihilation = np.diag(np.sqrt(np.arange(1, dimension)), 1)
    generator = z * annihilation.T - z.conjugate() * annihilation
    ei, vectors = np.linalg.eigh(-1j * generator)
    return (vectors * np.exp(1j * ei)) @ vectors.conj().T


def partial_transpose_b(state):
    return state.reshape(2, 2, 2, 2).transpose(0, 3, 2, 1).reshape(4, 4)


def meter_state(operations, number_weights):
    """Trace the oscillator for a spin superposition with uniform amplitude 1/2."""
    amplitudes = np.array(operations) * np.sqrt(number_weights)[None, None, :]
    amplitudes = amplitudes.reshape(4, -1)
    return amplitudes @ amplitudes.conj().T / 4


def check_meters(a, b, occupation):
    dimension = 44
    thermal_ratio = occupation / (1 + occupation)
    weights = (1 - thermal_ratio) * thermal_ratio ** np.arange(dimension)
    assert 1 - weights.sum() < 1e-12
    first = {s: displacement(s * a, dimension) for s in (1, -1)}
    last = {t: displacement(1j * t * b, dimension) for t in (1, -1)}
    forward = np.array([last[t] @ first[s] for s, t in LABELS])
    reverse = np.array([first[s] @ last[t] for s, t in LABELS])
    for operations in (forward, reverse):
        state = meter_state(operations, weights)
        assert np.linalg.eigvalsh(partial_transpose_b(state)).min() > -1e-11

    area = a * b
    ordered_difference = (forward - np.exp(2j * area) * reverse) / 2
    heralded = meter_state(ordered_difference, weights)
    success = np.trace(heralded).real
    visibility = np.exp(-2 * (2 * occupation + 1) * (a*a + b*b))
    fidelity = (ODD_BELL @ heralded @ ODD_BELL).real / success
    minimum_pt = np.linalg.eigvalsh(partial_transpose_b(heralded)).min() / success
    np.testing.assert_allclose(success, np.sin(2 * area)**2 / 2, atol=2e-10)
    np.testing.assert_allclose(fidelity, (1 + visibility) / 2, atol=2e-10)
    np.testing.assert_allclose(minimum_pt, -visibility / 2, atol=2e-10)

    if np.isclose(area, np.pi / 4):
        ordered_sum = (forward + np.exp(2j * area) * reverse) / 2
        even_state = meter_state(ordered_sum, weights)
        for dephasing in (0.0, 0.5, 0.915, 0.92, 1.0):
            correct = (1 + dephasing) / 2
            output = correct * (heralded + X_ON_B @ even_state @ X_ON_B)
            output += (1 - correct) * (even_state + X_ON_B @ heralded @ X_ON_B)
            max_eigenvalue = (1 + visibility) * (1 + dephasing) / 4
            np.testing.assert_allclose(np.linalg.eigvalsh(output)[-1], max_eigenvalue)
            assert (np.linalg.eigvalsh(partial_transpose_b(output))[0] < -1e-10) == (
                max_eigenvalue > 0.5 + 1e-10
            )

        half = {s: displacement(s * a / 2, dimension) for s in (1, -1)}
        echo = [half[-s] @ last[t] @ half[s] for s, t in LABELS]
        phase_state = np.exp(1j * area * LABELS.prod(axis=1)) / 2
        echo_state = meter_state(echo, weights)
        echo_fidelity = np.vdot(phase_state, echo_state @ phase_state).real
        np.testing.assert_allclose(echo_fidelity,
                                   (1 + np.exp(-2 * (2*occupation + 1) * b*b)) / 2)

        if occupation == 0 and np.isclose(a, b):
            even_probability = 0.0
            for n in range(13):
                spin = forward[:, n, 0] / 2
                probability = np.vdot(spin, spin).real
                mean = a*a + b*b
                np.testing.assert_allclose(probability, np.exp(-mean)*mean**n/factorial(n))
                normalized_spin = spin / np.sqrt(probability)
                concurrence = 2 * abs(np.linalg.det(normalized_spin.reshape(2, 2)))
                np.testing.assert_allclose(concurrence, int(n % 2 == 0), atol=1e-9)
                if n % 2 == 0:
                    even_probability += probability
            np.testing.assert_allclose(even_probability, (1 + np.exp(-np.pi))/2, atol=1e-8)
            print(f"Number-resolved ordinary Bell herald {even_probability:.8f}; "
                  f"three-contact Bell fidelity {echo_fidelity:.8f}")
    print(f"a={a:.4f}, b={b:.4f}, N={occupation}, "
          f"herald={success:.8f}, Bell fidelity={fidelity:.8f}")


def check_recoil_gate():
    dimension = 26
    alpha_1, alpha_2 = 0.35 + 0.1j, -0.23j
    phi = np.imag(-alpha_2 * alpha_1.conjugate())
    zero = np.zeros((dimension, dimension))

    def recoil(alpha):
        kick = displacement(alpha, dimension)
        return np.block([[zero, kick.conj().T], [kick, zero]])

    forward = recoil(alpha_2) @ recoil(alpha_1)
    reverse = recoil(alpha_1) @ recoil(alpha_2)
    spin_x = np.kron([[0, 1], [1, 0]], np.eye(dimension))
    reverse_from_forward = np.exp(-2j*phi) * spin_x @ forward @ spin_x
    low_energy = np.r_[0:5, dimension:dimension+5]
    np.testing.assert_allclose(reverse[:, low_energy], reverse_from_forward[:, low_energy],
                               atol=1e-12)

    angles = 2*np.pi*np.arange(512)/512
    for number in (0, 0.1, 1, 2.7):
        area = 0.35
        ordinary = np.exp(-(2*number+1)*area*(1-np.cos(angles)) + 1j*area*np.sin(angles))
        switched = np.exp(-4*(2*number+1)*area*(1-np.cos(angles)) + 2j*area*np.sin(angles))
        np.testing.assert_allclose(switched, ordinary**2 * abs(ordinary)**2)
        coeff = np.fft.fft(switched).real
        np.testing.assert_allclose(coeff[1]/coeff[-1], (4*number+3)/(4*number+1))
        coeff = np.fft.fft(ordinary).real
        np.testing.assert_allclose(number*coeff[1], (number+1)*coeff[-1], atol=1e-12)


def check_energy_exchange():
    def jaynes_cummings(area, phase, k):
        c, s = np.cos(area*np.sqrt(k)), np.sin(area*np.sqrt(k))
        upper = -1j*np.exp(-1j*phase)*s
        lower = -1j*np.exp(1j*phase)*s
        return np.stack((c, upper, lower, c), axis=-1).reshape(-1, 2, 2)

    k = np.arange(1, 200)
    rng = np.random.default_rng(5228)
    for a, b, phase in rng.uniform(-2, 2, size=(50, 3)):
        first = jaynes_cummings(a, 0, k)
        second = jaynes_cummings(b, phase, k)
        dark = (second @ first - first @ second) / 2
        chronological = abs(second[:, 0, 1] * first[:, 1, 0])**2
        for initial in (0, 1):
            np.testing.assert_allclose(np.sum(abs(dark[:, :, initial])**2, axis=1),
                                       np.sin(phase)**2 * chronological, atol=1e-14)

    q = 0.5
    flip = np.sin(np.pi*np.sqrt(k)/2)**2
    excited = (1 - q) * q**(k-1)
    single = excited @ flip
    double = excited @ flip**2
    np.testing.assert_allclose([q*single, single, q*double, double],
                               [0.351263806115, 0.702527612230, 0.308815248369, 0.617630496739])
    print(f"Thermal exchange, one pulse {q*single:.8f}/{single:.8f}; "
          f"two pulses {q*double:.8f}/{double:.8f}")


if __name__ == "__main__":
    check_meters(0.5, 0.5, 0)
    check_meters(0.25, 0.45, 0.35)
    check_meters(np.sqrt(np.pi/4), np.sqrt(np.pi/4), 0)
    check_recoil_gate()
    check_energy_exchange()
    print("Oscillator trace, partial transpose, fixed-order controls and thermometry checks passed.")
