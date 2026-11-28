"""Verify the complex orientation-channel reduction and two-pair Fisher information.

Run with Python 3 and NumPy. The convention is D_rho(|0><1|)=rho |0><1|.
"""

from math import acos, pi, sqrt

import numpy as np


def close(actual, predicted, tolerance=2e-11):
    np.testing.assert_allclose(actual, predicted, rtol=0, atol=tolerance)


def random_unitary(rng, dimension):
    entries = rng.normal(size=(dimension, dimension)) + 1j * rng.normal(size=(dimension, dimension))
    return np.linalg.qr(entries)[0]


def block_diagonal(first, second):
    zero = np.zeros_like(first)
    return np.block([[first, zero], [zero, second]])


def choi(operators, weights=None):
    """Unnormalized Choi matrix including an arbitrary input reference."""
    vectors = np.asarray(operators).reshape(len(operators), -1)
    if weights is None:
        weights = np.ones(len(operators))
    return vectors.T @ (np.asarray(weights)[:, None] * vectors.conj())


def check_conditional_port(rng, spin, rho, bypass, switch):
    """Compare direct angular averaging against the instrument using D_rho once."""
    size = int(2 * spin)
    charges = np.repeat(np.arange(size + 1) - spin, 2)  # charge-neutral two-level meter
    contact = random_unitary(rng, len(charges))
    if bypass:
        contact = block_diagonal(np.eye(len(charges)), contact)
        charges = np.tile(charges, 2)
    second = random_unitary(rng, len(charges))  # known once the common azimuth is drawn
    known_angle = 0.371
    differences = (charges[None, :] - charges[:, None]).astype(int)

    def spin_contact(angle):
        return contact * np.exp(1j * differences * angle)

    def route(operation):
        if switch:
            # Both paths share the Kraus index and the microscopic rotation.
            return block_diagonal(second @ operation, operation @ second)
        return operation

    base = spin_contact(known_angle)
    components = {ell: np.where(differences == ell, base, 0) for ell in range(-size, size + 1)}
    extreme_plus, extreme_minus = components[size], components[-size]
    close(extreme_minus.conj().T @ extreme_plus, 0)
    close(extreme_minus @ extreme_plus.conj().T, 0)
    combined = extreme_plus + extreme_minus
    singletons = [operator for ell, operator in components.items() if abs(ell) < size]
    instrument = singletons + [combined]
    close(sum(op.conj().T @ op for op in instrument), np.eye(len(charges)))

    # On the combined outcome, sign-label the orthogonal output spin levels,
    # apply D_rho on that label, and uncompute. These are its two Kraus terms.
    radius = abs(rho)
    phase = np.exp(0.5j * np.angle(rho))
    simulated = singletons + [
        sqrt((1 + sign * radius) / 2)
        * (phase * extreme_plus + sign * phase.conjugate() * extreme_minus)
        for sign in (1, -1)
    ]
    close(sum(op.conj().T @ op for op in simulated), np.eye(len(charges)))

    harmonic = 2 * size
    # Finite Fourier quadrature is exact: the weighted Choi integrand has degree <=2k.
    deltas = 2 * pi * np.arange(4 * harmonic + 1) / (4 * harmonic + 1)
    weights = (1 + 2 * (rho * np.exp(-1j * harmonic * deltas)).real) / len(deltas)
    assert min(weights) >= -1e-15
    close(sum(weights), 1)
    direct = choi([route(spin_contact(known_angle + delta)) for delta in deltas], weights)
    reconstructed = choi([route(operator) for operator in simulated])
    close(reconstructed, direct)


def state(q, rho):
    coherence = sqrt(q * (1 - q)) * rho
    return np.array([[q, coherence], [coherence.conjugate(), 1 - q]], dtype=complex)


def check_one_program():
    x = np.array([[0, 1], [1, 0]])
    for rho in (0.4, 0.15 - 0.19j, 0.5j):
        tau = state(0.5, rho)
        close(tau.T, x @ tau @ x)
        # The diagonal filter prepares the unbalanced output at its heralded rate.
        for q in (0.15, 0.5, 0.8):
            success = 1 / (2 * max(q, 1 - q))
            filt = np.diag(np.sqrt([2 * success * q, 2 * success * (1 - q)]))
            close(filt @ tau @ filt, success * state(q, rho))

    # A CPTP map valid on the physical open disk would extend by affinity to
    # its pure boundary. Orthogonal +/- inputs with nonorthogonal pure outputs
    # force orthogonal environments. The +i output would thus be this mixture.
    for q in (0.15, 0.8):
        plus, minus = state(q, 1), state(q, -1)
        overlap = abs(2 * q - 1)
        close(np.trace(plus @ minus), overlap**2)
        forced = (plus + minus) / 2
        purity = np.trace(forced @ forced).real
        close(purity, (1 + overlap**2) / 2)
        desired = state(q, 1j)
        close(np.trace(desired @ desired), 1)
        assert purity < 1
    print("Single-program obstruction: forced purity 0.680000 vs required 1 at q=0.8.")


def two_probe_output(radius, phase, imbalance):
    a, b = sqrt(1 + imbalance) / 2, sqrt(1 - imbalance) / 2
    amplitudes = np.array([a, b, b, a])
    occupations = np.array([0, 1, 1, 2])
    hamming = np.array([[(i ^ j).bit_count() for j in range(4)] for i in range(4)])
    charge_change = occupations[None, :] - occupations[:, None]
    return (np.outer(amplitudes, amplitudes) * radius**hamming
            * np.exp(1j * phase * charge_change))


def fisher_and_commutator(density, derivatives):
    spectrum, eig = np.linalg.eigh(density)
    assert min(spectrum) > 0
    operators = []
    for derivative in derivatives:
        transformed = eig.conj().T @ derivative @ eig
        split = 2 * transformed / (spectrum[None, :] + spectrum[:, None])
        operators.append(eig @ split @ eig.conj().T)
    products = np.array([[np.trace(density @ left @ right) for right in operators]
                         for left in operators])
    return products.real, products[0, 1].imag


def check_fisher(radius, phase, imbalance):
    state_at = lambda r, phi: two_probe_output(r, phi, imbalance)
    density = state_at(radius, phase)
    step = 2e-6
    radial = (state_at(radius + step, phase) - state_at(radius - step, phase)) / (2 * step)
    angular = (state_at(radius, phase + step) - state_at(radius, phase - step)) / (2 * step)
    fisher, commutator = fisher_and_commutator(density, (radial, angular))
    squared = radius**2
    predicted_radial = 2 / (1 - squared) - 2 * imbalance**2 / (1 + squared)
    predicted_angular = 2 * squared * (1 + imbalance) * (1 - imbalance * (1 - squared))
    close(fisher, np.diag([predicted_radial, predicted_angular]), 3e-9)
    close(commutator, 0, 3e-9)
    return fisher


if __name__ == "__main__":
    rng = np.random.default_rng(81480)
    for j in (0.5, 1.0, 1.5):
        for coefficient in (0j, 0.2 + 0.3j, -0.3 + 0.4j):
            check_conditional_port(rng, j, coefficient, bypass=True, switch=False)
            check_conditional_port(rng, j, coefficient, bypass=False, switch=True)
    print("18 Choi comparisons passed for random co-rotating contacts, bypasses and switched routes.")
    check_one_program()
    for r in (0.1, 0.3, 0.4, 0.5):
        best_s = r**2 / (2 * (1 - r**2))
        for phi in (0.0, acos(0.6)):
            for s in (-0.3, 0.0, 0.22, best_s):
                check_fisher(r, phi, s)
        F = check_fisher(r, 0, best_s)
        assert F[1, 1] > 2 * r**2
        print(f"r={r:.1f}, s={best_s:.6f}: F_rr={F[0,0]:.8f}, "
              f"F_phase={F[1,1]:.8f}, two equatorial states={2*r**2:.8f}")
