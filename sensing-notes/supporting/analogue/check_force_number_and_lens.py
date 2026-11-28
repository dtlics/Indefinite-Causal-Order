"""Check nonlinear force-pulse timing and its chronological comparators. Requires NumPy."""

import math

import numpy as np


def spectral_timing_check():
    """A non-phase-covariant channel with two noncommuting random-unitary Kraus terms."""
    rng = np.random.default_rng(712)
    dimension = 5
    population = 0.72 ** np.arange(dimension)
    population /= population.sum()
    phases = 0.29 * np.arange(dimension) ** 2
    pulse = np.diag(np.exp(1j * phases))
    rho = np.diag(population)
    early_late = 0j
    transition = np.zeros((dimension, dimension))
    for weight in (0.38, 0.62):
        sample = rng.normal(size=rho.shape) + 1j * rng.normal(size=rho.shape)
        channel = np.linalg.qr(sample)[0]
        early, late = channel @ pulse, pulse @ channel
        early_late += weight * np.trace(early @ rho @ late.conj().T)
        transition += weight * abs(channel.T) ** 2 * population[:, None]
    number_record = np.sum(transition * np.exp(1j * (phases[:, None] - phases[None, :])))
    np.testing.assert_allclose(number_record, early_late, atol=2e-15)
    # A decohered number-transition channel also allows the final Fock state to be kept.
    transfer = transition / population[:, None]
    control = np.array([[0.6, 0.3 + 0.1j], [0.3 - 0.1j, 0.4]])
    switched = np.zeros((2 * dimension, 2 * dimension), complex)
    registered = np.zeros_like(switched)
    for k in range(dimension):
        for m in range(dimension):
            kraus = np.zeros_like(pulse)
            kraus[m, k] = np.sqrt(transfer[k, m])
            order = np.block([[kraus @ pulse, 0 * pulse], [0 * pulse, pulse @ kraus]])
            switched += order @ np.kron(control, rho) @ order.conj().T
            phase = np.diag(np.exp(1j * np.array([phases[k] - phases[m], 0])))
            number = np.zeros_like(pulse)
            number[m, m] = 1
            registered += transition[k, m] * np.kron(phase @ control @ phase.conj().T, number)
    np.testing.assert_allclose(registered, switched, atol=2e-15)


def increments(n, eta, nu):
    up = (1 + n) * nu
    down = n * (1 - eta + nu)
    constant = 1 + up + down
    root = math.sqrt(constant**2 - 4 * up * down)
    ratio_up = 2 * up / (constant + root)
    return (
        (up + down) / (1 + 2 * (up + down)),
        1 - 1 / root,
        ratio_up / (root * (1 - ratio_up)),
    )


def fock_increment_check(n, eta, nu, cutoff):
    """Build the entire joint law from independent loss/Fock-amplifier transition matrices."""
    gain = 1 + nu
    keep = eta / gain
    loss = np.zeros((cutoff, cutoff))
    amplifier = np.zeros_like(loss)
    for start in range(cutoff):
        for end in range(start + 1):
            loss[start, end] = (
                math.comb(start, end) * keep**end * (1 - keep) ** (start - end)
            )
        for end in range(start, cutoff):
            amplifier[start, end] = (
                math.comb(end, start) * (1 / gain) ** (start + 1)
                * (1 - 1 / gain) ** (end - start)
            )
    values = np.arange(cutoff)
    initial = (n / (1 + n)) ** values / (1 + n)
    joint = initial[:, None] * (loss @ amplifier)
    assert abs(joint.sum() - 1) < 6e-12
    delta = values[None, :] - values[:, None]
    empirical = tuple(joint[mask].sum() for mask in ((delta % 2) == 1, delta != 0, delta > 0))
    np.testing.assert_allclose(empirical, increments(n, eta, nu), atol=7e-12, rtol=0)
    angle = 0.71
    up = (1 + n) * nu
    down = n * (1 - eta + nu)
    characteristic = 1 / (1 + up + down - up * np.exp(1j * angle) - down * np.exp(-1j * angle))
    np.testing.assert_allclose(np.sum(joint * np.exp(1j * angle * delta)), characteristic, atol=7e-12)
    return empirical


def lens_check():
    nodes, weights = np.polynomial.hermite.hermgauss(36)
    weights /= np.sqrt(np.pi)
    occupation, kappa, signal = 4, 0.75, 0.04
    probe = np.sqrt(2 * (occupation + 0.5)) * nodes[:, None]
    force = np.sqrt(2 * signal) * nodes[None, :]
    pulse_difference = kappa * (probe**2 - (probe + force) ** 2) / 2
    two_readings = np.sum(weights[:, None] * weights[None, :] * np.exp(1j * pulse_difference))
    predicted = 1 / np.sqrt(1 + signal * (kappa**2 * (occupation + 0.5) + 1j * kappa))
    np.testing.assert_allclose(two_readings, predicted, atol=1e-13)
    return (1 - predicted.real) / 2


def gram_check():
    """Use non-Gaussian complex histories and compare all output overlap pairs and energies."""
    momentum = np.linspace(-12, 12, 8001)
    step = momentum[1] - momentum[0]
    histories = np.array([
        np.exp(-0.42 * (momentum - 0.5)**2 + 0.28j * momentum**2),
        (momentum + 0.2j) * np.exp(-0.23 * (momentum + 0.3)**2 - 0.7j * momentum),
    ])
    histories /= np.sqrt(step * np.sum(abs(histories) ** 2, axis=1))[:, None]
    weights = np.array([0.27, 0.73])
    amplitude = np.sqrt(weights @ (abs(histories) ** 2))
    impulses = np.array([-3.8, -0.3, 0, 0.06, 0.91, 4.3])
    phases = np.exp(-1j * impulses[:, None] * momentum)
    ordinary = phases * amplitude
    switched = (phases[:, None, :] * np.sqrt(weights)[None, :, None] * histories).reshape(
        len(impulses), -1
    )
    np.testing.assert_allclose(ordinary.conj() @ ordinary.T * step,
                               switched.conj() @ switched.T * step, atol=2e-14)
    energy_terms = lambda waves: step * np.sum(
        abs(np.gradient(waves, step, axis=-1)) ** 2 + abs(momentum * waves) ** 2, axis=-1
    )
    assert energy_terms(amplitude) < weights @ energy_terms(histories)


def main():
    spectral_timing_check()
    gram_check()
    fock_increment_check(1.2, 0.71, 0.27, 95)
    null = fock_increment_check(10, 0.9, 0, 310)
    lossy = fock_increment_check(10, 0.9, 0.01, 310)
    closed = fock_increment_check(10, 1, 0.01, 310)
    assert null[2] == 0
    counts = tuple(math.ceil(math.log(0.05) / math.log1p(-p)) for p in closed[:2])
    assert counts == (19, 18)
    print(f"Lossy ordinary number increase {lossy[2]:.9f}, null {null[2]:.9f}")
    print(f"Lossy switched parity dark under null {null[0]:.9f}, signal {lossy[0]:.9f}")
    print(f"Lossless parity {closed[0]:.9f}, any change {closed[1]:.9f}, 95% counts {counts}")
    print(f"Thermal lens dark {lens_check():.9f}")
    print("Spectral channel, direct Fock law, lens quadrature, Gram equality and energy checks passed")


if __name__ == "__main__":
    main()
