"""Check the lossy continuous-force transducer. Requires Python 3 and NumPy."""

import numpy as np


def microscopic_branch(sign, beta, readout, steps, drives):
    """Chronological common force kicks and independent beam-splitter loss ports."""
    displacements = np.zeros(len(steps) + 1, complex)
    displacements[0] = sign * beta
    phase = 0.
    for port, (transmission, force) in enumerate(zip(steps, drives, strict=True), start=1):
        phase += np.imag(force * displacements[0].conjugate())
        displacements[0] += force
        displacements[port] = np.sqrt(1 - transmission**2) * displacements[0]
        displacements[0] *= transmission
    final_kick = -sign * readout
    phase += np.imag(final_kick * displacements[0].conjugate())
    displacements[0] += final_kick
    return phase, displacements


def branch_overlap(plus, minus, variance):
    """Thermal trace of two complete output displacements and their Weyl phases."""
    phase_p, output_p = plus
    phase_m, output_m = minus
    total_phase = phase_p - phase_m + np.vdot(output_m, output_p).imag
    distance_squared = np.linalg.norm(output_p - output_m)**2
    return np.exp(1j * total_phase - variance * distance_squared / 2)


def check_outgoing_fields():
    rng = np.random.default_rng(17334)
    for trial in range(160):
        number = rng.integers(1, 16)
        steps = rng.uniform(.83, 1, number)
        drives = (rng.normal(size=number) + 1j*rng.normal(size=number)) * .17
        beta, b = (rng.normal(size=2) + 1j*rng.normal(size=2)) * .43
        r = steps.prod()
        if trial % 3 == 0:
            b = r * beta
        variance = rng.uniform(1, 4)
        plus = microscopic_branch(1, beta, b, steps, drives)
        minus = microscopic_branch(-1, beta, b, steps, drives)
        alpha = 0j
        for step, force in zip(steps, drives, strict=True):
            alpha = step * (alpha + force)
        np.testing.assert_allclose(plus[1][0], alpha + r*beta - b, atol=2e-15)
        exact = np.exp(4j*np.imag(b.conjugate()*alpha) -
                       2*variance*((1-r*r)*abs(beta)**2 + abs(b-r*beta)**2))
        np.testing.assert_allclose(branch_overlap(plus, minus, variance), exact, atol=4e-15)

    eta, d, variance = .72, .36 + .57j, 2.4
    steps = [np.sqrt(eta), 1]
    driven = microscopic_branch(1, 0, 0, steps, [d, -np.sqrt(eta)*d])
    dark = microscopic_branch(-1, 0, 0, steps, [0, 0])
    np.testing.assert_allclose(driven[1][0], dark[1][0])
    np.testing.assert_allclose(branch_overlap(driven, dark, variance),
                               np.exp(-variance*(1-eta)*abs(d)**2/2))


def displacement(z, dimension):
    annihilation = np.diag(np.sqrt(np.arange(1, dimension)), 1)
    generator = z*annihilation.T - z.conjugate()*annihilation
    eigenvalues, vectors = np.linalg.eigh(-1j*generator)
    return (vectors * np.exp(1j*eigenvalues)) @ vectors.conj().T


def check_fock_source():
    """Apply an actual two-mode beam splitter to Fock and thermal inputs."""
    dimension = 12
    identity = np.eye(dimension)
    a = np.diag(np.sqrt(np.arange(1, dimension)), 1)
    r = .78
    angle = np.arccos(r)
    hamiltonian = -1j*(np.kron(a, a.T) - np.kron(a.T, a))
    eigenvalues, vectors = np.linalg.eigh(hamiltonian)
    splitter = (vectors * np.exp(1j*angle*eigenvalues)) @ vectors.conj().T
    source = np.eye(dimension)[1]
    bath_mean = .09
    ratio = bath_mean / (1 + bath_mean)
    bath_weights = (1 - ratio) * ratio**np.arange(dimension)
    input_columns = np.kron(source[:, None], np.diag(np.sqrt(bath_weights)))
    alpha = .08 + .11j
    beta = .12 - .07j

    for b in (0j, r*beta, beta/r, -.09+.04j):
        arms = []
        for s in (1, -1):
            driven = np.kron(displacement(alpha, dimension), identity)
            initial = np.kron(displacement(s*beta, dimension), identity)
            final = np.kron(displacement(-s*b, dimension), identity)
            arms.append(final @ driven @ splitter @ initial @ input_columns)
        direct = np.vdot(arms[1], arms[0])
        z = 2 * (beta - r*b)
        fock_characteristic = (1-abs(z)**2) * np.exp(-abs(z)**2/2)
        exact = np.exp(4j*np.imag(b.conjugate()*alpha) -
                       2*(2*bath_mean+1)*(1-r*r)*abs(b)**2) * fock_characteristic
        np.testing.assert_allclose(direct, exact, atol=4e-10, rtol=0)


def check_readout():
    def fisher(b, beta, r, variance):
        return 16*b*b * np.exp(-4*variance*((1-r*r)*beta**2 + (b-r*beta)**2))

    for r in (.25, np.sqrt(.8), .97):
        for variance in (1, 2.7):
            for beta in (0, .26, 1):
                best_b = (r*beta + np.sqrt((r*beta)**2 + 1/variance))/2
                nearby = np.linspace(0, 2*best_b, 1001)
                np.testing.assert_allclose(fisher(nearby, beta, r, variance).max(),
                                           fisher(best_b, beta, r, variance))
            b = 1 / np.sqrt(4*variance*(1-r*r))
            optimum = 4 / (np.e*variance*(1-r*r))
            np.testing.assert_allclose(fisher(b, r*b, r, variance), optimum)
            np.testing.assert_allclose(fisher(r*b, b, r, variance), r*r*optimum)

    eta, energy = .8, 1
    r = np.sqrt(eta)
    best_b = (r+np.sqrt(r*r+1))/2
    squeezed_fi = 4 / (1-eta+eta*(np.sqrt(energy+1)-np.sqrt(energy))**2)
    numbers = [fisher(r, 1, r, 1), fisher(best_b, 1, r, 1), squeezed_fi]
    np.testing.assert_allclose(numbers, [5.751, 7.358, 11.86], atol=.005)
    print("One-quantum Fisher information, closed / optimized / squeezed homodyne:",
          " / ".join(f"{value:.6f}" for value in numbers))


def check_frequency_filter():
    kappa, duration = .41, 1.7
    decay = kappa / 2
    dt = duration / 50000
    times = (np.arange(50000)+.5)*dt
    weights = np.exp(-decay*(duration-times))
    resonant = (1-np.exp(-decay*duration))/decay
    for k in (0, 1, -1, 7):
        omega = 2*np.pi*k/duration
        integrated = dt * np.sum(weights*np.exp(1j*omega*times))
        exact = (np.exp(1j*omega*duration)-np.exp(-decay*duration))/(decay+1j*omega)
        np.testing.assert_allclose(integrated, exact, atol=8e-10)
        np.testing.assert_allclose(abs(exact)/resonant, decay/np.hypot(decay, omega))


if __name__ == "__main__":
    check_outgoing_fields()
    check_fock_source()
    check_readout()
    check_frequency_filter()
    print("Microscopic loss ports, Fock input, frequency filter and Fisher optima passed.")
