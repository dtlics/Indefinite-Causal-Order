"""Verify the NV echo instrument, energy-transfer counting and measured-coupling example."""

import numpy as np


def coefficients(samples, tau):
    # Inputs in kHz and total Hahn time in microseconds. NV state 0 or -1.
    omega = 335.
    parallel, transverse = np.array(samples).T
    omega_tilt = np.hypot(omega - parallel, transverse)
    alpha = (2 * np.pi / 1000.) * omega * tau / 4
    beta = (2 * np.pi / 1000.) * omega_tilt * tau / 4
    tilt = (transverse / omega_tilt)**2
    a = 1 - 2 * np.sin(alpha)**2 * np.sin(beta)**2 * tilt
    bz = np.sin(2 * alpha) * np.sin(beta)**2 * tilt
    return a, bz


def parity(a, b, sites):
    return np.prod([b[i] if i in sites else a[i] for i in range(len(a))])


def check_quoted():
    table = [(-.1, 177.), (-39.4, 148.), (87.9, 122.), (-30., 80.5),
             (-16., 72.), (51.7, 58.), (-.1, 45.)]
    for tau, quoted in [(1.5, [2.22376843e-5, .0172153633]), (2.5, [9.85266137e-6, .127847532])]:
        a, bz = coefficients(table, tau)
        upper = np.sqrt(1 - a**2)
        answers = [abs(parity(a, b, range(4))) for b in [bz, upper]]
        np.testing.assert_allclose(answers, quoted, rtol=2e-7)
        full_commutator = np.array([[1.]])
        axes = [np.array([[1.]]), np.array([[1.]])]
        for k, (parallel, transverse) in enumerate(table):
            commutator = spin_commutator(parallel, transverse, tau)
            full_commutator = np.kron(full_commutator, commutator)
            z = np.diag([1., -1.])
            aligned = (commutator - commutator.conj().T) / (2j * upper[k])
            for choice, operator in enumerate([z, aligned]):
                axes[choice] = np.kron(axes[choice], operator if k < 4 else np.eye(2))
        dimension = len(full_commutator)
        for prediction, operator in zip(answers, axes):
            np.testing.assert_allclose(operator @ operator, np.eye(dimension), atol=1e-11)
            fringes = []
            for sign in [-1, 1]:
                state = (np.eye(dimension) + sign * operator) / dimension
                fringes.append(np.trace(state @ full_commutator))
            np.testing.assert_allclose(abs(fringes[1] - fringes[0]) / 2, prediction, atol=1e-12)
        print(f'tau={tau} us: axial D={answers[0]:.9f}, aligned D={answers[1]:.9f}')


def spin_commutator(parallel, transverse, tau):
    eye = np.eye(2)
    z = np.diag([1., -1.])
    x = np.array([[0., 1.], [1., 0.]])
    magnitude = np.hypot(335 - parallel, transverse)
    alpha = np.pi * 335 * tau / 2000
    beta = np.pi * magnitude * tau / 2000
    u0 = np.cos(alpha) * eye - 1j * np.sin(alpha) * z
    u1 = np.cos(beta) * eye - 1j * np.sin(beta) * ((335 - parallel) * z - transverse * x) / magnitude
    return (u1 @ u0).conj().T @ (u0 @ u1)


def check_matrices():
    z = np.diag([1., -1.])
    for parallel, transverse in [(-.1, 177.), (87.9, 122.)]:
        for tau in [1.2, 1.5, 2.7]:
            a, bz = coefficients([(parallel, transverse)], tau)
            comm = spin_commutator(parallel, transverse, tau)
            np.testing.assert_allclose(a[0], comm.trace() / 2)
            np.testing.assert_allclose(bz[0], (comm @ z).trace() / 2j)


def propagator(hamiltonian, dt):
    energies, vectors = np.linalg.eigh(hamiltonian)
    return (vectors * np.exp(-1j * energies * dt)) @ vectors.conj().T


def check_counting():
    rng = np.random.default_rng(8976)
    energies = np.array([-1., 0., 0., 1.])
    h0 = np.diag(energies)
    matrix = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    h1 = (matrix + matrix.conj().T) / 2
    weights = np.array([.11, .30, .42, .17])

    for u, t in [(.3, .5), (.5, .3), (.4, .4)]:
        a, b = propagator(h0, u), propagator(h1, t)
        # The protected-bit controls change the electron level on branch 0 at u, on 1 at t.
        branches = [np.eye(4, dtype=complex), np.eye(4, dtype=complex)]
        clock = sorted({0., u, t, u + t})
        for start, end in zip(clock, clock[1:]):
            for branch in [0, 1]:
                level = int(start >= u) if branch == 0 else int(start < t)
                branches[branch] = propagator([h0, h1][level], end - start) @ branches[branch]
        np.testing.assert_allclose(branches[0], b @ a, atol=1e-12)
        np.testing.assert_allclose(branches[1], a @ b, atol=1e-12)
        for phase in [1., np.exp(.72j)]:
            instrument = [(branches[0] + sign * phase * branches[1]) / 2 for sign in [-1, 1]]
            np.testing.assert_allclose(sum(k.conj().T @ k for k in instrument), np.eye(4), atol=1e-12)
            if u == t:
                electron_flip = np.kron(np.array([[0, 1], [1, 0]]), np.eye(4))
                conditional = np.block([[a, np.zeros_like(a)], [np.zeros_like(b), b]])
                hahn = electron_flip @ conditional @ electron_flip @ conditional
                preparation = np.kron(np.array([[1.], [1.]]) / np.sqrt(2), np.eye(4))
                for sign, expected in zip([-1, 1], instrument):
                    readout = np.kron(np.array([[1., sign * phase]]) / np.sqrt(2), np.eye(4))
                    np.testing.assert_allclose(readout @ hahn @ preparation, expected, atol=1e-12)
        observed = np.trace(np.diag(weights) @ branches[0].conj().T @ branches[1])
        work = energies[:, None] - energies[None, :]
        direct = np.sum(weights[None, :] * abs(b)**2 * np.exp(-1j * u * work))
        np.testing.assert_allclose(observed, direct, atol=1e-12)

    # Coherent initial energies can give a complex conjugation asymmetry.
    state = rng.normal(size=4) + 1j * rng.normal(size=4)
    state /= np.linalg.norm(state)
    b = propagator(h1, .85)
    coherences = []
    for u in [-.7, .7]:
        a = propagator(h0, u)
        coherences.append(np.vdot(state, (b @ a).conj().T @ a @ b @ state))
    assert abs(coherences[0].conjugate() - coherences[1]) > 1e-4

    probabilities = rng.dirichlet(np.ones(15))
    differences = np.arange(-7, 8)
    k = np.arange(8)
    measured = np.exp(-2j * np.pi * k[:, None] * differences / 15) @ probabilities
    spectrum = np.r_[measured, measured[1:][::-1].conj()]
    recovered = np.exp(2j * np.pi * differences[:, None] * np.arange(15) / 15) @ spectrum / 15
    np.testing.assert_allclose(recovered, probabilities, atol=1e-12)
    print('Two-time schedule, instrument normalization, energy characteristic and seven-setting reconstruction passed.')


if __name__ == '__main__':
    check_matrices()
    check_quoted()
    check_counting()
