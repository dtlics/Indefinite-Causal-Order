"""Verify local time-bin simulations of a mobile two-window sensor (NumPy)."""

from itertools import product
from math import comb

import numpy as np


def flip(theta, j):
    # Extremal basis +j,-j. Both spin-flip amplitudes have the same known phase.
    z = np.exp(2j * j * theta)
    return np.array([[0., z.conjugate()], [z, 0.]])


def check_routes(angles, j):
    a0, b0, a1, b1 = [flip(angle, j) for angle in angles]
    early_a = (b1 @ a0)[0, 0]
    early_b = (a1 @ b0)[0, 0]
    switched = early_a * early_b.conjugate()
    target = np.exp(2j * j * (angles[0] - angles[1] + angles[2] - angles[3]))

    # Parallel anticorrelated bins: A+ early and B- late, or A- late and B+ early.
    parallel = (a0[1, 0] * b1[0, 1]) * (a1[0, 1] * b0[1, 0]).conjugate()
    # Parallel correlated bins have a different occupation history, with the same moment.
    both_early_or_late = (a0[1, 0] * b0[0, 1]) * (a1[0, 1] * b1[1, 0]).conjugate()
    both_visits = (b0 @ a0)[0, 0] * (b1 @ a1)[1, 1].conjugate()
    # If the same site can be visited twice, prepare the positive extremum at both visits.
    x_gate = flip(0., j)
    revisit = (a1 @ x_gate @ a0)[1, 0] * (b1 @ x_gate @ b0)[1, 0].conjugate()
    np.testing.assert_allclose([switched, parallel, both_early_or_late, both_visits, revisit], target, atol=1e-12)

    # Separable probe pair, nuisance phases arbitrary, common randomized analyzer.
    alpha, beta = 2 * j * (angles[0] + angles[2]), 2 * j * (angles[1] + angles[3])
    for setting in [0., np.pi / 2]:
        phase = np.arange(4) * np.pi / 2
        correlation = np.mean(np.cos(alpha + phase) * np.cos(beta + phase - setting))
        assert abs(2 * correlation - (target * np.exp(1j * setting)).real) < 1e-12


def check_fixed_order():
    histories = [set(), {0}, {1}, {2}, {3}, {0, 3}]
    assert all(len(first | second) <= 3 for first in histories for second in histories)
    rng = np.random.default_rng(131)
    table = {tuple(sorted(s)): rng.normal(size=2**len(s)) + 1j * rng.normal(size=2**len(s)) for s in histories}

    def evaluate(entry, support):
        index = sum(entry[coordinate] << i for i, coordinate in enumerate(support))
        return table[support][index]

    for first in table:
        for second in table:
            means = []
            for parity in [0, 1]:
                samples = [entry for entry in product(range(2), repeat=4) if sum(entry) % 2 == parity]
                means.append(np.mean([evaluate(row, first) * evaluate(row, second).conjugate() for row in samples]))
            np.testing.assert_allclose(*means, atol=1e-12)


def check_receivers(angles, scalar, j):
    # Entries on a given site are indexed by E,L. Before its flip, E has +j and L -j.
    ta = np.exp(1j * (scalar[[0, 2]] + 2 * j * angles[[0, 2]] * np.array([1., -1.])))
    tb = np.exp(1j * (scalar[[1, 3]] + 2 * j * angles[[1, 3]] * np.array([1., -1.])))
    joint = np.kron(ta, tb)
    target = joint[1] * joint[2].conjugate()
    dressed = 2 * j * (angles[0] - angles[1] + angles[2] - angles[3])
    dressed += scalar[0] - scalar[1] - scalar[2] + scalar[3]
    np.testing.assert_allclose(target, np.exp(1j * dressed), atol=1e-12)
    bell = joint * np.array([0., 1., 1., 0.]) / np.sqrt(2.)
    separable = joint / 2
    np.testing.assert_allclose(abs(separable[1])**2 + abs(separable[2])**2, .5)

    def equatorial(phase):
        return np.array([[0., np.exp(-1j * phase)], [np.exp(1j * phase), 0.]])

    for difference in [0., np.pi / 2, .379]:
        all_trials = []
        reference = (target * np.exp(1j * difference)).real
        for common in np.arange(4) * np.pi / 2:
            observable = np.kron(equatorial(common + difference), equatorial(common))
            np.testing.assert_allclose(np.vdot(bell, observable @ bell), reference, atol=1e-12)
            all_trials.append(np.vdot(separable, observable @ separable).real)
        assert abs(np.mean(all_trials) - reference / 2) < 1e-12


def check_loss():
    first, second = .81, .62
    angle = .4
    for phase in np.linspace(0., np.pi, 9):
        surviving = np.array([np.sqrt(first) * np.exp(1j * angle), np.sqrt(second)]) / np.sqrt(2.)
        beam_splitter = np.array([[np.exp(1j * phase), 1.], [np.exp(1j * phase), -1.]]) / np.sqrt(2.)
        probabilities = abs(beam_splitter @ surviving)**2
        assert abs(probabilities.sum() - (first + second) / 2) < 1e-12
        assert abs(probabilities[0] - probabilities[1] - np.sqrt(first * second) * np.cos(angle + phase)) < 1e-12

    eta, detector = .9, .8
    per_run = np.array([eta**2 * detector, eta**2 * detector**2])
    per_incidence = per_run / np.array([1 + eta, 2])
    np.testing.assert_allclose(per_run, [.648, .5184])
    np.testing.assert_allclose(per_incidence, [.3410526315789474, .2592])
    print(f'Fisher information per squared slope per launch {per_run}, per incidence {per_incidence}')


def check_discrimination():
    trials = 4
    bell = 1 - .5 * (5 / 8)**trials
    joint = 1 - .5 * (13 / 16)**trials
    positive = (.75, 9 / 16)
    local = .5 * sum(comb(trials, k) * max(p**k * (1 - p)**(trials - k) for p in positive)
                     for k in range(trials + 1))
    np.testing.assert_allclose([bell, joint, local], [.9237060546875, .7820968627929688, .6633529663085938])
    print(f'Four-packet success: Bell {bell:.8f}, joint {joint:.8f}, local {local:.8f}')


def random_unitary(dimension, rng):
    matrix = rng.normal(size=(dimension, dimension)) + 1j * rng.normal(size=(dimension, dimension))
    return np.linalg.qr(matrix)[0]


def check_shared_bath():
    # Each contact deterministically flips its input spin while rotating a common bath.
    rng = np.random.default_rng(798)
    dimension = 5
    contact = {(s, t, spin): random_unitary(dimension, rng) for s in ['a', 'b'] for t in range(2) for spin in range(2)}
    wait = random_unitary(dimension, rng)
    psi = rng.normal(size=dimension) + 1j * rng.normal(size=dimension)
    psi /= np.linalg.norm(psi)
    for order in [('a', 'b'), ('b', 'a')]:
        flying = np.zeros((2, dimension), complex)
        flying[0] = psi
        local = np.zeros((2, 2, dimension), complex)
        first, second = (0, 1) if order[0] == 'a' else (1, 0)
        local[first, second] = psi
        for t, site in enumerate(order):
            flying = np.stack([contact[site, t, 1 - s] @ flying[1 - s] for s in range(2)])
            axis = 0 if site == 'a' else 1
            exposed = np.moveaxis(local, axis, 0)
            flipped = np.stack([exposed[1 - s] @ contact[site, t, 1 - s].T for s in range(2)])
            local = np.moveaxis(flipped, 0, axis)
            if t == 0:
                flying = flying @ wait.T
                local = local @ wait.T
        np.testing.assert_allclose(flying[0], local[1 - first, 1 - second], atol=1e-12)


if __name__ == '__main__':
    gen = np.random.default_rng(59661)
    for j in [.5, 1., 2.5, 5.]:
        for angles in gen.uniform(-np.pi, np.pi, size=(80, 4)):
            check_routes(angles, j)
            check_receivers(angles, gen.uniform(-np.pi, np.pi, size=4), j)
    check_fixed_order()
    check_shared_bath()
    check_loss()
    check_discrimination()
    print('Five routes, local and joint time-bin receivers, site phases, fixed-order parity and shared-bath checks passed.')
