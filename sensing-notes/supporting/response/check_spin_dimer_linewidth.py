"""Check local histories, bond line shapes, thermal states, and finite decisions."""

from itertools import product
from math import comb, cos, exp, log, pi

import numpy as np


I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1])
one = np.eye(4, dtype=complex)
P, Q, R = (np.kron(axis, axis) for axis in (X, Y, Z))
A, B = np.kron(X, I), np.kron(I, Y)
C = A @ B
z_site = np.kron(Z, I)
OPS = {'-': one, 'A': A, 'B': B}
J, K = pi / 2, pi / 7
H = J * (P + Q) + K * R
levels, vectors = np.linalg.eigh(H)
total_rate = .4
rates = [log(4 / 3) / 4, log(4) / 4]


def evolve(op, t, rate):
    unitary = (vectors * np.exp(-1j * t * levels)) @ vectors.conj().T
    result = unitary @ op @ unitary.conj().T
    for pauli, gamma in zip((P, Q, R), (rate, rate, total_rate - rate)):
        flip = -np.expm1(-2 * gamma * t) / 2
        result = (1 - flip) * result + flip * pauli @ result @ pauli
    return result


def evolve_exchange_angle(op, t, rate):
    """Gaussian white noise on XX+YY and ZZ, in their common eigenbasis."""
    relaxation = np.zeros((4, 4))
    for observable, variance in ((P + Q, rate), (R, total_rate - rate)):
        diagonalized = vectors.conj().T @ observable @ vectors
        diagonal = np.diag(diagonalized).real
        assert np.allclose(diagonalized, np.diag(diagonal))
        relaxation += variance * (diagonal[:, None] - diagonal[None, :])**2 / 2
    exponents = -1j * (levels[:, None] - levels[None, :]) - relaxation
    return vectors @ ((vectors.conj().T @ op @ vectors) * np.exp(t * exponents)) @ vectors.conj().T


def kernel(ket, bra, state, t, rate, evolution=evolve):
    early = OPS[ket[0]] @ state @ OPS[bra[0]]
    return np.trace(OPS[ket[1]] @ evolution(early, t, rate) @ OPS[bra[1]])


def local_clock_parities(state, t, rate, evolution):
    """Evolve two independent onsite clocks and an anticorrelated clock pair."""
    early = (C, A, B, one)
    late = (one, B, A, C)
    parity = np.kron(X, X)
    results = []
    for clock in (np.ones(4) / 2, np.array([0., 1., 1., 0.]) / np.sqrt(2)):
        reduced = np.zeros((4, 4), dtype=complex)
        for ket, bra in product(range(4), repeat=2):
            amplitude = clock[ket] * clock[bra].conjugate()
            bath = early[ket] @ state @ early[bra].conj().T
            bath = evolution(bath, t, rate)
            reduced[ket, bra] = amplitude * np.trace(late[ket] @ bath @ late[bra].conj().T)
        assert np.isclose(np.trace(reduced), 1.) and np.linalg.eigvalsh(reduced)[0] > -1e-12
        results.append(np.trace(parity @ reduced).real)
    return results


def thermal_gap(gibbs, first_bond_width):
    """Vary true thermal relaxation and longitudinal dephasing at fixed local width."""
    transverse = .02
    delta = first_bond_width - 4 * transverse
    longitudinal = (1.5 - delta) / 2 - transverse
    assert delta > 0 and longitudinal > 0

    def evolve_thermal(op, t, unused_rate):
        unitary = (vectors * np.exp(-1j * t * levels)) @ vectors.conj().T
        result = unitary @ op @ unitary.conj().T
        for axis, rate in ((P, transverse), (Q, transverse), (R, longitudinal)):
            flip = -np.expm1(-2 * rate * t) / 2
            result = (1 - flip) * result + flip * axis @ result @ axis
        reset = -np.expm1(-delta * t)
        return (1 - reset) * result + reset * np.trace(op) * gibbs

    return evolve_thermal


def tail(n, p, threshold):
    return sum(comb(n, k) * p**k * (1 - p)**(n - k)
               for k in range(threshold, n + 1))


def main():
    max_error = 0.0
    for beta in (0., .3, 4.):
        populations = np.exp(-beta * (levels - min(levels)))
        state = (vectors * (populations / sum(populations))) @ vectors.conj().T
        thermal_models = [thermal_gap(state, 4 * rate) for rate in rates]
        if beta:
            assert all(np.linalg.norm(model(one, 1., 0.) - one) > .01 for model in thermal_models)
        for t in (.13, .41, 1., 1.9):
            for direction in ('AB', 'BA', 'AA', 'BB'):
                if direction[0] == direction[1]:
                    site = direction[0]
                    allowed = ('--', site + '-', '-' + site, direction)
                else:
                    allowed = ('--', 'A-', '-A', 'B-', '-B', direction)
                for ket, bra in product(allowed, repeat=2):
                    for evolution in (evolve, evolve_exchange_angle):
                        values = [kernel(ket, bra, state, t, a, evolution) for a in rates]
                        max_error = max(max_error, abs(values[0] - values[1]))
                    thermal = [kernel(ket, bra, state, t, 0., model) for model in thermal_models]
                    max_error = max(max_error, abs(thermal[0] - thermal[1]))
            for rate in rates:
                switched = kernel('AB', 'BA', state, t, rate)
                max_error = max(max_error, abs(switched - kernel('AA', 'BB', state, t, rate)))
                shared = kernel('AB', 'BA', state, t, rate, evolve_exchange_angle)
                held = kernel('AA', 'BB', state, t, rate, evolve_exchange_angle)
                max_error = max(max_error, abs(shared - held))
                weight = (1 + np.trace(state @ R).real) / 2
                shared_real = 1 - weight + weight * exp(-8 * rate * t) * cos(4 * J * t)
                max_error = max(max_error, abs(shared.real - shared_real))
                if t == 1:
                    max_error = max(max_error, abs(switched - exp(-4 * rate)))
                if beta == 0:
                    expected = exp(-4 * rate * t) * cos(2 * J * t)**2
                    max_error = max(max_error, abs(switched - expected))
                    for observable in (A, B):
                        corr = np.trace(observable @ evolve(observable / 4, t, rate))
                        expected_local = exp(-2 * total_rate * t) * cos(2 * J * t) * cos(2 * K * t)
                        max_error = max(max_error, abs(corr - expected_local))
                if t == 1 or beta == 0:
                    # Binary projective Z at each endpoint, Lüders first read.
                    corr = np.trace(z_site @ evolve((state @ z_site + z_site @ state) / 2, t, rate))
                    max_error = max(max_error, abs(corr.real - switched.real))
            if t == 1:
                for rate, model in zip(rates, thermal_models):
                    fringe = kernel('AB', 'BA', state, t, 0., model)
                    max_error = max(max_error, abs(fringe - exp(-4 * rate)))
    pure = np.array([1., 2j, -1., 1.j])
    pure /= np.linalg.norm(pure)
    scrambled = np.outer(pure, pure.conj())
    weights = np.exp(-.5 * (levels - min(levels)))
    thermal_reference = (vectors * (weights / sum(weights))) @ vectors.conj().T
    for state in (one / 4, scrambled):
        for t in (.19, .67, 1.):
            for rate in rates:
                cases = ((evolve, exp(-4 * rate * t) * cos(2 * J * t)**2),
                         (evolve_exchange_angle, (1 + exp(-8 * rate * t) * cos(4 * J * t)) / 2),
                         (thermal_gap(thermal_reference, 4 * rate),
                          exp(-4 * rate * t) * cos(2 * J * t)**2))
                for model, expected in cases:
                    independent, anticorrelated = local_clock_parities(state, t, rate, model)
                    routed = kernel('AB', 'BA', state, t, rate, model)
                    max_error = max(max_error, abs(independent - expected),
                                    abs(anticorrelated - routed.real))
    assert max_error < 3e-13
    ideal_success = (1 + (.75 - .25) / 2) / 2
    eta, vis = .8, .9
    p0, p1 = [eta * (1 - vis * exp(-4 * rate)) / 2 for rate in rates]
    best = None
    for n in range(1, 250):
        for threshold in range(1, n + 1):
            false_alarm = tail(n, p0, threshold)
            miss = 1 - tail(n, p1, threshold)
            if max(false_alarm, miss) < .05:
                best = n, threshold, false_alarm, miss
                break
        if best:
            break
    assert best and best[0] < 100
    dsum = (max(levels) - min(levels)) + 2 * total_rate + sum(rates)
    print(f'max history / line-shape discrepancy {max_error:.4g}')
    print(f'ideal and impaired equal-prior success {ideal_success:.6f} {(1 + p1 - p0) / 2:.6f}')
    print(f'dark probabilities {p0:.6f} {p1:.6f}')
    print('launches, threshold, false alarm, miss', best)
    print(f'positive-gap sufficient pulse-width threshold {.09 / (2 * dsum):.8f} gap units')
    print(f'D0+D1 in reciprocal gap units {dsum:.7f}')


if __name__ == '__main__':
    main()
