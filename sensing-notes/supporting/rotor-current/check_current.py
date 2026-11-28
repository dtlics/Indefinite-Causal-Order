"""Checks for a stationary four-sector current and fixed-window receivers."""
from itertools import product
from math import atan, cos, erf, exp, pi, sin, sqrt

import numpy as np

A = np.array([1, 1, -1, -1])
B = np.array([1, -1, 1, -1])
ATOL = 2e-12


def joint(increments):
    sectors = np.arange(4)
    return np.asarray(increments)[(sectors[None, :] - sectors[:, None]) % 4] / 4


def parity_audit(weights):
    first, last = np.indices((4, 4))
    signs = np.array([A[first], A[last], B[first], B[last]])
    current = weights[1] - weights[3]
    difference = joint(weights) - joint(weights).T
    for powers in product(range(2), repeat=4):
        parity = np.prod(signs ** np.array(powers)[:, None, None], axis=0)
        expected = {(1, 1, 1, 0): 2 * current, (1, 1, 0, 1): -2 * current}
        assert abs(np.sum(parity * difference) - expected.get(powers, 0)) < ATOL


def fringe(phase, weights):
    distribution = joint(weights)
    delta = distribution - distribution.T
    # Balanced time-bin state has off-diagonal entry phase/2.
    return abs(np.sum(delta * phase)) / 2


def check_receivers(weights, beta):
    first, last = np.indices((4, 4))
    current = abs(weights[1] - weights[3])
    f = np.exp(1j * (pi * A / 2 - beta * B))
    switched = f[first] * f[last].conj()
    joint_contact = np.exp(1j * (pi * A / 2 + beta * B))
    same_window = joint_contact[last] * joint_contact[first].conj()
    assert np.allclose(same_window, switched)
    ordinary = A[first] * A[last] * np.exp(1j * beta * B[last])
    retimed = A[first] * A[last] * np.exp(2j * beta * B[last])
    for phase, scale in ((switched, abs(sin(2*beta))), (ordinary, sin(beta)),
                         (retimed, abs(sin(2*beta)))):
        assert abs(fringe(phase, weights) - current * scale) < ATOL
    angular_shift = (A + 1j * np.roll(A, -1)) / sqrt(2)
    assert np.allclose(angular_shift, np.exp(1j * (pi/4 - np.arange(4) * pi/2)))
    assert abs(fringe(angular_shift[first] * angular_shift[last].conj(), weights)
               - current) < ATOL
    # A redesigned quadrature track also reaches the endpoint-camera distance.
    quadrature = A[first] * (A * B)[last]
    assert abs(fringe(quadrature, weights) - current) < ATOL


def gaussian_hat_increment(mean, deviation):
    """Four relative-sector probabilities, periodizing a triangular conditional law."""
    def cdf(x):
        return (1 + erf(x/sqrt(2))) / 2

    def pdf(x):
        return exp(-x*x/2) / sqrt(2*pi)

    def truncated(a, b):
        low, high = (a-mean)/deviation, (b-mean)/deviation
        mass = cdf(high) - cdf(low)
        first_moment = mean * mass + deviation * (pdf(low) - pdf(high))
        return mass, first_moment

    bins = np.zeros(4)
    for center in range(-24, 25):
        left, left_first = truncated(center-1, center)
        right, right_first = truncated(center, center+1)
        bins[center % 4] += (1-center)*left + left_first + (1+center)*right - right_first
    assert abs(bins.sum() - 1) < ATOL
    return bins


def random_unitary(n, rng):
    matrix = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
    q, r = np.linalg.qr(matrix)
    return q * (r.diagonal() / abs(r.diagonal())).conj()


def random_fixed_order(weights, beta, early_name, rng):
    """Exact average for one randomized admissible coherent two-window receiver."""
    late_name = 'B' if early_name == 'A' else 'A'
    routes = [('-', '-'), ('-', 'A'), ('-', 'B'), ('A', '-'), ('B', '-'),
              (early_name, late_name)]
    n = 2 * len(routes)
    initial = random_unitary(n, rng)[:, 0]
    middle = np.eye(n, dtype=complex)
    gate = []
    for slot in (0, 1):
        layers = {1: np.eye(n, dtype=complex), -1: np.eye(n, dtype=complex)}
        mixer = np.eye(n, dtype=complex)
        for name in 'AB-':
            ix = np.array([2*m+k for m, route in enumerate(routes)
                           if route[slot] == name for k in range(2)])
            block = np.ix_(ix, ix)
            mixer[block] = random_unitary(len(ix), rng)
            if name != '-':
                bound = pi/2 if name == 'A' else beta
                basis = random_unitary(len(ix), rng)
                angles = rng.uniform(-bound, bound, len(ix))
                for sign in (1, -1):
                    layers[sign][block] = (basis * np.exp(1j*sign*angles)) @ basis.conj().T
        middle = mixer @ middle
        gate.append(layers)

    def pulse(slot, orientation):
        result = np.eye(n, dtype=complex)
        for name, sign in [('A', A[orientation]), ('B', B[orientation])]:
            ix = [2*m+k for m, route in enumerate(routes) if route[slot] == name
                  for k in range(2)]
            block = np.ix_(ix, ix)
            result[block] = gate[slot][sign][block]
        return result

    difference = joint(weights) - joint(weights).T
    density_difference = np.zeros((n, n), complex)
    for i, j in product(range(4), repeat=2):
        psi = pulse(1, j) @ middle @ pulse(0, i) @ initial
        density_difference += difference[i, j] * np.outer(psi, psi.conj())
    distance = np.sum(np.abs(np.linalg.eigvalsh(density_difference))) / 2
    assert distance <= abs(weights[1] - weights[3]) * sin(beta) + ATOL


def ring_check():
    cw, ccw = 9.0, 1.0
    k, drift = cw + ccw, cw - ccw
    tau = atan(drift/k) / drift
    shift = np.roll(np.eye(4), -1, axis=0)
    generator = cw*shift + ccw*shift.T - k*np.eye(4)
    vals, vecs = np.linalg.eig(generator)
    transition = ((vecs * np.exp(vals*tau)) @ np.linalg.inv(vecs)).real
    theory = np.array([(1 + (-1)**l * exp(-2*k*tau)
                        + 2*exp(-k*tau)*cos(drift*tau-l*pi/2))/4 for l in range(4)])
    assert np.allclose(transition[0], theory)
    distance = exp(-k*tau) * sin(drift*tau)
    assert abs(distance - (theory[1]-theory[3])) < ATOL
    print(f"Jump ring: tau={tau:.9f}, Psw={(1+distance)/2:.8f}, "
          f"Pord={(1+distance/sqrt(2))/2:.8f}")


if __name__ == '__main__':
    rng = np.random.default_rng(137)
    sector_width = pi/2
    brownian = gaussian_hat_increment(1, 0.10 / sector_width)
    current = brownian[1] - brownian[3]
    print("Brownian bins:", np.round(brownian, 9))
    print(f"D={current:.9f}, Psw={(1+current)/2:.8f}, "
          f"Pord={(1+current/sqrt(2))/2:.8f}, "
          f"Psw(eta*v=.72)={(1+.72*current)/2:.8f}")
    ordinary_success = (1 + current/sqrt(2))/2
    majority = 3*ordinary_success**2 - 2*ordinary_success**3
    offset = .01
    crossing_bound = (sector_width*offset + .10*sqrt(2*offset/pi)) / sector_width
    print(f"Pord(3 independent)={majority:.8f}, "
          f"retimed ordinary lower bound={(1+current)/2-crossing_bound:.8f}")
    for weights in [brownian, np.array([0, 1, 0, 0])] + [rng.dirichlet(np.ones(4))
                                                         for _ in range(20)]:
        parity_audit(weights)
        for beta in (0, pi/9, pi/4, pi/3, pi/2):
            check_receivers(weights, beta)
        for order in 'AB':
            random_fixed_order(weights, pi/4, order, rng)
    ring_check()
    print("All parity, camera, switch, ordinary, aperture and retiming checks passed.")
