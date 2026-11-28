"""Verify two-contact Gaussian sign tests and the pure-pair joint bound. Needs NumPy."""

from math import asin, atanh, cosh, exp, pi, sinh, sqrt, tanh

import numpy as np
from numpy.polynomial.hermite import hermgauss


def outer(vector):
    return np.outer(vector, vector.conj())


def distance(first, second):
    return np.abs(np.linalg.eigvalsh(first-second)).sum()/2


def local_information(state, slope):
    eigenvalues, basis = np.linalg.eigh(state)
    denominator = eigenvalues[:, None]+eigenvalues[None, :]
    score = basis.conj().T @ slope @ basis
    return np.sum(2*np.abs(score[denominator > 1e-12])**2
                  / denominator[denominator > 1e-12])


def pure_pair_checks():
    for squeezing in [.025, .3, .55, 1.6]:
        lam = tanh(squeezing)
        numbers = np.arange(64)
        positive = lam**numbers
        positive /= np.linalg.norm(positive)
        negative = positive*(-1)**numbers
        # The index n labels |n,n>. X on both parity bits maps n to n xor 1.
        flip = numbers ^ 1
        margin = tanh(2*squeezing)
        np.testing.assert_allclose([positive@positive[flip], negative@negative[flip]],
                                   [margin, -margin])
        np.testing.assert_allclose(distance(outer(positive), outer(negative)), margin)
        np.testing.assert_allclose(positive@negative, 1/cosh(2*squeezing))


def average_state(covariance, mapper):
    nodes, weights = hermgauss(24)
    factor = np.linalg.cholesky(covariance)
    total = 0.
    for i, u in enumerate(nodes):
        for j, v in enumerate(nodes):
            x, y = sqrt(2)*factor@np.array([u, v])
            total += weights[i]*weights[j]*mapper(x, y)/pi
    return total


def rotation(axis, angle):
    return np.cos(angle)*np.eye(2)-1j*np.sin(angle)*axis


def check_kicks(rng):
    paulis = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
    for _ in range(5):
        variances = rng.uniform(.5, 1.1, 2)
        corr = rng.uniform(.15, .65)*np.sqrt(np.prod(variances))
        g, h = rng.uniform(.15, .65, 2)
        u, v = rng.normal(size=(2, 3))
        axis_a = np.einsum("i,ijk->jk", u/np.linalg.norm(u), paulis)
        axis_b = np.einsum("i,ijk->jk", v/np.linalg.norm(v), paulis)
        initial = rng.normal(size=4)+1j*rng.normal(size=4)
        initial /= np.linalg.norm(initial)

        def switch_state(phi, psi):
            a, b = rotation(axis_a, phi), rotation(axis_b, psi)
            return outer(np.r_[b@a@initial[:2], a@b@initial[2:]])

        def choi_state(phi, psi):
            return outer(np.kron([np.cos(phi), -1j*np.sin(phi)],
                                 [np.cos(psi), -1j*np.sin(psi)]))

        active_weight = rng.uniform(.1, .9)

        def bypass_state(phi, psi):
            active = np.kron([np.cos(phi), -1j*np.sin(phi)],
                             [np.cos(psi), -1j*np.sin(psi)])
            return outer(np.r_[sqrt(1-active_weight), sqrt(active_weight)*active])

        k = exp(-2*(g*g*variances[0]+h*h*variances[1]))*sinh(4*g*h*corr)
        c = exp(-2*(g*g*variances[0]+h*h*variances[1]))*cosh(4*g*h*corr)
        phase_variances = np.diag([g*g*variances[0], h*h*variances[1]])
        off = np.array([[0, g*h*corr], [g*h*corr, 0]])
        for mapper in (switch_state, choi_state):
            positive = average_state(phase_variances+off, mapper)
            negative = average_state(phase_variances-off, mapper)
            corners = sum(i*j*mapper(i*pi/4, j*pi/4) for i in [-1, 1] for j in [-1, 1])/4
            np.testing.assert_allclose(positive-negative, 2*k*corners, atol=3e-13)
            state, slope = (positive+negative)/2, (positive-negative)/2
            information = local_information(state, slope)
            assert distance(positive, negative) <= k+2e-13
            assert information <= k*k/(1-c*c)+2e-13
            if mapper is choi_state:
                np.testing.assert_allclose([distance(positive, negative), information],
                                           [k, k*k/(1-c*c)], atol=3e-13)
        positive = average_state(phase_variances+off, bypass_state)
        negative = average_state(phase_variances-off, bypass_state)
        m = exp(-.5*(g*g*variances[0]+h*h*variances[1]))*sinh(g*h*corr)
        p = active_weight
        common_bypass = 2*sqrt(p*((1-p)*m*m+p*(k/4)**2))+2*p*k/4
        np.testing.assert_allclose(distance(positive, negative), common_bypass)


def finite_example(rng):
    r, n, eta = .5, .2, .7
    variance = (1-eta+eta*(2*n+1)*cosh(2*r))/2
    moment = eta*(2*n+1)*sinh(2*r)/2
    rho = moment/variance
    u = atanh(rho)/rho
    g = sqrt(u/(4*variance))
    kick = (1+exp(-u)*sinh(rho*u))/2
    homodyne = .5+asin(rho)/pi
    heterodyne = (1+moment/(variance+.5))/2
    assert moment**2 > (variance-.5)**2
    sample = rng.normal(size=(4, 200000))
    homo_decisions = sample[0]*(rho*sample[0]+sqrt(1-rho*rho)*sample[1]) > 0
    het_rho = moment/(variance+.5)
    brighter = (1+het_rho)*(sample[0]**2+sample[1]**2)
    dimmer = (1-het_rho)*(sample[2]**2+sample[3]**2)
    assert abs(homo_decisions.mean()-homodyne)<.004
    assert abs(np.mean(brighter>dimmer)-heterodyne)<.004
    print(f"r=.5, n=.2, transmission=.7. Kicks at g=h={g:.8f}: {kick:.8f}; "
          f"homodyne: {homodyne:.8f}; heterodyne: {heterodyne:.8f}.")


if __name__ == "__main__":
    generator = np.random.default_rng(734903)
    pure_pair_checks()
    check_kicks(generator)
    finite_example(generator)
    print("Pure-state Helstrom tests, quadrature averages, randomized full switches, "
          "ordinary Choi local information and sign decisions passed.")
