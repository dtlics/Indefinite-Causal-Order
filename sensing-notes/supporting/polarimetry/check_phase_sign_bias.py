"""Check one-photon phase-bias information, including arbitrary interstage mixing."""

from fractions import Fraction
from math import sqrt

import numpy as np


def pure_density(ket):
    return np.outer(ket, ket.conj())


def quantum_fisher(rho, derivative):
    eigenvalues, basis = np.linalg.eigh(rho)
    matrix = basis.conj().T @ derivative @ basis
    sums = eigenvalues[:, None] + eigenvalues[None, :]
    supported = sums > 1e-12
    return float(np.sum(2 * np.abs(matrix[supported]) ** 2 / sums[supported]))


def switched_state(t, sign_a, sign_b):
    # Survivor and the two distinguishable loss reservoirs are summed incoherently.
    survived = np.array([t**2 * sign_a * sign_b, 0., 0.])
    first_loss = sqrt((1 - t*t) / 2) * np.array([0., 1., t*sign_b])
    second_loss = sqrt((1 - t*t) / 2) * np.array([0., t*sign_a, 1.])
    return sum(pure_density(ket) for ket in (survived, first_loss, second_loss))


def check_switch(t):
    states = {(a, b): switched_state(t, a, b) for a in (-1, 1) for b in (-1, 1)}
    target_information = 4*t*t*(1-t*t)/(1+t*t)
    for shared in (False, True):
        if shared:
            mean = (states[1, 1] + states[-1, -1])/2
            derivative = (states[1, 1] - states[-1, -1])/2
        else:
            mean = sum(states.values())/4
            derivative = sum((a+b)*state/4 for (a, b), state in states.items())
        np.testing.assert_allclose(np.trace(mean), 1.)
        np.testing.assert_allclose(quantum_fisher(mean, derivative), target_information)


def gauge_cost(kraus, derivatives):
    cross = sum(k.conj().T @ dk for k, dk in zip(kraus, derivatives))
    cost = sum(dk.conj().T @ dk for dk in derivatives)
    completeness = sum(k.conj().T @ k for k in kraus)
    np.testing.assert_allclose(completeness, np.eye(completeness.shape[0]), atol=2e-13)
    np.testing.assert_allclose(cross, 0., atol=2e-13)
    return np.linalg.eigvalsh(cost)[-1]


def check_packet_gauges(rng, t):
    eta = t*t
    eye = np.eye(6)
    first_sample = np.diag([1., 1., 0., 0., 0., 0.])
    second_sample = np.diag([0., 1., 1., 0., 0., 0.])
    first_bypass, second_bypass = eye-first_sample, eye-second_sample
    mixing, _ = np.linalg.qr(rng.normal(size=(6,6)) + 1j*rng.normal(size=(6,6)))
    jump = sqrt(1-eta)
    # A flag distinguishes early loss, late loss and survival in the purification.
    paths = [s @ mixing @ f for s, f in (
        (second_bypass, first_bypass), (second_sample, first_bypass),
        (second_bypass, first_sample), (second_sample, first_sample))]
    bypass, late, early, both = paths
    even = bypass + eta*both
    odd = t*(late+early)
    even_loss, odd_loss = jump*late, jump*t*both
    x, y = 2*eta/(1+3*eta), eta/(1+3*eta)
    kraus = [even, odd, even_loss, odd_loss, jump*first_sample]
    derivatives = [(1-x)*odd, x*even, (1-y)*odd_loss, y*even_loss, 0*eye]
    assert gauge_cost(kraus, derivatives) <= eta/(1+3*eta) + 2e-13

    # Fresh signs: compose the two independently gauged calls on each live branch.
    # The inactive second channel after early loss has identically zero derivative.
    x, y = 1/12, t/(1+t)
    active = [(first_bypass, (1-x)*t*first_sample), (t*first_sample, x*first_bypass)]
    later = [(second_bypass, (1-y)*t*second_sample),
             (t*second_sample, y*second_bypass), (jump*second_sample, 0*eye)]
    kraus, derivatives = [jump*first_sample], [0*eye]
    for k1, dk1 in active:
        for k2, dk2 in later:
            kraus.append(k2 @ mixing @ k1)
            derivatives.append(dk2 @ mixing @ k1 + k2 @ mixing @ dk1)
    second_cost = eta/(1+t)**2
    limit = max(x*x+second_cost, eta*(1-x)**2 + eta*second_cost)
    assert gauge_cost(kraus, derivatives) <= limit + 2e-13


def check_two_photons(t):
    eta = t*t
    f = (1+eta)/2
    lost = np.diag([0., 0., f*(1-eta)])
    states = [pure_density(np.array([sqrt(1-f), sign*t*sqrt(f), 0.])) + lost
              for sign in (-1., 1.)]
    minus, plus = states
    joint_minus, joint_plus = np.kron(minus, minus), np.kron(plus, plus)
    shared = quantum_fisher((joint_plus+joint_minus)/2, (joint_plus-joint_minus)/2)
    mean, slope = (plus+minus)/2, (plus-minus)/2
    independent = quantum_fisher(np.kron(mean, mean),
                                 np.kron(mean, slope) + np.kron(slope, mean))
    q1 = 1 - 4*eta*f*(1-f)/(1-(1-eta)*f)
    switch = 4*eta*(1-eta)/(1+eta)
    np.testing.assert_allclose([shared, independent], [1-q1*q1, 2*(1-q1)])
    np.testing.assert_allclose((shared/switch)-1,
        eta*((1-eta)**2+eta**2*(1+eta)**2)/(1+eta**2)**2, atol=2e-12)
    np.testing.assert_allclose([2*f, 2*f*(1-eta)], [1+eta, 1-eta**2])
    assert independent > shared > switch


def main():
    rng = np.random.default_rng(2047)
    for t in (0.1, 0.2, 1/3, 0.48, 0.73, 0.91):
        check_switch(t)
        check_two_photons(t)
        for _ in range(8):
            check_packet_gauges(rng, t)
    eta = Fraction(1, 25)
    first_weight, second_cost = Fraction(1, 12), Fraction(1, 36)
    independent_limit = 4*(first_weight**2 + second_cost)
    assert first_weight**2+second_cost == eta*((1-first_weight)**2+second_cost)
    assert independent_limit == Fraction(5, 36)
    assert (4*eta*(1-eta)/(1+eta))/independent_limit == Fraction(1728, 1625)
    eta = Fraction(1, 9)
    shared_switch = 4*eta*(1-eta)/(1+eta)
    assert shared_switch/(4*eta/(1+3*eta)) == Fraction(16, 15)
    x, y = Fraction(1, 4), Fraction(1, 8)
    one_packet_limit = 4*max(x*x, eta*(1-x)**2+(1-eta)*y*y,
                             eta**2*x*x+eta*(1-eta)*(1-y)**2)
    assert one_packet_limit == Fraction(11, 36)
    print("Verified independent and shared phase-bias bounds, switch readout, and matched dose.")


if __name__ == "__main__":
    main()
