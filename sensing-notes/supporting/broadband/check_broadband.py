"""Reproduce the finite tests and check the correlation converse on CPTP memory channels."""
from fractions import Fraction
from itertools import product
from math import cos, exp, pi, sin, sqrt

import numpy as np


def tester_cap(d):
    z = 6 / d + 11 / d**2 + 6 / d**3
    return 4 / d + 4 * z / (1 - z)


def three_samples():
    v, rho = Fraction(9, 10), Fraction(4, 5)
    by_hypothesis = []
    for corr in [Fraction(0), rho]:
        event = Fraction(0)
        for signs, errors in product(product((-1, 1), repeat=3), repeat=2):
            p = Fraction(1, 2)
            for j in [1, 2]:
                p *= (1 + signs[j] * signs[j - 1] * corr) / 2
            for value in errors:
                p *= (1 + value * v) / 2
            y = [x * e for x, e in zip(signs, errors)]
            if y[0] == y[1] == y[2]:
                event += p
        by_hypothesis.append(event)
    success = (1 - by_hypothesis[0], by_hypothesis[1])
    assert success == (Fraction(3, 4), (1 + v**2 * (2 * rho + rho**2)) / 4)
    q = tester_cap(64)
    ordered = .5 + q*q*float(2*rho+rho*rho)/4
    print("Three chips", success, "ordered equal-prior upper", ordered)
    assert ordered < .635 and min(success) > Fraction(7, 10)


def off_grid():
    d, T, a, v, corr = 8192, 16000, .5, .8, .9
    n = T // 2
    minimum = v*v*a*a*corr/2 * (.5 - 1/(n*sin(pi/3)))
    threshold = .018
    error = max(exp(-n*threshold**2/2), exp(-n*(minimum-threshold)**2/2))
    q = tester_cap(d)
    ordered = .5 + .25*q*q*a*a*corr/(1 - corr)*(T/2 + 1/(2*sin(pi/6)))
    print(f"Off-grid: lower product mean={minimum:.12f}; switch success>={1-error:.12f}; ordinary success<={ordered:.12f}")
    assert 1-error > .7259 and ordered < .552665
    for omega in [pi/6, .72091, pi/3]:
        for phase in [0, .31002, 1.9812]:
            t = 2*np.arange(1, n+1)
            mean = v*v*a*a*corr*np.mean(np.cos(omega*(t-1)+phase)*np.cos(omega*t+phase))
            assert mean >= minimum - 1e-12


def random_matrix(rng, n):
    a = rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))
    return np.linalg.qr(a)[0]


def propagate(state, matrices, step, value, cap):
    u0, up, um = matrices[step]
    return ((1-cap)*(u0 @ state @ u0.conj().T)
            + cap*(1+value)/2*(up @ state @ up.conj().T)
            + cap*(1-value)/2*(um @ state @ um.conj().T))


def generic_memory_check():
    rng = np.random.default_rng(78215)
    n, T, cap, a, corr = 3, 6, .21, .83, .67
    amplitudes = [a*cos(.46*t+.31) for t in range(T)]
    base = np.diag([1., 0., 0.])
    matrices = [[random_matrix(rng,n) for _ in range(3)] for _ in range(T)]
    averaged = np.zeros((n,n), dtype=complex)
    for sign_tuple in product((-1,1), repeat=T):
        state = base
        probability = .5
        for t, (sgn, amplitude) in enumerate(zip(sign_tuple,amplitudes)):
            if t:
                probability *= (1 + corr*sgn*sign_tuple[t-1])/2
            state = propagate(state, matrices, t, sgn*amplitude, cap)
        averaged += probability*state
    null = base
    marg, signed = base, np.zeros_like(base)
    for t, amp in enumerate(amplitudes):
        null = propagate(null, matrices, t, 0, cap)
        mean = propagate(marg, matrices, t, 0, cap)
        transported = propagate(signed, matrices, t, 0, cap)
        contrast_memory = (propagate(signed, matrices,t,1,cap)-propagate(signed, matrices,t,-1,cap))/2
        contrast_state = (propagate(marg, matrices,t,1,cap)-propagate(marg, matrices,t,-1,cap))/2
        marg, signed = mean + amp*corr*contrast_memory, corr*transported + amp*contrast_state
    np.testing.assert_allclose(averaged, marg, atol=1e-13)
    distance = np.abs(np.linalg.eigvalsh(averaged-null)).sum()/2
    bound = cap**2/2*sum(abs(amplitudes[i]*amplitudes[t])*corr**(t-i) for t in range(T) for i in range(t))
    assert distance <= bound + 1e-13
    print(f"Check with random memory channels: path sum / recursion residual={np.linalg.norm(averaged-marg):.3g}, distance={distance:.8f}, bound={bound:.8f}")


def spectral_moments():
    for a, omega, corr, vis in [(.5,.66,.9,.8),(.733,2.611,.714,.701)]:
        c = lambda h: .5*(vis*a)**2*corr**h*cos(h*omega)
        h1, h2 = c(1)*c(3)-c(2)**2, c(2)*c(4)-c(3)**2
        np.testing.assert_allclose(h2/h1, corr**2)
        sol = np.linalg.solve([[c(2),c(1)],[c(3),c(2)]],[c(3),c(4)])
        np.testing.assert_allclose(sol, [2*corr*cos(omega), -corr**2])
    print("Second-order recurrence and linewidth reconstruction checked.")


if __name__ == "__main__":
    three_samples()
    off_grid()
    generic_memory_check()
    spectral_moments()

