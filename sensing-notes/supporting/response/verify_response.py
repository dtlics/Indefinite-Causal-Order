"""Directly compare signed chronological and switched pulse statistics."""
from itertools import product
import numpy as np


def random_involution(d, rng):
    v = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    u, _ = np.linalg.qr(v)
    return (u * np.tile([1.0, -1.0], d // 2)) @ u.conj().T


def pulse(generator, angle):
    return np.cos(angle)*np.eye(len(generator)) - 1j*np.sin(angle)*generator


def expectation(state, operator):
    return np.trace(state @ operator)


def chronological(state, generators, couplings, meter, h):
    value = 0.0
    for signs in product([-1, 1], repeat=len(generators)):
        evolved = state.copy()
        for s, x, g in zip(signs, generators, couplings):
            a = pulse(x, s*g)
            evolved = a @ evolved @ a.conj().T
        # An on/off Ramsey ancilla gives -Im Tr[rho exp(-i h Y)].
        value -= np.prod(signs) * expectation(evolved, pulse(meter, h)).imag
    return value / (2 ** len(generators))


def nested(state, generators, couplings, meter, h):
    obs = meter
    for x, g in reversed(list(zip(generators, couplings))):
        obs = 1j * np.sin(g)*np.cos(g)*(x @ obs - obs @ x)
    return (np.sin(h)*expectation(state, obs)).real


def switched(state, x, g, y, h):
    value = 0.0
    for s, r in product([-1, 1], repeat=2):
        a, b = pulse(x, s*g), pulse(y, r*h)
        value += s*r*expectation(state, a.conj().T @ b.conj().T @ a @ b).imag
    return value / 4


def main():
    rng = np.random.default_rng(9021133)
    max_nested = max_garbling = max_signed = 0.0
    for dim in [2, 4, 8]:
        for _ in range(20):
            z = rng.normal(size=(dim, dim)) + 1j*rng.normal(size=(dim, dim))
            state = z @ z.conj().T
            state /= np.trace(state)
            generators = [random_involution(dim, rng) for _ in range(4)]
            couplings = rng.uniform(-1.4, 1.4, 4)
            h = rng.uniform(-1,1)
            for k in [1,2,3]:
                ordinary = chronological(state, generators[:k], couplings[:k],
                                         generators[k], h)
                exact = nested(state, generators[:k], couplings[:k], generators[k], h)
                max_nested = max(max_nested, abs(ordinary-exact))
            ordinary = chronological(state, generators[:1], couplings[:1], generators[1], h)
            actual = switched(state, generators[0], couplings[0], generators[1], h)
            max_garbling = max(max_garbling, abs(np.cos(h)*ordinary-actual))
            both_signs = chronological(state, generators[:1], couplings[:1], generators[1], 2*h)
            max_signed = max(max_signed, abs(0.5*both_signs-actual))
    print("Maximum error for order 1-3 signed pulse sequences", max_nested)
    print("Maximum error for the on/off Ramsey garbling", max_garbling)
    print("Maximum error for the sign-controlled Ramsey garbling", max_signed)
    assert max(max_nested, max_garbling, max_signed) < 1e-12


if __name__ == "__main__":
    main()
