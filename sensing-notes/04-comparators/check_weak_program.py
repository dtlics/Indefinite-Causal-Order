"""Check the binary Weyl simulator, including the full d=4 Choi matrices."""

from itertools import product
from math import comb, sqrt

import numpy as np


def overlap(d):
    return 1 / sqrt((1 - 2 / (d * (d - 2))) ** -2 + (2 / ((d - 2) ** 2 - 2)) ** 2)


def parameters(d, s, t):
    r = d / (4 * (d + s + t))
    p = d * (d + s + t) / 4 - 2 * r
    a = -2 * s * t * r
    n = d * (d + s) / 2
    w = (d + s) / (2 * (d + 2 * s))
    return r, p, a, n / (n - 2 * w)


def scalar_check():
    for d in range(4, 1025, 4):
        f = overlap(d)
        for s in (-1, 1):
            excess = 0
            for t in (-1, 1):
                r, p, a, factor = parameters(d, s, t)
                assert abs(f * complex(factor, a / p)) <= 1 + 1e-12
                excess += p * (factor - 1) - 2 * r
            assert abs(excess) < 3e-10


def trace_output(x, d):
    return np.trace(x.reshape(d**3, d, d**3, d), axis1=1, axis2=3)


def dense_check(d=4):
    n = d**4
    eye = np.eye(d)
    identity = np.eye(n)
    si = identity.reshape((d,) * 4 + (n,)).swapaxes(0, 2).reshape(n, n)
    so = identity.reshape((d,) * 4 + (n,)).swapaxes(1, 3).reshape(n, n)
    basis = [np.outer(eye[i], eye[j]) for i in range(d) for j in range(d) if i != j]
    for i in range(1, d):
        diagonal = np.zeros(d)
        diagonal[:i] = 1
        diagonal[i] = -i
        basis.append(np.diag(diagonal) / sqrt(i * (i + 1)))

    def link(t):
        return np.einsum('bc,da->abcd', eye, t).reshape(-1)

    base = np.column_stack([link(t) for t in basis])
    u = np.zeros_like(base)
    v = np.zeros_like(base)
    high = np.zeros((n, n))
    cross_high = np.zeros((n, n), dtype=complex)
    f = overlap(d)
    for s, t in product((-1, 1), repeat=2):
        parity = (identity + s * si) @ (identity + t * so) / 4
        embedding = (2 / sqrt(d + s + t)) * (parity @ base)
        np.testing.assert_allclose(embedding.T @ embedding, np.eye(d**2 - 1), atol=1e-12)
        proj = parity - embedding @ embedding.T
        if s == t:
            scalar = parity @ link(eye)
            proj -= np.outer(scalar, scalar) / np.dot(scalar, scalar)
        rank = round(np.trace(proj))
        np.testing.assert_allclose(proj @ proj, proj, atol=1e-12)
        r, p, a, factor = parameters(d, s, t)
        u += sqrt(r) * embedding
        v += s * t * sqrt(r) * embedding
        high += (p / rank) * proj
        cross_high += f * complex(p * factor, a) * proj / rank

    vp = (u + 1j * v) / sqrt(d**2 - 1)
    vm = (u - 1j * v) / sqrt(d**2 - 1)
    wp, wm = high + vp @ vp.conj().T, high + vm @ vm.conj().T
    x = cross_high + f * vp @ vm.conj().T
    block = np.block([[wp, x], [x.conj().T, wm]])
    bell = eye.reshape(-1) / sqrt(d)
    w1 = d * (np.eye(d**2) - np.outer(bell, bell)) / (d**2 - 1)
    marginal = np.kron(w1, eye)
    for matrix, multiplier in [(wp, 1), (wm, 1), (x, f)]:
        np.testing.assert_allclose(trace_output(matrix, d), multiplier * marginal, atol=5e-14)
    q = (1 - f) / 2
    programs = np.array([[sqrt(1 - q), sqrt(1 - q)], [sqrt(q), -sqrt(q)]])
    dual = np.kron(np.linalg.inv(programs), identity)
    simulator = dual.conj().T @ block @ dual
    min_eigenvalue = np.linalg.eigvalsh(simulator)[0]
    assert min_eigenvalue > -2e-13
    for i, j in product(range(2), repeat=2):
        component = simulator[i*n:(i+1)*n, j*n:(j+1)*n]
        np.testing.assert_allclose(trace_output(component, d), (i == j) * marginal, atol=5e-14)
    for i, expected in enumerate((wp, wm)):
        program = np.kron(programs[:, [i]], identity)
        np.testing.assert_allclose(program.T @ simulator @ program, expected, atol=5e-14)
    return min_eigenvalue


def parity_information(h, q):
    return 2 * (q * (1 - q)) ** h * sum(
        comb(h, j) / ((1 - q) ** (h - j) * q**j + (1 - q) ** j * q ** (h - j))
        for j in range(h + 1)
    )


def walsh_check():
    n = 5
    q = (1 - overlap(12)) / 2
    weights = {3: 1.2, 6: -0.7, 11: 0.5, 31: 0.25}
    diag = np.array([(1 - q) ** (n - a.bit_count()) * q ** a.bit_count() for a in range(2**n)])
    derivative = np.zeros((2**n, 2**n))
    for sign in range(2**n):
        feature = sum(w * (-1) ** ((s & sign).bit_count()) for s, w in weights.items())
        psi = np.sqrt(diag) * [(-1) ** ((a & sign).bit_count()) for a in range(2**n)]
        derivative += feature * np.outer(psi, psi) / 2**n
    exact = np.sum(2 * np.abs(derivative) ** 2 / (diag[:, None] + diag[None, :]))
    predicted = sum(w**2 * parity_information(s.bit_count(), q) for s, w in weights.items())
    np.testing.assert_allclose(exact, predicted, atol=2e-14)
    return exact


if __name__ == '__main__':
    scalar_check()
    print('Scalar positivity and marginal weights verified for d=4,8,...,1024.')
    print(f'd=4 full simulator minimum eigenvalue {dense_check():.2e}')
    print(f'Five-spin nonuniform signed Walsh score QFI {walsh_check():.12f}')
    for d in (4, 8, 16, 32, 64):
        q = (1 - overlap(d)) / 2
        print(f'd={d:2d}  q={q:.9f}  d^2*q={d*d*q:.5f}  I4={parity_information(4, q):.9g}')
