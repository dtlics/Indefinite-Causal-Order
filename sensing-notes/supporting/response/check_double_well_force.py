"""Check the two finite force decisions against explicit qubit density matrices."""

from math import asin, cos, hypot, pi, sin, sqrt

import numpy as np


identity = np.eye(2)
x = np.array([[0, 1], [1, 0]])
y = np.array([[0, -1j], [1j, 0]])
z = np.diag([1, -1])
plus = np.ones((2, 2)) / 2
joint_readout = np.kron(y, y)
controlled_z = np.diag([1, 1, 1, -1])


def force_pulse(j, f):
    radius = hypot(j, f)
    sinc = sin(radius) / radius if radius else 1.0
    return cos(radius) * identity - 1j * sinc * (j * x + f * z)


def switched_unitary(j, f):
    a, b = force_pulse(j, f), force_pulse(-j, f)
    chronological = b @ a
    zero = np.zeros((2, 2))
    switched = np.block([[chronological, zero], [zero, a @ b]])
    ordinary = controlled_z @ np.kron(identity, chronological) @ controlled_z
    assert np.allclose(switched, ordinary, atol=1e-13, rtol=0)
    return switched


def trace_distance(rho, sigma):
    return np.abs(np.linalg.eigvalsh(rho - sigma)).sum() / 2


def check(j, f):
    radius = hypot(j, f)
    a, b = np.array([j, f]) * sin(radius) / radius
    d_sw = 4 * abs(a * b * (1 - 2 * b * b))
    d_ord = 2 * abs(b) * sqrt(1 - b * b)
    signed = []
    for force in [f, -f]:
        unitary = switched_unitary(j, force)
        initial = np.kron(plus, identity / 2)
        signed.append(unitary @ initial @ unitary.conj().T)
    assert abs(trace_distance(*signed) - d_sw) < 1e-12
    for mx, my, mz in [(0, 0, 0), (-0.24, 0.36, 0.8), (1, 0, 0)]:
        state = (identity + mx * x + my * y + mz * z) / 2
        means = []
        for force in [f, -f]:
            unitary = switched_unitary(j, force)
            output = unitary @ np.kron(plus, state) @ unitary.conj().T
            means.append(np.trace(joint_readout @ output).real)
        assert abs(abs(means[0] - means[1]) / 2 - d_sw) < 1e-12
    for first_j in [j, -j]:
        relative = force_pulse(first_j, f).conj().T @ force_pulse(first_j, -f)
        midpoint = np.trace(relative).real / 2
        assert abs(sqrt(max(0, 1 - midpoint**2)) - d_ord) < 1e-12
    return d_sw, d_ord


def main():
    for j in np.linspace(0.1, 3, 13):
        for f in np.linspace(0.01, 1, 17):
            check(j, f)
    j, f = pi / 2, 0.1
    d_sw, d_ord = check(j, f)
    print(f"weak p_switch={(1+d_sw)/2:.9f}, p_ordinary={(1+d_ord)/2:.9f}")
    print(f"weak tracial visibility threshold={d_ord/d_sw:.9f}")
    d_sw, d_ord = check(pi / 2 * cos(pi / 8), pi / 2 * sin(pi / 8))
    assert np.isclose(d_sw, 1) and np.isclose(d_ord, sqrt(0.5))
    print(f"retuned p_switch={(1+d_sw)/2:.9f}, p_ordinary={(1+d_ord)/2:.9f}")
    for theta in [0.03, 0.2, pi / 4]:
        j, f = pi / 2 * cos(theta / 2), pi / 2 * sin(theta / 2)
        d_sw, d_ord = check(j, f)
        assert abs(d_sw - sin(2 * theta)) < 1e-12
        for polarization in [0, 0.1, 0.5, 0.99]:
            assert sin(theta + asin(polarization * d_ord)) < d_sw


if __name__ == "__main__":
    main()
