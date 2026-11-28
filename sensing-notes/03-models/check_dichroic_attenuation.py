"""Check the one-photon switch and chronological limits. Requires NumPy."""

import numpy as np


def projector(vector):
    return np.outer(vector, vector.conj())


def trace_distance(first, second):
    return np.abs(np.linalg.eigvalsh(first - second)).sum() / 2


def sample_kraus(eigenvectors, amplitudes):
    """Vacuum transmits freely. Each lost polarization has its own bath record."""
    transmission = np.zeros((3, 3), complex)
    transmission[0, 0] = 1
    transmission[1:, 1:] = eigenvectors @ np.diag(amplitudes) @ eigenvectors.conj().T
    operators = [transmission]
    for column, amplitude in enumerate(amplitudes):
        jump = np.zeros_like(transmission)
        jump[0, 1:] = np.sqrt(1 - abs(amplitude) ** 2) * eigenvectors[:, column].conj()
        operators.append(jump)
    return operators


def switched(operators, state):
    """Basis order is control, sample (vacuum/H/V), reference."""
    result = np.zeros_like(state)
    for first in operators:
        for second in operators:
            route = np.zeros((6, 6), complex)
            route[:3, :3] = second @ first
            route[3:, 3:] = first @ second
            operator = np.kron(route, np.eye(2))
            result += operator @ state @ operator.conj().T
    return result


def serial_with_dephasing(operators, state, visibility):
    survivor = np.kron(np.eye(2), np.kron(operators[0] @ operators[0], np.eye(2)))
    no_loss = survivor @ state @ survivor.conj().T
    loss = np.zeros_like(state)
    for jump in operators[1:]:
        for route in (jump, jump @ operators[0]):
            operator = np.kron(np.eye(2), np.kron(route, np.eye(2)))
            loss += operator @ state @ operator.conj().T
    loss[:6, 6:] *= visibility
    loss[6:, :6] *= visibility
    return no_loss + loss


def ordinary_packets(t):
    eta = t * t
    a, b, d = np.sqrt([(1 + 2 * eta) / (4 * (1 + eta)), .5, 1 / (4 * (1 + eta))])
    survival = np.array([a, t * b, eta * d])
    early = np.sqrt(1 - eta) * np.array([0, 0, d])
    late = np.sqrt(1 - eta) * np.array([0, b, t * d])
    blocks = [projector(vector) for vector in (survival, early, late)]
    return blocks, np.vdot(early, early) + np.vdot(late, late)


def compare_packets(t):
    eta = t**2
    packets, dose = ordinary_packets(t)
    opposite, _ = ordinary_packets(-t)
    d_ord = sum(trace_distance(first, second) for first, second in zip(packets, opposite))
    np.testing.assert_allclose([d_ord, dose], [t*np.sqrt(2/(1+eta)), .75*(1-eta)])
    state_vector = np.zeros(12, complex)
    state_vector[[2, 8]] = 1 / np.sqrt(2)
    state = projector(state_vector)
    outputs = [switched(sample_kraus(np.eye(2), [sign*t, .31j]), state) for sign in [1, -1]]
    d_sw = trace_distance(*outputs)
    np.testing.assert_allclose(d_sw, 2*t*(1-eta))
    np.testing.assert_allclose(np.trace(outputs[0]), 1)
    assert 1-4*eta/(1+t)**2 < eta**2 + (1-eta)**2
    return d_sw, d_ord


def check_density_matrices(rng):
    for _ in range(100):
        angles = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        basis, _ = np.linalg.qr(angles)
        t = rng.uniform(.001, .999)
        phase = rng.uniform(-np.pi, np.pi)
        vector = rng.normal(size=12) + 1j * rng.normal(size=12)
        state = projector(vector / np.linalg.norm(vector))
        visibility = 2*t*np.cos(phase)/(1+t*t)
        spectra = [[1, t*np.exp(1j*phase)], t*np.exp(1j*np.array([phase, -phase]))]
        for spectrum in spectra:
            operators = sample_kraus(basis, spectrum)
            np.testing.assert_allclose(switched(operators, state),
                                       serial_with_dephasing(operators, state, visibility),
                                       atol=2e-14)


def check_ordinary_bound(rng):
    # Generic chronological no-loss branches p,q followed by an arbitrary
    # late sampling projection. Give both lost polarizations to the receiver.
    for _ in range(1000):
        t = rng.uniform(.01, .99)
        eta = t*t
        dimension = 6
        columns, _ = np.linalg.qr(rng.normal(size=(dimension, 2))
                                  + 1j*rng.normal(size=(dimension, 2)))
        fraction = rng.uniform(0, 1)
        p, q = columns[:, 0]*np.sqrt(fraction), columns[:, 1]*np.sqrt(1-fraction)
        cut = rng.integers(1, dimension)
        no_loss, late = [], []
        for sign in [1, -1]:
            after = p + sign*t*q
            surviving = after.copy()
            surviving[:cut] *= sign*t
            no_loss.append(projector(surviving))
            late.append((1-eta)*projector(after[:cut]))
        distance = trace_distance(*no_loss) + trace_distance(*late)
        assert distance <= t*np.sqrt(2/(1+eta)) + 1e-13


def check_fisher(t):
    eta = t*t
    ordinary_p = np.array([1-eta, eta*(1-eta), eta*eta])
    ordinary_d = np.array([-2*t, 2*t*(1-2*eta), 4*t**3])
    signs = np.array([1., -1.])
    switch_p = np.r_[eta*eta, .5*(1-eta)*(1+signs*t)**2]
    switch_d = np.r_[4*t**3, -t*(1+signs*t)**2+(1-eta)*signs*(1+signs*t)]
    expected = 4*(1+eta)/(1-eta)
    np.testing.assert_allclose([sum(ordinary_d**2/ordinary_p), sum(switch_d**2/switch_p)],
                               [expected, expected])


def check_scattering(t):
    eta = t*t
    # Construct two orthogonal scattering columns saturating the overlap cap.
    lost_overlap = min(1., eta/(1-eta))
    through_overlap = -(1-eta)*lost_overlap/eta
    early = np.array([t, 0., np.sqrt(1-eta), 0.])
    late = np.r_[t*np.array([through_overlap, np.sqrt(max(0., 1-through_overlap**2))]),
                 np.sqrt(1-eta)*np.array([lost_overlap, np.sqrt(max(0., 1-lost_overlap**2))])]
    np.testing.assert_allclose([early@late, late@late], [0., 1.], atol=1e-14)
    assert 2*t*(1-eta)*lost_overlap <= t*np.sqrt(2/(1+eta)) + 1e-14


if __name__ == "__main__":
    rng = np.random.default_rng(50367)
    check_density_matrices(rng)
    check_ordinary_bound(rng)
    for t in np.linspace(.01, .99, 99):
        compare_packets(t)
        check_fisher(t)
        check_scattering(t)
    switch_distance, ordinary_distance = compare_packets(.5)
    threshold = min(x.real for x in np.roots([2, -2, -2, 1]) if 0 < x.real < 1)
    print(f"At 25% power, switched success {(1+switch_distance)/2:.9f}, "
          f"optimal ordinary success {(1+ordinary_distance)/2:.9f}.")
    print(f"Power threshold {threshold:.9f}, visibility threshold "
          f"{ordinary_distance/switch_distance:.9f} at 25% power.")
    print("200 reference-entangled channel identities, 1,000 routes and 99 "
          "power/phase/Chernoff/scattering calculations passed.")
