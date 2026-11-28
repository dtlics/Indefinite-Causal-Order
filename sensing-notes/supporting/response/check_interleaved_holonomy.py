"""Two overlapping packets, multi-phase coefficient identities, and Bell recovery. Requires NumPy."""

import itertools
import math

import numpy as np


def adjoint(matrices):
    return np.swapaxes(matrices.conj(), -2, -1)


def weyl_design(dimension):
    shift = np.roll(np.eye(dimension), 1, axis=0)
    phase = np.diag(np.exp(2j * np.pi * np.arange(dimension) / dimension))
    return np.stack([
        np.linalg.matrix_power(shift, a) @ np.linalg.matrix_power(phase, b)
        for a, b in itertools.product(range(dimension), repeat=2)
    ])


def random_unitaries(count, rng):
    unitaries = []
    for _ in range(count):
        matrix = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
        unitaries.append(np.linalg.qr(matrix)[0])
    return unitaries


def check_interleaved():
    """Use one common unknown-input target through both packets, with alternating site contacts."""
    design = weyl_design(2)
    assignments = np.array(list(itertools.product(range(4), repeat=6)))
    w1, y1, q1, w2, y2, q2 = (design[assignments[:, index]] for index in range(6))
    packets = [(w1, y1, q1), (w2, y2, q2)]
    # Events (window 0 early or 1 late, packet, site). Both sites of both packets can interleave.
    events = [(0, 0, 0), (0, 1, 0), (0, 0, 1), (0, 1, 1),
              (1, 1, 0), (1, 0, 0), (1, 1, 1), (1, 0, 1)]
    known_gates = random_unitaries(8, np.random.default_rng(1638))
    words = {}
    routes = list(itertools.product(range(2), repeat=2))
    for route in routes:
        word = np.broadcast_to(np.eye(2, dtype=complex), w1.shape)
        for (window, index, site), control in zip(events, known_gates):
            w, y, q = packets[index]
            if route[index] == window:
                if window == 0:
                    contact = w @ y if site == 0 else adjoint(y)
                else:
                    contact = q if site == 0 else w @ adjoint(q)
                word = contact @ word
            word = control @ word
        words[route] = word.reshape((4,) * 6 + (2, 2)) / 2

    def flatten(parts):
        return np.stack(parts, axis=-3).reshape(len(assignments), 8, 2) / np.sqrt(len(assignments))

    coefficients = {}
    for bits in routes:
        parts = []
        for route in routes:
            term = words[route]
            for index in range(2):
                if route[index] == 1:
                    if bits[index] == 1:
                        term = np.zeros_like(term)
                else:
                    # The rare early-arm part is its constant-in-Y projection.
                    averaged = term.mean(axis=3 * index + 1, keepdims=True)
                    averaged = np.broadcast_to(averaged, term.shape)
                    term = averaged if bits[index] == 1 else term - averaged
            parts.append(term)
        coefficients[bits] = flatten(parts)

    gram = {}
    for a, b in itertools.product(routes, repeat=2):
        ka = coefficients[a].reshape(-1, 2)
        kb = coefficients[b].reshape(-1, 2)
        gram[a, b] = ka.conj().T @ kb
    for difference in itertools.product((-1, 0, 1), repeat=2):
        terms = [value for (a, b), value in gram.items()
                 if tuple(bj - aj for aj, bj in zip(a, b)) == difference]
        expected = np.eye(2) if difference == (0, 0) else np.zeros((2, 2))
        np.testing.assert_allclose(sum(terms), expected, atol=3e-14)

    # Compare the original random central-sign evolution with the purified polynomial.
    means = (-0.43, 0.61)
    signal_state = np.array([1, 1j]) / np.sqrt(2)
    observed = np.zeros((8, 8), complex)
    model = np.zeros_like(observed)
    for signs in itertools.product((-1, 1), repeat=2):
        probability = math.prod((1 + signs[j] * means[j]) / 2 for j in range(2))
        raw = flatten([words[route] * math.prod(signs[j] ** route[j] for j in range(2))
                       for route in routes]) @ signal_state
        estimate = sum(math.prod(signs[k] ** bits[k] for k in range(2)) * term
                       for bits, term in coefficients.items()) @ signal_state
        observed += probability * raw.T @ raw.conj()
        model += probability * estimate.T @ estimate.conj()
    np.testing.assert_allclose(observed, model, atol=4e-14)

    def local_vectors(mean):
        root = math.sqrt(1 - mean * mean)
        return np.array([[1, 0], [mean, root]]), np.array([[0, 0], [1, -mean / root]])

    tags = [local_vectors(mean) for mean in means]
    derivative_gram = np.zeros((2, 2, 2, 2), complex)
    for i, j in itertools.product(range(2), repeat=2):
        for (a, b), value in gram.items():
            factor = 1.0
            for k in range(2):
                left = tags[k][int(k == i)][a[k]]
                right = tags[k][int(k == j)][b[k]]
                factor *= np.vdot(left, right)
            derivative_gram[i, j] += factor * value
    np.testing.assert_allclose(derivative_gram[0, 1], 0, atol=2e-15)
    np.testing.assert_allclose(derivative_gram[1, 0], 0, atol=2e-15)
    for i, mean in enumerate(means):
        largest = np.max(np.linalg.eigvalsh(derivative_gram[i, i]))
        assert 1e-5 < largest <= 1 / (4 * (1 - mean**2)) + 2e-14


def check_bell_return():
    for dimension in (2, 3, 5):
        unitary = weyl_design(dimension)
        spectrum = np.exp(1j * np.linspace(-0.8, 1.77, dimension))
        h = np.diag(spectrum)
        early = np.trace(unitary, axis1=1, axis2=2) / dimension
        late = np.trace(adjoint(h) @ unitary, axis1=1, axis2=2) / dimension
        for amplitude in (early, late):
            np.testing.assert_allclose(np.vdot(amplitude, amplitude).real / len(amplitude),
                                       1 / dimension**2, atol=2e-15)
        cross = np.mean(early * late.conj())
        np.testing.assert_allclose(cross, spectrum.mean() / dimension**2, atol=2e-15)


def main():
    check_interleaved()
    check_bell_return()
    dimension, confidence = 16, 0.95
    w1 = math.sqrt(3) / 2
    angle = 2 * math.asin(w1)
    interleaved = dimension**2 * (math.asin(2 * confidence - 1) / angle) ** 2
    overlap = 1 - 2 * w1**2
    target_overlap = math.sqrt(1 - (2 * confidence - 1)**2)
    serial = math.log((1 + target_overlap) / 2) / math.log1p(-(1 - overlap) / (2 * dimension**2))
    assert (math.ceil(interleaved), math.ceil(serial)) == (74, 113)
    print(f"95% required packets: interleaved >= {math.ceil(interleaved)}, "
          f"completed sequentially >= {math.ceil(serial)}")
    print("Two interleaved packet Fourier normalization, output states, cross-Fisher terms, "
          "and Bell-return probabilities passed.")


if __name__ == "__main__":
    main()
