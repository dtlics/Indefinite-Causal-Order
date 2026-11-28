"""Direct numerical-range and normalized-process checks for binary unitary sensing."""

from functools import reduce
from itertools import product
from math import acos, cos, pi, sqrt

import numpy as np


def tensor(*factors):
    return reduce(np.kron, factors)


def hull_distance(points):
    """Euclidean distance from the origin to a polygon of unit-circle points."""
    points = np.unique(np.round(points, 12))
    points = points[np.argsort(np.angle(points))]
    if len(points) == 1:
        return min(1.0, abs(points[0]))
    edges = np.roll(points, -1) - points
    if len(points) > 2 and np.all(np.imag(np.conj(edges) * (-points)) >= -1e-13):
        return 0.0
    t = np.clip(-np.real(points * np.conj(edges)) / abs(edges)**2, 0, 1)
    return min(1.0, min(abs(points + t * edges)))


def trial_spectra(rng):
    count = rng.integers(2, 6)
    spreads = rng.choice([0.05, 0.45, 1.4, 2.8], size=count)
    spectra = [
        np.exp(1j * (rng.uniform(-pi, pi) + width * rng.uniform(-1, 1, rng.integers(2, 6))))
        for width in spreads
    ]
    angles = [acos(hull_distance(values)) for values in spectra]
    total = np.array([np.prod(corner) for corner in product(*spectra)])
    minimum = hull_distance(total)
    assert abs(minimum - cos(min(pi / 2, sum(angles)))) < 2e-9
    return minimum


def unitary(rng):
    matrix = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    q, r = np.linalg.qr(matrix)
    return q @ np.diag(np.diag(r) / abs(np.diag(r)))


def check_process(rng, w, root_w):
    """Test the Oreshkov–Costa–Brukner process, using input/output slot ordering."""
    families = []
    for _ in range(2):
        minus, basis = unitary(rng), unitary(rng)
        width = rng.uniform(0.02, 1.2)
        phase = np.diag(np.exp(1j * np.array([-width, width])))
        plus = minus @ basis @ phase @ basis.conj().T
        families.append((minus, plus, width))
    # Vectorization groups input index first, then output index.
    vectors = [[u.T.flatten() for u in pair[:2]] for pair in families]
    hybrids = []
    for a, b in [(0, 0), (1, 0), (1, 1)]:
        vec = root_w @ tensor(vectors[0][a], vectors[1][b])
        assert abs(np.vdot(vec, vec) - 1) < 2e-12
        hybrids.append(vec)
    for index in range(2):
        assert abs(np.vdot(hybrids[index], hybrids[index + 1])) >= cos(families[index][2]) - 1e-12
        rest = vectors[1 - index][0]
        embed = np.kron(np.eye(4), rest[:, None]) if index == 0 else np.kron(rest[:, None], np.eye(4))
        wi = embed.conj().T @ w @ embed
        rho_t = np.trace(wi.reshape(2, 2, 2, 2), axis1=1, axis2=3) / 2
        assert np.allclose(wi, np.kron(rho_t, np.eye(2)), rtol=0, atol=1e-12)
        assert abs(np.trace(rho_t) - 1) < 1e-12 and np.min(np.linalg.eigvalsh(rho_t)) > -1e-12
    endpoint = abs(np.vdot(hybrids[0], hybrids[-1]))
    parallel = cos(min(pi / 2, sum(pair[2] for pair in families)))
    assert endpoint >= parallel - 1e-12
    prior = rng.uniform(0.03, 0.97)
    difference = (prior * np.outer(hybrids[0], hybrids[0].conj())
                  - (1 - prior) * np.outer(hybrids[-1], hybrids[-1].conj()))
    expected = sqrt(1 - 4 * prior * (1 - prior) * endpoint**2)
    assert abs(sum(abs(np.linalg.eigvalsh(difference))) - expected) < 1e-12


def main():
    rng = np.random.default_rng(492227)
    distances = [trial_spectra(rng) for _ in range(200)]
    perfect = sum(value < 1e-10 for value in distances)
    assert 0 < perfect < len(distances)
    print(f"Tensor-product hulls: {len(distances)} trials, {perfect} perfectly discriminable")
    identity = np.eye(2)
    x, z = np.array([[0, 1], [1, 0]]), np.diag([1, -1])
    w = (np.eye(16) + (tensor(identity, z, z, identity) + tensor(z, identity, x, z)) / sqrt(2)) / 4
    eigs, vectors = np.linalg.eigh(w)
    assert min(eigs) > -1e-12
    root = (vectors * np.sqrt(np.maximum(eigs, 0))) @ vectors.conj().T
    for _ in range(50):
        check_process(rng, w, root)
    print("OCB process: 50 hybrid tests and 100 induced one-slot normalizers verified")
    for prior in (0.5, 0.8):
        probability = (1 + sqrt(1 - 4 * prior * (1 - prior) * cos(0.6)**2)) / 2
        print(f"Total angle 0.6, prior {prior:.1f}, optimal success {probability:.9f}")


if __name__ == "__main__":
    main()
