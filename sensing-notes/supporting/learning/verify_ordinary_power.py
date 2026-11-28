"""Verify the causal Bell routing and the single-excitation Walsh measurement.

Run with Python 3.10+ and NumPy. Tiny periods use a full product density matrix.
"""

import numpy as np


def random_unitary(d, generator):
    gaussian = generator.normal(size=(d, d)) + 1j * generator.normal(size=(d, d))
    q, r = np.linalg.qr(gaussian)
    phases = np.diag(r)
    return q * (phases / np.abs(phases))


def try_packet(d, load, sign, generator):
    """Contract the actual three-qudit arrays in laboratory order A then B."""
    bell = np.eye(d) / np.sqrt(d)
    clock = np.diag(np.exp(2j * np.pi * np.arange(d) / d))
    shift = np.roll(np.eye(d), 1, axis=0)
    u = random_unitary(d, generator)
    a = u @ clock @ u.conj().T
    b = u @ np.linalg.matrix_power(shift, sign * (d // 4)) @ u.conj().T
    target = generator.normal(size=d) + 1j * generator.normal(size=d)
    target /= np.linalg.norm(target)
    # State tensor order is S, P, Q throughout.
    initial = np.einsum("s,pq->spq", target, bell)
    bra = bell.conj()

    def on_target(unitary, array):
        return np.einsum("as,spq->apq", unitary, array)

    direct = on_target(b, on_target(a, initial))
    direct = np.einsum("pq,spq->s", bra, direct)
    reversed_branch = np.swapaxes(initial, 0, 2)
    reversed_branch = on_target(a, reversed_branch)
    reversed_branch = np.swapaxes(reversed_branch, 0, 2)
    reversed_branch = on_target(b, reversed_branch)
    reversed_branch = np.swapaxes(reversed_branch, 0, 2)
    reversed_branch = np.einsum("pq,spq->s", bra, reversed_branch)
    np.testing.assert_allclose(direct, b @ a @ target, atol=2e-13)
    np.testing.assert_allclose(reversed_branch, 1j * sign * direct / d, atol=2e-13)
    # Apply S-dagger to remove i and trace out the common target.
    amplitudes = np.vstack((np.sqrt(1 - load) * direct,
                            -1j * np.sqrt(load) * reversed_branch))
    herald = amplitudes @ amplitudes.conj().T
    expected_success = 1 - load + load / d**2
    np.testing.assert_allclose(herald.trace(), expected_success, atol=2e-13)
    herald[0, 0] += 1 - herald.trace()
    return herald


def walsh_signs(length):
    return np.array([[1 - 2 * ((i & j).bit_count() % 2) for j in range(length)]
                     for i in range(length)])


def full_check(length, d, load, means, generator):
    tau = load / d**2
    c = np.sqrt(load * (1 - load)) / d
    h = (1 - load) / (1 - tau)
    basis = walsh_signs(length)
    actual = np.ones((1, 1), dtype=complex)
    for mu in means:
        # The two microscopic Haar frames can be sampled separately.
        positive = try_packet(d, load, +1, generator)
        negative = try_packet(d, load, -1, generator)
        local = (1 + mu) / 2 * positive + (1 - mu) / 2 * negative
        np.testing.assert_allclose(local, [[1-tau, c*mu], [c*mu, tau]], atol=2e-13)
        actual = np.kron(actual, local)
    positions = [1 << (length - 1 - t) for t in range(length)]
    single = actual[np.ix_(positions, positions)]
    probability = np.trace(single).real
    expected_probability = length * tau * (1 - tau)**(length - 1)
    np.testing.assert_allclose(probability, expected_probability, atol=2e-13)
    single /= probability
    mapped = np.diag(basis @ single @ basis.T).real / length
    predicted = h * (basis @ means / length)**2 + (1 - h * np.mean(means**2)) / length
    np.testing.assert_allclose(mapped, predicted, atol=3e-13)
    return np.max(np.abs(mapped - predicted))


def threshold_test(length, d, generator):
    load = min(0.5, d**2 / (2 * length))
    tau = load / d**2
    p1 = length * tau * (1 - tau)**(length-1)
    assert p1 >= min(1, length / d**2) / 4
    h = (1-load)/(1-tau)
    a = 0.35
    power = np.zeros(length)
    power[[1, length//2]] = [0.4**2, a**2]
    distribution = h * power + (1 - h * power.sum()) / length
    counts = generator.multinomial(5000, distribution)
    support = np.flatnonzero(counts / counts.sum() - counts.min() / counts.sum() > h*a*a/2)
    np.testing.assert_array_equal(support, [1, length//2])
    print(f"  d={d}, M={length}, load={load:.5f}, retention={p1:.5f}, support={support}")


if __name__ == "__main__":
    rng = np.random.default_rng(27155)
    max_error = 0
    for d in (4, 8, 12):
        for load in (0.125, 0.5, 0.8):
            for length in (4, 8):
                means = rng.uniform(-1, 1, size=length)
                max_error = max(max_error, full_check(length, d, load, means, rng))
    print(f"Max error in 18 full density-matrix checks: {max_error:.3g}")
    threshold_test(32, 16, rng)
    threshold_test(1024, 4, rng)
