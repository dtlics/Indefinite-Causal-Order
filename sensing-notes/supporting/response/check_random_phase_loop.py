"""Random-phase Wilson doublets. Requires NumPy, no external data."""

import itertools
import math

import numpy as np


def bessel_j0(value):
    term = result = 1.0
    for index in range(1, 30):
        term *= -(value / (2 * index)) ** 2
        result += term
    return result


def covariance(amplitude, advance):
    return 0.5 * (bessel_j0(2 * amplitude * math.sin(advance / 2))
                  - bessel_j0(2 * amplitude * math.cos(advance / 2)))


def majority_error(count, p_wrong):
    assert count % 2 == 1
    first = count // 2 + 1
    term = math.exp(math.lgamma(count + 1) - math.lgamma(first + 1)
                    - math.lgamma(count - first + 1) + first * math.log(p_wrong)
                    + (count - first) * math.log1p(-p_wrong))
    total = term
    for index in range(first, count):
        term *= (count - index) * p_wrong / ((index + 1) * (1 - p_wrong))
        total += term
    return total


def weyl_design(dim):
    shift = np.roll(np.eye(dim), 1, axis=0)
    phase = np.diag(np.exp(2j * np.pi * np.arange(dim) / dim))
    return [np.linalg.matrix_power(shift, a) @ np.linalg.matrix_power(phase, b)
            for a, b in itertools.product(range(dim), repeat=2)]


def delay_comb_check(dim):
    design = weyl_design(dim)
    vectors = []
    for w in design:
        amplitude = np.mean([np.einsum("ui,vk->uivk", w @ y, y.conj().T)
                             for y in design], axis=0)
        inverse = np.mean([np.einsum("ui,vk->uivk", q.conj().T, q @ w.conj().T)
                           for q in design], axis=0)
        np.testing.assert_allclose(amplitude, np.einsum("uk,iv->uivk", w, np.eye(dim)) / dim,
                                   atol=2e-14)
        np.testing.assert_allclose(inverse, np.einsum("uk,iv->uivk", w.conj().T, np.eye(dim)) / dim,
                                   atol=2e-14)
        vectors.append(amplitude.ravel())
    rare_choi = np.einsum("mi,mj->ij", vectors, np.conj(vectors)) / len(design)
    # The replacement sends half of a maximally mixed carrier through the circuit at A,
    # discards the B input, and returns the initial A input at B.
    identity = np.eye(dim)
    delay = np.einsum("uU,kK,iv,IV->uivkUIVK", identity, identity, identity, identity) / dim
    np.testing.assert_allclose(rare_choi * dim**2, delay.reshape(rare_choi.shape), atol=2e-14)


def haar_sample(dim, rng):
    sample = rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))
    q, r = np.linalg.qr(sample)
    return q * (np.diag(r) / abs(np.diag(r)))


def pulse_histories(dim, rng):
    x, y, z, h = (haar_sample(dim, rng) for _ in range(4))
    data = np.eye(dim) / np.sqrt(dim)      # site carrier and retained reference
    program = x / np.sqrt(dim)             # X applied to half the stored Bell pair
    bell = np.eye(dim) / np.sqrt(dim)
    early = np.einsum("ip,st,ps->it", program, y.conj().T @ data, bell)
    late = (z @ h @ x.conj().T).conj().T @ (z @ y.conj().T) @ data
    np.testing.assert_allclose(early, x @ y.conj().T @ data / dim, atol=2e-14)
    return early.ravel(), late.ravel(), np.trace(h) / dim


def teleport_check(dim):
    rng = np.random.default_rng(999 + dim)
    for _ in range(6):
        e1, l1, w1 = pulse_histories(dim, rng)
        e2, l2, w2 = pulse_histories(dim, rng)
        left, right = np.kron(e1, l2), np.kron(l1, e2)
        for branch in (left, right):
            np.testing.assert_allclose(np.vdot(branch, branch), 1 / dim**2, atol=2e-14)
        np.testing.assert_allclose(np.vdot(right, left) * dim**2,
                                   w1 * w2.conjugate(), atol=2e-14)


def local_tags(angle, visible, bits):
    if not all(visible):
        # Only the powers of a still-visible variable can occur in this sector.
        tag = 2 * bits[0] + bits[1]
        return np.eye(4)[tag], np.zeros(4)
    if bits[0] == bits[1]:
        phase, rate, offset = angle * bits[0], bits[0], 0
    else:
        rate = (1 - 2 * bits[0]) / 2
        phase, offset = rate * angle, 2
    vector = np.zeros(4)
    derivative = np.zeros(4)
    vector[offset:offset + 2] = (math.cos(phase), math.sin(phase))
    derivative[offset:offset + 2] = rate * np.array([-math.sin(phase), math.cos(phase)])
    return vector, derivative


def gram_check():
    # Enumerate all possible environmental visibility flags, Fourier frequencies and
    # complement gauges for TWO doublets. Every surviving off-diagonal coefficient must
    # be a function only of the global signed Fourier frequency, so normalization kills it.
    bits = list(itertools.product((0, 1), repeat=4))
    coefficients = {}
    angles = (0.78, 1.97)
    for visible in bits:
        allowed = [b for b in bits if all(not b[i] or visible[i] for i in range(4))]
        tags = {b: [local_tags(angles[j], visible[2*j:2*j+2], b[2*j:2*j+2])
                    for j in range(2)] for b in allowed}
        for a, b in itertools.product(allowed, repeat=2):
            frequency = tuple(bi - ai for ai, bi in zip(a, b))
            factors = [np.stack(tags[a][j]) @ np.stack(tags[b][j]).T for j in range(2)]
            physical = math.prod((1, 0, math.cos(angles[j]))[
                sum(abs(x) for x in frequency[2*j:2*j+2])] for j in range(2))
            np.testing.assert_allclose(factors[0][0, 0] * factors[1][0, 0], physical, atol=2e-15)
            cross = factors[0][1, 0] * factors[1][0, 1]
            key = ("cross", frequency)
            np.testing.assert_allclose(coefficients.setdefault(key, cross), cross, atol=2e-15)
            diag = factors[0][1, 1] * factors[1][0, 0]
            if any(frequency[:2]):
                key = ("off-diagonal in first doublet", frequency)
                np.testing.assert_allclose(coefficients.setdefault(key, diag), diag, atol=2e-15)
            else:
                cost = (0, 0.25, 1)[sum(a[:2])] if all(visible[:2]) else 0
                np.testing.assert_allclose(diag, cost * factors[1][0, 0], atol=2e-15)
    np.testing.assert_allclose(coefficients["cross", (0, 0, 0, 0)], 0, atol=2e-15)


def parity_order_check():
    for rank in (1, 2, 3, 4, 5):
        histories = list(itertools.product((0, 1), repeat=rank))
        for dim in (2, 3, 16):
            u, v = dim ** (rank // 2), dim ** ((rank + 1) // 2)
            lower_denominator = (u + v) ** 2
            for h in histories:
                weight = sum(h)
                u_h, v_h = dim**weight, dim**(rank - weight)
                assert (u_h + v_h)**2 >= lower_denominator
                t = u_h / (u_h + v_h)
                assert t*t <= (u_h*u_h / lower_denominator) * (1 + 5e-16)
            for c in (-0.77, 0.23, 0.90):
                # Calculate the success-weighted Fisher information from the output
                # density matrix's eigenvectors rather than its closed Bloch formula.
                lam = u / (u + v)
                x, y = lam / u**2, (1 - lam) / v**2
                cross = math.sqrt(x*y)
                state = np.array([[x, c*cross], [c*cross, y]]) / (x + y)
                derivative = np.array([[0, cross], [cross, 0]]) / (x + y)
                eigenvalues, vectors = np.linalg.eigh(state)
                slopes = vectors.T @ derivative @ vectors
                measured = (x + y) * np.sum(
                    2 * abs(slopes)**2 / (eigenvalues[:, None] + eigenvalues[None, :])
                )
                np.testing.assert_allclose(measured, 4 / (lower_denominator * (1 - c**2)),
                                           atol=1e-15, rtol=2e-12)
            # For a signed nonzero frequency vector, both complementary histories
            # are unique, which is essential for the gauge normalized across blocks.
            pairs = [(a, tuple(1 - ai for ai in a)) for a in histories]
            frequencies = {tuple(hi - lo for hi, lo in zip(a, b)) for a, b in pairs}
            assert len(frequencies) == len(histories)


def finite_check():
    amp = 0.30
    phase = 2 * np.pi * np.arange(4096) / 4096
    for lag in (0, 0.47, 1.09, np.pi, 2 * np.pi):
        w1, w2 = -np.sin(amp * np.cos(phase)), -np.sin(amp * np.cos(phase + lag))
        np.testing.assert_allclose([w1.mean(), w2.mean(), (w1 * w2).mean()],
                                   [0, 0, covariance(amp, lag)], atol=2e-15)
    c = covariance(amp, 2 * np.pi)
    p_wrong = (1 - c) / 2
    err = majority_error(1397, p_wrong)
    assert err < 0.05 < majority_error(1395, p_wrong)
    lower = 16**2 * (math.asin(0.9) / math.asin(c))**2
    assert math.ceil(lower) == 165715
    overlap = math.sqrt(1 - c*c)
    serial = math.log((1 + math.sqrt(1 - 0.9**2)) / 2) / math.log1p(-(1 - overlap) / (2 * 16**2))
    assert math.ceil(serial) == 175201
    print(f"Fringe magnitude {c:.12f}; switched 1397 doublets, error {err:.10f}")
    print(f"Ordinary minimum doublets: interleaved >= {math.ceil(lower)}, "
          f"consecutive >= {math.ceil(serial)}; "
          f"matched ordinary mean {1397 * 16**2} doublets for 1397 heralds")


def main():
    for dim in (2, 3):
        delay_comb_check(dim)
        teleport_check(dim)
    gram_check()
    parity_order_check()
    finite_check()
    print("Delay comb, coherent gate teleportation, parity gauges and phase averaging passed.")


if __name__ == "__main__":
    main()
