"""Check the record argument for arbitrary interleaved controls (requires NumPy)."""

from itertools import product
from math import ceil, sqrt

import numpy as np


def random_unitary(dimension, rng):
    sample = rng.normal(size=(dimension, dimension)) + 1j * rng.normal(
        size=(dimension, dimension)
    )
    unitary, _ = np.linalg.qr(sample)
    return unitary


def root_fidelity(first, second):
    def root(matrix):
        eigenvalues, eigenvectors = np.linalg.eigh(matrix)
        return (eigenvectors * np.sqrt(np.maximum(0., eigenvalues))) @ eigenvectors.conj().T

    return np.linalg.svd(root(first) @ root(second), compute_uv=False).sum()


def simulate(addresses, visibility, table, controls, samples, records):
    # Physical amplitudes are indexed by address, response, and protected qubit.
    memory = 2
    data_dimension = 2 * addresses
    start = np.kron(samples, np.array([[1.], [0.]]))
    gamma = 1 - visibility**2
    masks = list(product((0, 1), repeat=addresses))
    mask_scale = 1 / sqrt(len(masks))
    output = np.empty((len(masks), len(records), data_dimension, memory, addresses), complex)
    kraus = np.zeros((1 + addresses, data_dimension))
    kraus[0, ::2] = 1.
    kraus[0, 1::2] = visibility
    for address in range(addresses):
        kraus[1 + address, 2 * address + 1] = sqrt(gamma)

    for mask_index, mask in enumerate(masks):
        # A private known mask follows every unknown-oracle call and the readout.
        masked_sign = np.ones(data_dimension)
        masked_sign[1::2] = (-1.) ** (np.array(mask) ^ table)
        unmask = np.ones(data_dimension)
        unmask[1::2] = (-1.) ** np.array(mask)
        operators = np.repeat(kraus * masked_sign, memory, axis=1)
        for index, record in enumerate(records):
            state = start
            for gate, label in zip(controls[:-1], record):
                state = operators[label, :, None] * (gate @ state)
            state = (controls[-1] @ state).reshape(data_dimension, memory, addresses)
            output[mask_index, index] = mask_scale * unmask[:, None, None] * state
    return output


def check_record_proof(addresses, slots, visibility, rng):
    data_dimension = 2 * addresses
    samples = np.repeat(np.eye(addresses), 2, axis=0) / sqrt(2.)
    records = np.array(list(product(range(1 + addresses), repeat=slots)))
    controls = [random_unitary(2 * data_dimension, rng) for _ in range(slots + 1)]
    zero = np.zeros(addresses, dtype=int)
    null = simulate(addresses, visibility, zero, controls, samples, records)
    gamma = 1 - visibility**2

    # Working layout: private mask, Kraus tuple, physical output, memory, logical input.
    np.testing.assert_allclose(np.sum(abs(null)**2, axis=(0, 1, 2, 3)), 1., atol=1e-12)
    hits = np.array([(records == (1 + x)).any(axis=1) for x in range(addresses)])
    label_count = np.count_nonzero(records, axis=1)
    hit_on_own_input = []
    for x in range(addresses):
        target = zero.copy()
        target[x] = 1
        alt = simulate(addresses, visibility, target, controls, samples, records)
        left, right = null[..., x], alt[..., x]
        prob_left = np.linalg.norm(left[:, hits[x]])**2
        prob_right = np.linalg.norm(right[:, hits[x]])**2
        assert abs(prob_left - prob_right) < 1e-12
        hit_on_own_input.append(prob_left)
        overlap = np.vdot(left[:, ~hits[x]], right[:, ~hits[x]])
        assert abs(1 - overlap) <= (1 + visibility**2) * prob_left / gamma + 1e-12

        def output_state(array):
            vectors = array.transpose(2, 0, 1, 3).reshape(data_dimension, -1)
            return vectors @ vectors.conj().T

        fidelity = root_fidelity(output_state(left), output_state(right))
        assert abs(overlap) <= fidelity + 1e-12
        record_counts = np.count_nonzero(records == (1 + x), axis=1)
        gauge = (-1.)**record_counts
        marked = right * gauge[None, :, None, None]
        weights = np.sum(abs(left)**2, axis=(0, 2, 3))
        for cap in range(1, slots + 2):
            kept = record_counts < cap
            capped_overlap = np.vdot(left[:, kept], marked[:, kept])
            capped_count = np.dot(weights, np.minimum(record_counts, cap))
            boundary = weights[~kept].sum()
            assert abs(capped_overlap) <= fidelity + 1e-12
            assert abs(1 - capped_overlap) <= (2 * visibility**2 / gamma) * capped_count + boundary + 1e-12
            minimum_count = (1 - fidelity) * gamma * (1 - (gamma / (1 + visibility**2))**cap) / (2 * visibility**2)
            assert capped_count >= minimum_count - 1e-12

    compressed = np.einsum('dx,hrdmx->hrm', samples, null) / addresses
    entangled_infidelity = 1 - np.linalg.norm(compressed)**2
    discrepancy = null - np.einsum('dx,hrm->hrdmx', samples, compressed)
    assert abs(np.linalg.norm(discrepancy)**2 - addresses * entangled_infidelity) < 1e-12
    mask_and_record_weights = np.sum(abs(compressed)**2, axis=(0, 2))
    record_weights = np.sum(abs(null)**2, axis=(0, 2, 3, 4)) / addresses
    compressed_hits = np.dot(np.sum(hits, axis=0), mask_and_record_weights)
    expected_flags = np.dot(label_count, record_weights)
    assert compressed_hits <= expected_flags + 1e-12
    assert expected_flags <= gamma * slots + 1e-12
    assert sqrt(sum(hit_on_own_input)) <= sqrt(compressed_hits) + sqrt(addresses * entangled_infidelity) + 1e-12


def finite_costs():
    addresses, c, epsilon = 4096, .999, 1e-5
    gamma = 1 - c**2
    distinguishability = 1 - 2 * sqrt(epsilon * (1 - epsilon))
    fraction = max(0., sqrt(distinguishability / (1 + c**2)) - sqrt(epsilon / gamma))**2
    minimum = ceil(addresses * fraction)
    p = (1 - c) / 2
    compiled_error = 4 * (3 * p**2 - 2 * p**3)
    assert minimum == 1649 and compiled_error < 3e-6
    print(f"M={addresses}, c={c}, error={epsilon:g}: T >= {minimum}, T/M >= {fraction:.6f}")
    print(f"Three shots per address: {3 * addresses} queries, error <= {compiled_error:.10g}")

    c, epsilon, cap = .1, .01, 136
    gamma = 1 - c**2
    distinguishability = 1 - 2 * sqrt(epsilon * (1 - epsilon))
    signal = distinguishability * (1 - (gamma / (1 + c**2))**cap) / (2 * c**2)
    fraction = max(0., sqrt(signal) - sqrt(cap * epsilon / gamma))**2
    assert 24.4478 < fraction < 24.448
    print(f"c={c}, error={epsilon}, K={cap}: T/M >= {fraction:.6f}")

    for c in [.01, .1, .5, .999]:
        probe = np.array([c, 1.]) / sqrt(1 + c**2)
        responses = []
        for sign in [-1, 1]:
            output = probe * np.array([1., sign * c])
            np.testing.assert_allclose(np.linalg.norm(output)**2, 2 * c**2 / (1 + c**2))
            responses.append(output / np.linalg.norm(output))
        assert abs(np.vdot(*responses)) < 1e-12


if __name__ == '__main__':
    generator = np.random.default_rng(46731)
    for dimension, depth in [(2, 3), (3, 2)]:
        for c in [.15, .63, .999]:
            check_record_proof(dimension, depth, c, generator)
    finite_costs()
    print('Mask symmetry, first-record telescope, fidelity and decoupling checks passed.')
