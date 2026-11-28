"""Verify the finite-tone forward search. Run with Python 3 and NumPy."""

import math

import numpy as np


SQUARE = (1, 1j, -1, -1j)
RETRACE = (1, -1, 1, -1)
STRENGTH = math.pi / 2


def polygon(increments):
    """Multiply Weyl displacements in chronological order."""
    displacement = 0j
    phase = 0.0
    for increment in increments:
        phase += (increment * displacement.conjugate()).imag
        displacement += increment
    return displacement, phase


def forward_phases(mark, bins):
    offset = mark - np.arange(bins)
    phase = np.divide(1.0, offset, out=np.zeros(bins), where=offset != 0)
    phase[mark] = math.pi
    return phase


def check_oscillator_loops():
    steps = 8192
    midpoints = (np.arange(steps) + 0.5) / steps
    for offset in (-4, -1, 0, 1, 4):
        phase = 0.72
        velocity = np.sqrt(STRENGTH) * np.exp(1j * (2 * np.pi * offset * midpoints + phase))
        pulse, self_phase = polygon(velocity / steps)
        expected_phase = STRENGTH / (2 * np.pi * offset) if offset else 0.0
        np.testing.assert_allclose(self_phase, expected_phase, atol=1e-7)
        expected_pulse = 0 if offset else np.sqrt(STRENGTH) * np.exp(1j * phase)
        np.testing.assert_allclose(pulse, expected_pulse, atol=2e-12)
        endpoint, area = polygon(orientation * pulse for orientation in SQUARE)
        np.testing.assert_allclose(endpoint, 0, atol=2e-12)
        raw = np.exp(1j * (4 * self_phase + area))
        expected = np.exp(1j / offset) if offset else -1
        np.testing.assert_allclose(raw, expected, atol=5e-7)

        # Independent starting phase in the second, opposite-sideband block.
        conjugate_pulse, opposite_phase = polygon(np.exp(0.39j) * velocity.conjugate() / steps)
        end, extra_area = polygon(orientation * conjugate_pulse for orientation in RETRACE)
        np.testing.assert_allclose(end, 0, atol=2e-12)
        compiled = raw * np.exp(1j * (4 * opposite_phase + extra_area))
        np.testing.assert_allclose(compiled, 1 if offset else -1, atol=2e-12)


def search_probabilities(bins):
    iterations = int(np.pi / (4 * np.arcsin(1 / np.sqrt(bins))))
    successes = np.empty(bins)
    # Blocks keep peak memory bounded while checking every possible tone.
    block_size = 32
    for start in range(0, bins, block_size):
        marks = np.arange(start, min(start + block_size, bins))
        gates = np.exp(1j * np.stack([forward_phases(mark, bins) for mark in marks]))
        state = np.full(gates.shape, 1 / np.sqrt(bins), dtype=complex)
        for _ in range(iterations):
            state *= gates
            state = 2 * state.mean(axis=1, keepdims=True) - state
        successes[marks] = np.abs(state[np.arange(len(marks)), marks])**2
    return iterations, successes


def check_eigenphases():
    bins = 64
    reflection = 2 * np.ones((bins, bins)) / bins - np.eye(bins)
    for mark in (0, bins // 2):
        phases = forward_phases(mark, bins)
        gate = np.exp(1j * phases)
        iteration = reflection * gate
        eigenphases = np.angle(np.linalg.eigvals(iteration))
        for root in (max(eigenphases[eigenphases < 0]), min(eigenphases[eigenphases > 0])):
            assert abs(root) < 0.5
            residual = np.tan((root - phases) / 2).sum()
            np.testing.assert_allclose(residual, 0, atol=1e-9)
            vector = 1 / (np.exp(1j * root) + gate)
            np.testing.assert_allclose(iteration @ vector, np.exp(1j * root) * vector, atol=1e-11)


def check_controlled_rotations():
    initial = np.array([1, 0], dtype=complex)
    for count in (8, 32, 128, 512):
        t = np.pi / count
        rotation = np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
        for phase in np.linspace(-1, 1, 65):
            round_gate = np.diag([1, -np.exp(1j * phase)]) @ rotation
            result = np.linalg.matrix_power(round_gate, count) @ initial
            assert np.linalg.norm(result - initial) < 24 / count
        np.testing.assert_allclose(np.linalg.matrix_power(rotation, count) @ initial, -initial, atol=1e-12)


if __name__ == "__main__":
    check_oscillator_loops()
    check_eigenphases()
    check_controlled_rotations()
    rows = {
        16: (3, .8962577603, .9275429079),
        64: (6, .9676028241, .9853405716),
        256: (12, .9891096542, .9966291599),
        1024: (25, .9953512978, .9985422133),
    }
    for bins, (expected_rounds, expected_min, expected_middle) in rows.items():
        rounds, scores = search_probabilities(bins)
        assert rounds == expected_rounds
        np.testing.assert_allclose(scores, scores[::-1], atol=2e-12)
        np.testing.assert_allclose(scores.min(), scores[0], atol=2e-12)
        np.testing.assert_allclose(scores.min(), expected_min, atol=1e-10, rtol=0)
        np.testing.assert_allclose(scores[bins // 2], expected_middle, atol=1e-10, rtol=0)
        print(f"{bins:4d} bins, {rounds:2d} iterations, worst success {scores.min():.9f}")
