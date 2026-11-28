"""Check the spin-dimer exchange sign, partial-SWAP channels and visit records.

Run with Python and NumPy. Site occupations are unconstrained spin qubits and
the sign is shared across independent dimer preparations.
"""

from fractions import Fraction
from itertools import product
from math import comb, cos, pi, sin

import numpy as np


I = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.diag([1, -1])
PAULI = [I, X, Y, Z]
BOTH = np.eye(4, dtype=complex)
SWAP = BOTH[[0, 2, 1, 3]]


def at(matrix, site):
    return np.kron(matrix, I) if site == 0 else np.kron(I, matrix)


def histories(first, second):
    # Visiting a site with I still counts as a visit. The vacuum history and
    # both singleton times share a kernel only when their visit records agree.
    terms = [(0, BOTH, BOTH)]
    for site in (first, second):
        for p in PAULI:
            op = at(p, site)
            terms.extend([(1 << site, op, BOTH), (1 << site, BOTH, op)])
    terms.extend((3, at(p, first), at(q, second)) for p, q in product(PAULI, repeat=2))
    return terms


def kernel(terms, evolution):
    # The bath starts at I/4. Matrix entries include all unequal ket/bra
    # Pauli choices, as required for arbitrary local meters and memories.
    vectors = np.array([(late @ evolution @ early).ravel() / 2 for _, early, late in terms])
    return vectors @ vectors.conj().T


def check_stationary_clocks(early_a, late_a, early_b, late_b, evolution):
    # Two stationary local receivers, each activating its own pulse exactly once.
    # Address order of the clock basis is EE, EL, LE, LL.
    terms = [(3, early_a @ early_b, BOTH), (3, early_a, late_b),
             (3, early_b, late_a), (3, BOTH, late_a @ late_b)]
    kernels = kernel(terms, evolution)
    assert abs(kernels[0, 3] - kernels[1, 2]) < 3e-15
    for initial in (np.array([0, 1, 1, 0]) / np.sqrt(2), np.ones(4) / 2):
        clocks = initial[:, None] * kernels * initial[None, :]
        np.testing.assert_allclose(np.trace(clocks @ np.kron(X, X)), kernels[1, 2].real,
                                   atol=3e-15)


def hopping(phi, alpha, strength=pi / 2):
    """XY transfer with hopping phase phi and collective Zeeman phase alpha."""
    unitary = np.eye(4, dtype=complex)
    amplitude = -1j * sin(strength)
    unitary[1:3, 1:3] = [[cos(strength), amplitude * np.exp(1j * phi)],
                          [amplitude * np.exp(-1j * phi), cos(strength)]]
    return np.diag(np.exp(1j * alpha * np.array([0, 1, 1, 2]))) @ unitary


def check_hopping():
    # Four equally spaced angles reproduce the continuous uniform average
    # exactly for charges 0,1,2. No visit flags are imposed.
    phases = np.arange(4) * pi / 2
    phi = pi / 4
    for order in ((0, 1), (1, 0)):
        terms = histories(*order)
        def averaged(sign, angles):
            return sum(kernel(terms, hopping(sign * phi, angle)) for angle in angles) / len(angles)
        np.testing.assert_allclose(averaged(1, phases), averaged(-1, phases), atol=3e-15)
        np.testing.assert_allclose(averaged(1, (0, pi)), averaged(-1, (0, pi)), atol=3e-15)
    # Any partial trace of the difference of the two normalized Choi states is zero.
    def choi(sign):
        vectors = np.array([hopping(sign * phi, alpha).ravel() / 2 for alpha in phases])
        return (vectors.T @ vectors.conj() / len(phases)).reshape((2,) * 8)
    difference = choi(1) - choi(-1)
    assert np.linalg.norm(difference) > 0.7
    for leg in range(4):
        np.testing.assert_allclose(np.trace(difference, axis1=leg, axis2=leg + 4), 0, atol=3e-15)
    # Mixtures of common phases can retain the second angular harmonic. The
    # two calibrated quadrature settings cancel this offset in the verdict.
    for weights in ((0.25, 0.25, 0.25, 0.25), (0.5, 0, 0.5, 0), (0.4, 0.1, 0.2, 0.3)):
        r2 = sum(w * np.exp(2j * alpha) for w, alpha in zip(weights, phases))
        for sign in (-1, 1):
            readings = []
            for beta in (pi / 4, 3 * pi / 4):
                q = cos(beta) * X + sin(beta) * Y
                xa, qb = at(X, 0), at(q, 1)
                switched = [(3, xa, qb), (3, qb, xa)]
                stationary = [(1, xa, xa), (2, qb, qb)]
                for terms in (switched, stationary):
                    fringe = sum(w * kernel(terms, hopping(sign * phi, alpha))[0, 1]
                                 for w, alpha in zip(weights, phases))
                    np.testing.assert_allclose(fringe, (r2.real + cos(2 * (sign * phi - beta))) / 2,
                                               atol=2e-15)
                readings.append(fringe)
            np.testing.assert_allclose((readings[0] - readings[1]) / 2, sign / 2, atol=3e-15)
    clean = Fraction(99, 100)
    assert clean**229 > Fraction(1, 10) >= clean**230
    # A coherent transfer-angle calibration error can open an ordinary channel.
    # Check the switched contrast survives its quadratic loss.
    strength = pi / 2 + 0.01
    for sign in (-1, 1):
        for alpha in (0, 0.376):
            x_a = at(X, 0)
            q_b = at((X + Y) / np.sqrt(2), 1)
            check_stationary_clocks(x_a, x_a, q_b, q_b, hopping(sign * phi, alpha, strength))
        values = []
        for beta in (pi / 4, 3 * pi / 4):
            xa, qb = at(X, 0), at(cos(beta) * X + sin(beta) * Y, 1)
            terms = [(3, xa, qb), (3, qb, xa)]
            values.append(sum(kernel(terms, hopping(sign * phi, a, strength))[0, 1]
                              for a in phases) / len(phases))
        np.testing.assert_allclose((values[0] - values[1]) / 2, sign * sin(strength)**2 / 2,
                                   atol=3e-15)


def check(theta):
    c, s = cos(theta), sin(theta)
    evolutions = [c * BOTH - 1j * sign * s * SWAP for sign in (1, -1)]
    for w in evolutions:
        np.testing.assert_allclose(w.conj().T @ w, BOTH, atol=2e-15)
    for order in ((0, 1), (1, 0)):
        terms = histories(*order)
        mask = np.array([part[0] for part in terms])
        same_set = mask[:, None] == mask[None, :]
        random_swap = c**2 * kernel(terms, BOTH) + s**2 * kernel(terms, SWAP)
        for w in evolutions:
            np.testing.assert_allclose(kernel(terms, w)[same_set], random_swap[same_set],
                                       atol=3e-15)
    # The second arm's early B contact implements the identity on the bath.
    # Marking it as absent instead reproduces the ordinary coherent bypass.
    switched = [(3, at(X, 0), at(Y, 1)), (3, at(I, 1), at(Z, 0))]
    bypass = [switched[0], (1, BOTH, at(Z, 0))]
    simulated = c**2 * kernel(switched, BOTH) + s**2 * kernel(switched, SWAP)
    np.testing.assert_allclose(simulated[0, 1], 0, atol=2e-15)
    for sign, w in zip((1, -1), evolutions):
        check_stationary_clocks(at(X, 0), at(Z, 0), BOTH, at(Y, 1), w)
        visibility = kernel(switched, w)[0, 1]
        np.testing.assert_allclose(visibility, -sign * c * s, atol=2e-15)
        np.testing.assert_allclose(kernel(bypass, w)[0, 1], visibility, atol=2e-15)
        for v_b in (0.0, 0.01, 0.3, 1.0):
            # Random sign with mean v_b, using the same value at either visit time.
            averaged = sum((1 + b * v_b) / 2 * b * visibility for b in (-1, 1))
            np.testing.assert_allclose(averaged, v_b * visibility, atol=2e-15)
    # Check the fixed travelling counter implements X then Y, or I then Z.
    raise_bit = np.array([[0, 0], [1, 0]])
    a = np.kron(raise_bit, at(X, 0)) + np.kron(raise_bit.T, at(Z, 0))
    b = np.kron(raise_bit, at(I, 1)) + np.kron(raise_bit.T, at(Y, 1))
    for gate in (a, b):
        np.testing.assert_allclose(gate.conj().T @ gate, np.eye(8), atol=2e-15)
    for w in evolutions:
        middle = np.kron(I, w)
        for combined, (_, early, late) in zip((b @ middle @ a, a @ middle @ b), switched):
            np.testing.assert_allclose(combined[:, :4], np.vstack([late @ w @ early,
                                                                   np.zeros((4, 4))]), atol=2e-15)

    # For a polarized initially untouched spin, preparing X+ at the first spin
    # and reading the second spin already discriminates the two coherent signs.
    for polarization in (0, 0.1, 0.7, 1):
        state = np.kron((I + X) / 2, (I + polarization * Z) / 2)
        outputs = [np.trace((w @ state @ w.conj().T).reshape(2, 2, 2, 2), axis1=0, axis2=2)
                   for w in evolutions]
        distance = np.sum(np.abs(np.linalg.eigvalsh(outputs[0] - outputs[1]))) / 2
        np.testing.assert_allclose(distance, abs(c * s) * polarization, atol=2e-15)


def main():
    check_hopping()
    for theta in (0.11, pi / 4, 1.3):
        check(theta)
    accuracy = Fraction(3, 4)
    def majority(shots):
        return sum(comb(shots, k) * accuracy**k * (1 - accuracy)**(shots - k)
                   for k in range(shots // 2 + 1, shots + 1))
    assert majority(7) < Fraction(95, 100) <= majority(9)
    # Chronological ceiling is (1+1-p_clean^N)/2 for partial visit dephasing.
    clean = Fraction(99, 100)**2
    assert clean**114 > Fraction(1, 10) >= clean**115
    print("Pauli history kernels agree in every visit-set block for both chronological orders.")
    print("sqrt-SWAP sign: one switched packet succeeds with probability .75.")
    print(f"Nine independent switched packets: success {float(majority(9)):.10f}.")
    print("At visit/no-visit coherences .01 per site, 95% chronological success requires >=115 packets.")
    print("A phase-referenced two-window bypass recovers the full switched fringe.")
    print("Hopping-phase model: complete chronological Pauli kernels agree even without visit records.")
    print("At 99% uniform and 1% fixed collective phase, >=230 chronological packets are necessary.")
    print("A stationary A-twice versus B-twice interferometer recovers the hopping-phase fringe.")
    print("Two stationary local time-bin probes, each visiting its site once, recover both fringes.")


if __name__ == "__main__":
    main()
