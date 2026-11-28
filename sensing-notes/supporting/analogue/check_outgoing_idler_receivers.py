"""Discriminate reciprocal gain and loss on vacuum with an accessible thermal idler.

Python 3 with NumPy. Gain and loss are two specified, phase-calibrated dilations.
Quadratures have vacuum variance 1/2, and the hypotheses are equally likely.
"""

from math import asin, comb, pi, sqrt

import numpy as np


def gram_and_counts(transmission, occupation, cutoff):
    """Cut off the initial idler number. The amplifier still has all output sectors."""
    t = transmission
    y = occupation / (1 + occupation)
    weights = (1 - y) * y ** np.arange(cutoff + 1)
    cross = np.zeros((cutoff + 1, cutoff + 1))
    overlap_counts = 0.0
    for m in range(cutoff + 1):
        for k in range(m // 2 + 1):
            n = m - 2*k
            gain = sqrt(comb(n+k, k)) * t**((n+1)/2) * (1-t)**(k/2)
            loss = sqrt(comb(m, k)) * t**((m-k)/2) * (1-t)**(k/2)
            cross[n, m] = gain * loss
            overlap_counts += min(weights[n]*gain**2, weights[m]*loss**2)

    identity = np.eye(cutoff + 1)
    gram = np.block([[identity, cross], [cross.T, identity]])
    values, vectors = np.linalg.eigh(gram)
    assert values.min() >= -2e-13
    root = (vectors * np.sqrt(np.maximum(values, 0))) @ vectors.T
    signed_weights = np.diag(np.r_[weights/2, -weights/2])
    helstrom = (1 + abs(np.linalg.eigvalsh(root @ signed_weights @ root)).sum())/2
    return helstrom, 1 - overlap_counts/2, cross, weights


def quadrature_matrices(gain):
    t = 1/gain
    loss = np.array([[sqrt(t), sqrt(1-t)], [-sqrt(1-t), sqrt(t)]])
    gain_x = np.array([[sqrt(gain), sqrt(gain-1)], [sqrt(gain-1), sqrt(gain)]])
    gain_p = np.linalg.inv(gain_x)
    return (gain_x, gain_p), (loss, loss)


def quadrature_receivers(gain, occupation):
    initial = np.diag([0.5, occupation + 0.5])
    amplifier, attenuator = quadrature_matrices(gain)
    correlations = []
    for _, phase_matrix in (amplifier, attenuator):
        cov = phase_matrix @ initial @ phase_matrix.T
        correlations.append(cov[0, 1] / sqrt(cov[0, 0] * cov[1, 1]))
    phase_sign_success = 0.5 + (asin(correlations[1]) - asin(correlations[0]))/(2*pi)

    def click(actual, candidate):
        variances = []
        for device, inverse_of in zip(actual, candidate):
            net = np.linalg.solve(inverse_of, device)
            variances.append((net @ initial @ net.T)[0, 0])
        x, p = variances
        return 1 - 1/sqrt((0.5+x)*(0.5+p))

    assert abs(click(amplifier, amplifier)) < 1e-14
    assert abs(click(attenuator, attenuator)) < 1e-14
    return phase_sign_success, click(amplifier, attenuator), click(attenuator, amplifier)


def main():
    gain, occupation = 1.14, 1.0
    t, y = 1/gain, occupation/(1+occupation)
    joint, counted, cross, weights = gram_and_counts(t, occupation, 59)
    smaller, _, _, _ = gram_and_counts(t, occupation, 39)
    assert abs(smaller - joint) <= y**40/2 + 3e-13
    assert abs(gram_and_counts(t, 0.0, 0)[0] - (1 + sqrt(1-t))/2) < 1e-12
    assert np.allclose(np.diag(cross), t ** (np.arange(60) + 0.5))

    homodyne, gain_click, loss_click = quadrature_receivers(gain, occupation)
    # The inverse nuller's vacuum effect is the projector onto its hypothesis's
    # vacuum-input support. This checks the covariance result against the Fock sums.
    assert abs(1 - weights @ np.sum(cross**2, axis=1) - gain_click) < 1e-12
    assert abs(1 - weights @ np.sum(cross**2, axis=0) - loss_click) < 1e-12
    flagged = 1/(1/gain_click + 1/loss_click)
    assert abs((flagged/gain_click)*gain_click - (1-flagged/gain_click)*loss_click) < 1e-14

    # Both signal-only thermal count laws cross between number zero and one here.
    mu_gain, mu_loss = (gain-1)*(occupation+1), (1-t)*occupation
    ng = np.arange(100)
    geom_gain = (mu_gain/(1+mu_gain))**ng/(1+mu_gain)
    geom_loss = (mu_loss/(1+mu_loss))**ng/(1+mu_loss)
    signal = np.maximum(geom_gain, geom_loss).sum()/2
    tagged = weights @ ((1 + np.sqrt(1-np.diag(cross)**2))/2)
    pure_overlap = sqrt(t)*(1-y)/(1-y*t)
    purified = (1 + sqrt(1-pure_overlap**2))/2
    computed = [signal, counted, homodyne, joint, tagged, purified]
    reference = [.5546875, .57252829638, .67625285770, .73556262821, .75345470070, .77577129054]
    np.testing.assert_allclose(computed, reference, atol=2e-10, rtol=0)
    print("Signal count, two-mode count, quadrature signs, joint optimum, number tag, purifier:")
    print(" ".join(f"{p:.10f}" for p in computed))
    print(f"Opposite-setting clicks on gain/loss {gain_click:.10f}, {loss_click:.10f}")
    print(f"Symmetric exact flag {flagged:.10f}, expected packets {1/flagged:.7f}")
    print("Thermal input tail at number 39:", y**40)


if __name__ == "__main__":
    main()
