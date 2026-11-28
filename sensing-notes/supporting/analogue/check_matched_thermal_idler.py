"""Ordinary receivers for a thermal attenuator or amplifier. Requires Python and NumPy.

The first example matches the signal's vacuum output by changing the gain.
The final example uses reciprocal devices at a common bath temperature and
separately scores access to the physical idler, its number tag and a purifier.
"""

from fractions import Fraction
from math import asin, atan2, comb, floor, fsum, pi, sqrt

import numpy as np


def thermal_weight(k, mean):
    return (mean / (1 + mean))**k / (1 + mean)


def check_matched_homodyne(mu, bath):
    passive, active = 1 - mu / bath, 1 + mu / (bath + 1)
    incident = np.diag([0.5, bath + 0.5])
    strength = (sqrt(mu * (bath - mu)), -sqrt(mu * (bath + mu + 1)))
    correlations = []
    for label, power, cross in zip(("passive", "active"), (passive, active), strength):
        if label == "passive":
            c, s = sqrt(power), sqrt(mu / bath)
            transform = np.array([[c, s], [-s, c]])
            idler_mean = bath - mu
        else:
            c, s = sqrt(power), sqrt(mu / (bath + 1))
            transform = np.array([[c, -s], [-s, c]])
            idler_mean = bath + mu
        measured = transform @ incident @ transform.T
        expected = np.array([[mu + 0.5, cross], [cross, idler_mean + 0.5]])
        np.testing.assert_allclose(measured, expected, rtol=2e-13, atol=1e-14)
        correlations.append(abs(cross) / sqrt((mu + 0.5) * (idler_mean + 0.5)))
    success = 0.5 + sum(asin(r) for r in correlations) / (2 * pi)
    theta = [atan2(sqrt(1 + mu - t), sqrt(t)) for t in (passive, active)]
    return success, theta[0] - theta[1]


def one_photon_distance(mu, bath):
    powers = (1 - mu / bath, 1 + mu / (bath + 1))
    a = floor(mu) + 1
    tv = (powers[1] - powers[0]) * a * (mu / (1 + mu))**a / (mu * (1 + mu))
    distributions = []
    for power in powers:
        # Common quantum-limited output amplifier with gain 1+mu, after pure loss.
        transmissivity = power / (1 + mu)
        distribution = []
        for k in range(512):
            vacuum = thermal_weight(k, mu)
            seeded = 0 if k == 0 else k * vacuum / mu
            prob = (1 - transmissivity) * vacuum + transmissivity * seeded
            derivative_formula = vacuum * (1 + power * (k - mu) / (mu * (1 + mu)))
            assert abs(prob - derivative_formula) < 1e-14
            distribution.append(prob)
        assert abs(fsum(distribution) - 1) < 1e-13
        distributions.append(np.array(distribution))
    np.testing.assert_allclose(np.abs(distributions[1] - distributions[0]).sum() / 2,
                               tv, atol=3e-15)
    return tv


def check_matched_numbers():
    # mu=1/2, bath=1, eta=1/2, G=5/4. The incident signal is vacuum.
    # The active difference signal-idler is always <=0, at any thermal occupation.
    passive_flag = 0.0
    tagged_overlap = 0.0
    for k in range(65):
        prior = thermal_weight(k, 1)
        passive_flag += prior * fsum(comb(k, s) * 0.5**k for s in range(k // 2 + 1, k + 1))
        tagged_overlap += prior * min(0.5**k, 1.25**(-k - 1))
    np.testing.assert_allclose(passive_flag, (1 - 1 / sqrt(3)) / 2, atol=2e-15)
    np.testing.assert_allclose(1 - tagged_overlap / 2, 43 / 60, atol=2e-15)
    print(f"Matched vacuum, outgoing PNR passive-only flag {passive_flag:.10f}; "
          f"pre/post PNR success {1 - tagged_overlap / 2:.10f}")


def passive_amplitude(k, u):
    """Amplitude (1,k) -> (u,1+k-u) through a balanced beam splitter."""
    if not 0 <= u <= k + 1:
        return 0.0
    at_u = comb(k, u) if u <= k else 0
    before_u = comb(k, u - 1) if u >= 1 else 0
    return ((-1)**u * (at_u - before_u) * 2**(-(k + 1) / 2)
            * sqrt((k + 1) / comb(k + 1, u)))


def active_amplitude(k, u):
    """Amplitude (1,k) -> (u,k+u-1) through a real two-mode squeezer of gain 2."""
    if u < 0 or k + u < 1:
        return 0.0
    # Apply the transformed incident creation operator to the squeezed (0,k) amplitudes.
    vacuum = sqrt(comb(k + u, u)) * 2**(-(k + u + 1) / 2)
    return (u - k) * vacuum / sqrt(k + u)


def reciprocal_examples(cutoff):
    prior = 2.0**(-np.arange(1, cutoff + 2))
    size = len(prior)
    cross = np.zeros((size, size))
    overlap = 0.0
    for k in range(size):
        for j in range(size):
            # Every passive total sector and active difference sector share at most one outcome.
            if (k - j) % 2:
                continue
            u = 1 + (k - j) // 2
            b, a = passive_amplitude(k, u), active_amplitude(j, u)
            cross[k, j] = b * a
            overlap += min(prior[k] * b**2, prior[j] * a**2)

    bdiag = np.array([passive_amplitude(k, 1) for k in range(size)])
    adiag = np.array([active_amplitude(k, 1) for k in range(size)])
    np.testing.assert_allclose(adiag, sqrt(0.5) * bdiag, atol=2e-15)
    tagged_overlap = bdiag * adiag
    # Rationalizing the pure-state Helstrom error also handles small overlaps.
    def pure_error(amplitudes):
        return amplitudes**2 / (2 * (1 + np.sqrt(1 - amplitudes**2)))

    tagged_pnr = prior @ np.minimum(bdiag**2, adiag**2) / 2
    tagged_coherent = prior @ pure_error(tagged_overlap)
    purified = pure_error(prior @ tagged_overlap)
    np.testing.assert_allclose(prior @ bdiag**2, 8 / 27, atol=1e-14)
    np.testing.assert_allclose(tagged_pnr, float(Fraction(2, 27)), atol=1e-14)
    np.testing.assert_allclose(purified, (1 - sqrt(1 - 32 / 729)) / 2, atol=1e-14)

    # Actual outgoing thermal mixtures: diagonalize their difference using the
    # Gram matrix of the *pure branch vectors*, then trace over any initial record.
    roots = np.sqrt(prior)
    weighted = roots[:, None] * cross * roots[None, :]
    gram = np.block([[np.diag(prior), weighted], [weighted.T, np.diag(prior)]])
    eigenvalues, eigenvectors = np.linalg.eigh(gram)
    assert min(eigenvalues) > -1e-14
    gram_root = (eigenvectors * np.sqrt(np.maximum(eigenvalues, 0))) @ eigenvectors.T
    signature = np.r_[np.ones(size), -np.ones(size)]
    spectrum = np.linalg.eigvalsh((gram_root * signature) @ gram_root)
    coherent = (sum(prior) - np.abs(spectrum).sum() / 2) / 2
    # A tail of mass 2^(-cutoff-1) per hypothesis can add at most that
    # amount to either truncated mixed-state error, by evaluating the same receiver.
    return overlap / 2, coherent, tagged_pnr, tagged_coherent, purified


def main():
    mu = 0.5
    success, _ = check_matched_homodyne(mu, 1)
    print(f"Matched vacuum mu=.5, bath=1: quadrature-sign success {success:.10f}")
    for bath in (20, 200, 2000, 20000):
        success, gap = check_matched_homodyne(mu, bath)
    np.testing.assert_allclose(success, 0.75, atol=5e-6, rtol=0)
    np.testing.assert_allclose(gap * bath, sqrt(mu), rtol=6e-5)
    print(f"Matched vacuum mu=.5, bath={bath}: quadrature-sign success {success:.10f}; "
          f"bath times loss-angle gap {gap * bath:.10f} (limit {sqrt(mu):.10f})")

    for mean, bath in ((0.1, 0.2), (0.5, 1), (1, 2), (1.3, 3), (3, 10)):
        one_photon_distance(mean, bath)
    success = (1 + one_photon_distance(0.5, 1)) / 2
    np.testing.assert_allclose(success, 2 / 3, atol=2e-15)
    print(f"Matched one-photon probe, signal-only count success {success:.10f}")
    check_matched_numbers()

    # In the reciprocal example all equal-number outputs come from the active
    # idler input k=1, and balanced passive mixing forbids every such outcome.
    # A passive result also rules out the active hypothesis when its implied
    # initial occupation j is negative or its active transition amplitude vanishes.
    passive_flag = 0.0
    for k in range(55):
        for u in range(k + 2):
            v = k + 1 - u
            j = v - u + 1
            if j < 0 or active_amplitude(j, u) == 0:
                passive_flag += thermal_weight(k, 1) * passive_amplitude(k, u)**2
    active_flag = thermal_weight(1, 1)
    print(f"Reciprocal one-photon, unambiguous number flags: passive {passive_flag:.10f}, "
          f"active {active_flag:.10f}")

    # Check the amplitude formulas also on sectors outside the cross Gram.
    for k in range(10):
        np.testing.assert_allclose(sum(passive_amplitude(k, u)**2 for u in range(k + 2)), 1,
                                   atol=2e-14)
        np.testing.assert_allclose(sum(active_amplitude(k, u)**2 for u in range(150)), 1,
                                   atol=2e-14)
    values = reciprocal_examples(44)
    np.testing.assert_allclose(values[:4], [0.1105124795, 0.0298461714, 2 / 27, 0.0173682819],
                               atol=6e-11, rtol=0)
    print("Reciprocal eta=.5, G=2, bath=1, one-photon probe (error probabilities):")
    for name, value in zip(("outgoing number", "outgoing coherent", "tagged number",
                            "tagged coherent", "coherent purifier"), values):
        print(f"  {name}: {value:.10f}")


if __name__ == "__main__":
    main()
