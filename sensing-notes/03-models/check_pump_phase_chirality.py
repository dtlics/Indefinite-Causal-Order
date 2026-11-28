"""Phase sign with two shared-mode squeezers. Run with Python 3 and NumPy."""
import cmath
import math

import numpy as np


def flag_statistics(gain, hot_mean, epsilon):
    s = gain - 1
    u = 1 + 2 * s * math.sin(epsilon / 2) ** 2 + 1j * s * math.sin(epsilon)
    gamma = 2 * cmath.phase(u)
    q = 1 / ((hot_mean + 1) * abs(u) ** 2)
    p = 1 - q
    # Truncating a geometric expectation of a [0,1] variable costs <= p**cut.
    cut = max(1, math.ceil(math.log(2e-14) / math.log1p(-q))) if p else 1
    j = np.arange(1, cut + 1)
    weights = q * np.power(p, j - 1)
    tag = float(np.dot(weights, abs(np.sin(j * gamma))))
    usd = float(np.dot(weights, 1 - abs(np.cos(j * gamma))))
    plain = q * math.sin(gamma) / (q * q + 4 * p * math.sin(gamma / 2) ** 2)
    assert abs(np.dot(weights, np.sin(j * gamma)) - plain) < 3e-12
    bypass = abs((1 / (1 + (hot_mean + 1) * (u.conjugate() - 1))).imag)
    return tag, plain, usd, bypass


def majority_budget(contrast):
    success = (1 + contrast) / 2
    for trials in range(1, 2000, 2):
        error = sum(math.comb(trials, k) * success**k * (1 - success)**(trials - k)
                    for k in range(trials // 2 + 1))
        if error <= .05:
            return trials
    raise ValueError("majority budget outside search range")


def genie_interval(t, log_h, hot_mean, terms=64):
    # Equal-prior Helstrom after revealing each idler number and second pump phase.
    def moment(m):
        a = m * log_h
        return math.exp(-t * (a + math.log1p(hot_mean * -math.expm1(-a))))

    coeff = .5
    remainder = 1.
    partial = 1.
    for m in range(1, terms + 1):
        partial -= .5 * coeff * moment(m)
        remainder -= coeff
        coeff *= (m - .5) / (m + 1)
    return partial - .5 * remainder * moment(terms + 1), partial


def chronology(gain, hot_mean, eps):
    z = 4 * gain * (gain - 1) * math.sin(eps) ** 2
    mu = (hot_mean + 1) * z
    excess = mu / (math.sqrt(1 + z) + 1)
    root_fid = 1 / (1 + excess)
    lo = math.ceil(-math.log(.19) / (2 * math.log1p(excess)))
    certified = lo
    while genie_interval(certified, math.log1p(z), hot_mean)[1] < .95:
        certified += 1
    if certified > 1:
        assert genie_interval(certified - 1, math.log1p(z), hot_mean)[1] < .95
    assert genie_interval(certified, math.log1p(z), hot_mean)[0] > .95
    upper = math.ceil(math.log(10) / math.log1p(mu))
    mean_lower, mean_upper = 1 + 1 / excess, 2 * (1 + mu) / mu
    assert 0 <= mean_upper - mean_lower < 1
    assert abs(mean_lower * (1 - root_fid) - 1) < 1e-12
    return certified, upper, mean_lower, mean_upper


def fock_audit():
    # Matrix exponentials give the physically fixed vacuum-phase convention.
    dim = 48
    for n in (0, 1, 4):
        k = np.arange(1, dim)
        up = np.diag(np.sqrt(k * (k + n)), -1)
        r, phi, delta = .37, .41, 2.42
        def squeeze(angle):
            generator = r * (cmath.exp(1j * angle) * up
                             - cmath.exp(-1j * angle) * up.T)
            vals, vecs = np.linalg.eigh(1j * generator)
            return (vecs * np.exp(-1j * vals)) @ vecs.conj().T
        first, second = squeeze(phi), squeeze(phi + delta)
        gain = math.cosh(r) ** 2
        s = math.sinh(r) ** 2
        u = gain + s * cmath.exp(1j * delta)
        v = math.cosh(r) * math.sinh(r) * (cmath.exp(1j * phi)
                                            + cmath.exp(1j * (phi + delta)))
        for actual, diagonal in ((second @ first[:, 0], u), (first @ second[:, 0], u.conjugate())):
            expected = [math.sqrt(math.comb(n + k, k)) * v**k / diagonal.conjugate()**(n + k + 1)
                        for k in range(9)]
            assert np.max(abs(actual[:9] - expected)) < 5e-13
        eps = .17
        actual_overlap = abs(np.vdot(squeeze(phi + eps)[:, 0], squeeze(phi - eps)[:, 0]))
        expected_overlap = (1 + 4 * gain * s * math.sin(eps) ** 2) ** (-(n + 1) / 2)
        assert abs(actual_overlap - expected_overlap) < 2e-13


if __name__ == "__main__":
    fock_audit()
    print("N | tagged/plain decision contrast | tagged/plain/noisy trials |"
          " chronological lower/upper | exact mean switch/lower/upper | bypass contrast")
    for hot, fixed, upper in ((10, 3, 4), (32, 8, 11), (100, 22, 30), (1000, 209, 289)):
        tag, plain, usd, bypass = flag_statistics(2, hot, 1 / hot)
        lower, attainable, mean_lo, mean_hi = chronology(2, hot, 1 / hot)
        print(f"{hot}: {tag:.9f} {plain:.9f} | {majority_budget(tag)}/{majority_budget(plain)}/"
              f"{majority_budget(.72 * tag)} | {lower}/{attainable} | "
              f"{1/usd:.8f}/{mean_lo:.8f}/{mean_hi:.8f} | {bypass:.9f}")
        assert lower == fixed and attainable == upper
    print("Direct Fock exponentials, program overlaps, finite tails, and budget brackets passed.")
