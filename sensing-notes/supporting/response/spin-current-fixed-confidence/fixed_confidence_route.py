"""Certified probabilities for the resolved spin-one switch at mean 3/4.

Two opposed windows are independent given the sign. The receiver
measures the total spin of probe plus reference and the route Pauli Y. The
five outcomes below use either orientation of the route quadrature.
"""
from fractions import Fraction as F
from math import isqrt

import numpy as np


DEPTH = 32
PROB_BITS = 32
PROB_SCALE = 1 << PROB_BITS
MASS_SCALE = 1 << 58


def single_window(direction, contrast=F(1)):
    """Normalized, rational law obtained by conditioning on N <= DEPTH."""
    mean = F(3, 4)
    terms = [F(1)]
    for n in range(1, DEPTH + 1):
        terms.append(terms[-1] * mean / n)
    tail = terms[-1] * mean / (DEPTH + 1) / (1 - mean / (DEPTH + 2))
    weights = {(m, n): F(0) for m in range(3) for n in range(3)}
    weights[1, 0] = terms[0]
    assert F(0) <= contrast <= F(1) and direction in (-1, 1)
    advance = (1 + direction * contrast) / 2
    residue = [F(1), F(0), F(0)]
    for p in terms[1:]:
        residue = [advance * residue[(r-1) % 3] + (1-advance) * residue[(r+1) % 3]
                   for r in range(3)]
        # Every nonempty resolved history dephases the spin. Its equivalent
        # random-unitary representation has a uniform clock exponent m.
        for m in range(3):
            for r in range(3):
                weights[m, r] += p * residue[r] / 3
    return {key: w / sum(terms) for key, w in weights.items()}, tail


def sector_weights(m, n):
    """Squared projections of the normalized operator Z^m X^n, in m_z order."""
    if (m, n) == (0, 0):
        return (F(1), F(0), F(0))
    # For n==0 project onto S_z. Otherwise project the two single-quantum
    # edges onto S_+ or S_-. The third edge is a double-quantum transition.
    j1 = F(1, 2) if n == 0 else F(2, 3) if m == 0 else F(1, 6)
    return (F(0), j1, 1 - j1)


def outcome_bounds(contrast=F(1), survival=F(1), visibility=F(1)):
    """Bounds in order J0, (J1,+), (J1,-), (J2,+), (J2,-)."""
    early, tail_a = single_window(1, contrast)
    late, tail_b = single_window(-1, contrast)
    sector = [F(0) for _ in range(3)]
    signed = sector.copy()
    for (m, n), a in early.items():
        for (k, l), b in late.items():
            # Routes have identical targets up to the Weyl phase.
            phase_sign = (0, 1, -1)[(m*l-k*n) % 3]
            for j, mass in enumerate(sector_weights((m+k) % 3, (n+l) % 3)):
                sector[j] += a * b * mass
                signed[j] += a * b * mass * phase_sign
    assert signed[0] == 0 and sum(sector) == 1
    pn = [sum(early[m, n] for m in range(3)) for n in range(3)]
    a = early[1, 0] - early[0, 0]
    zero_net = sum(x*x for x in pn)  # Late shift law is the reverse of early.
    # Independent checks of the sector weights and the 1:2 signal split.
    assert sector[0] == (zero_net-a*a)/3 and sector[1] == F(1, 3)+a*a/6
    assert signed[1] == -2*a*(pn[1]-pn[2])/3 and signed[2] == 2*signed[1]
    den = 1 << 80
    root_floor = isqrt(3 * den**2)
    assert root_floor**2 <= 3 * den**2 < (root_floor + 1)**2
    sine = (F(root_floor, 2*den), F(root_floor+1, 2*den))
    # Conditioning one Poisson variable changes its law in TV by its excluded
    # tail. The displayed geometric tails also bound the unnormalized tails.
    width = tail_a + tail_b
    bands = [(sector[0] - width, sector[0] + width)]
    for j in (1, 2):
        for sign in (1, -1):
            yy = [sign * s * signed[j] for s in sine]
            bands.append(((sector[j] + min(yy))/2 - width,
                          (sector[j] + max(yy))/2 + width))
    assert isinstance(survival, F) and isinstance(visibility, F)
    assert 0 <= survival <= 1 and 0 <= visibility <= 1
    # A flagged erasure and J=0 are both independent of the sign. After
    # survival the route Y-readout flips with probability (1-visibility)/2.
    noisy = [tuple(1-survival+survival*p for p in bands[0])]
    keep = (1+visibility)/2
    for first, second in ((1, 2), (2, 1), (3, 4), (4, 3)):
        noisy.append(tuple(survival*(keep*bands[first][i] + (1-keep)*bands[second][i])
                           for i in (0, 1)))
    return noisy


def multiply_lower(mass, prob):
    """Exact unsigned calculation of floor(mass * prob / 2^32).

    Splitting the mass into 32-bit pieces bounds each product below 2^64.
    """
    low = mass & np.uint64(PROB_SCALE - 1)
    high = mass >> np.uint64(PROB_BITS)
    return high * prob + ((low * prob) >> np.uint64(PROB_BITS))


def success_bounds(trials=(44, 72, 143), contrast=F(1), survival=F(1), visibility=F(1)):
    """Lower and upper bounds on optimal decisions from this fixed readout."""
    bands = outcome_bounds(contrast, survival, visibility)
    weights = [np.uint64((p*PROB_SCALE).__floor__()) for p, _ in bands]
    assert all(0 <= int(w) <= PROB_SCALE for w in weights)
    assert sum(map(int, weights)) <= PROB_SCALE
    # Coordinates count the signed numbers of J=1 and J=2 outcomes.
    # The log-likelihood ratio is linear in these two counts. The opposite
    # sign's distribution is the spatial reflection of the first sign's.
    mass = np.array([[MASS_SCALE]], dtype=np.uint64)
    bounds = {}
    for k in range(1, max(trials) + 1):
        n = mass.shape[0]
        out = np.zeros((n+2, n+2), dtype=np.uint64)
        for (i, j), prob in zip(((1, 1), (2, 1), (0, 1), (1, 2), (1, 0)), weights):
            out[i:i+n, j:j+n] += multiply_lower(mass, prob)
        mass = out
        # All entries are componentwise lower bounds times MASS_SCALE. Their
        # sum never exceeds MASS_SCALE, so additions cannot overflow uint64.
        if k in trials:
            upper_deficit = MASS_SCALE - int(mass.sum())
            lower = F(int(np.maximum(mass, mass[::-1, ::-1]).sum()), 2*MASS_SCALE)
            upper = lower + F(upper_deficit, MASS_SCALE)
            assert 0 <= lower <= upper <= 1 and upper-lower < F(1, 1_000_000)
            bounds[k] = (lower, upper)
    return bounds


if __name__ == "__main__":
    for contrast in (F(1), F(999, 1000), F(995, 1000)):
        print("integrated relative drive", contrast)
        for j, (lo, hi) in enumerate(outcome_bounds(contrast)):
            print("outcome", j, f"{float(lo):.12f}", f"{float(hi):.12f}")
        for n, (lo, hi) in success_bounds(contrast=contrast).items():
            print("pairs", n, "success", f"{float(lo):.10f}", f"{float(hi):.10f}")
