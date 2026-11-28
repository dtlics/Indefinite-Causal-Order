"""Certify the complete 10% interval for band variance and a coherent attenuation bypass."""

from fractions import Fraction as F
from math import ceil, sqrt


def log_bounds(x, terms=110):
    """Enclose log(x), x >= 1, with rational atanh series and positive-tail bound."""
    assert x >= 1
    y = (x - 1) / (x + 1)
    y2 = y * y
    power = y
    partial = F(0)
    for k in range(terms):
        partial += 2 * power / (2 * k + 1)
        power *= y2
    return partial, partial + 2 * power / ((2 * terms + 1) * (1 - y2))


def bound_tile(left, right, lo_root, hi_root, probs, residual_log):
    # g = E[(sqrt(tau))^n]; chi uses the same no-emission amplitude with a parity sign.
    g_lo = 1 / (1 + (right - 1) * (1 - lo_root) / 2)
    g_hi = 1 / (1 + (left - 1) * (1 - hi_root) / 2)
    chi_dens = [9 + (1-r)*(b-9)/2 for b in (left, right) for r in (lo_root, hi_root)]
    chi_lo, chi_hi = 1 / max(chi_dens), 1 / min(chi_dens)
    overlaps = [((g_lo+chi_lo)/2, (g_hi+chi_hi)/2),
                ((g_lo-chi_hi)/2, (g_hi-chi_lo)/2)]
    # Fix one coherent decomposition/reference for every b in the whole closed tile.
    post_lo = 1 / (F(36, 5) + right/5)
    post_hi = 1 / (F(36, 5) + left/5)
    masses = [min(probs[0], (1 + post_lo)/2), min(probs[1], (1 - post_hi)/2)]
    total = sum(masses)
    dark_ref = (1 - (g_lo + g_hi)/(2*total))/2
    assert (1 + post_lo)/2 >= masses[0] and (1 - post_hi)/2 >= masses[1]

    divergence = F(0)
    for pre, mass, (r_lo, r_hi) in zip(probs, masses, overlaps):
        assert 0 <= r_lo <= r_hi <= mass <= pre
        for lo, hi, ref_d in [(mass-r_hi, mass-r_lo, dark_ref),
                              (mass+r_lo, mass+r_hi, 1-dark_ref)]:
            lo, hi = lo/(2*total), hi/(2*total)
            ref = pre * ref_d
            # Convex f(1+x)=(1+x)log(1+x)-x peaks at an endpoint of the ratio interval.
            # The absolute power-series tail from degree four is at most |x|^4/[12(1-|x|)].
            endpoints = []
            for value in (lo, hi):
                x = value/ref - 1
                assert abs(x) < 1
                endpoints.append(x*x/2 - x**3/6 + x**4/(12*(1-abs(x))))
            divergence += ref * max(endpoints)
    return total * divergence + (1-total)*residual_log


def upper_square_root(x, scale=10**10):
    """The comparison, not the floating-point starting guess, certifies the bound."""
    bound = F(ceil(sqrt(float(x)) * scale) + 1, scale)
    assert bound**2 >= x >= 0
    return bound


def main():
    tau = F(4, 5)
    lo_root = F(8944271909999158, 10**16)
    hi_root = F(8944271909999160, 10**16)
    assert lo_root**2 < tau < hi_root**2
    probs = [F(5, 9), F(4, 9)]
    lower, upper = F(81, 10), F(99, 10)
    tiles = 360
    step = (upper - lower) / tiles
    residual_log = log_bounds(1/min(probs))[1]
    caps = [bound_tile(lower+i*step, lower+(i+1)*step, lo_root, hi_root,
                       probs, residual_log) for i in range(tiles)]
    cap = max(caps)
    # Fano expression at K=16 and error .05 equals the binary divergence below.
    fano_lower = (F(19, 20)*log_bounds(F(76, 5))[0]
                  - F(1, 20)*log_bounds(F(75, 4))[1])
    ordinary = ceil(fano_lower / cap)

    # Independent switch visibility .90 and readout efficiency .80.
    photons_min = (lower-1)/2
    lost_min = (1-tau) * photons_min
    odd_min = lost_min/(1+2*lost_min)
    excluded_dark = F(1, 20)
    included_dark = excluded_dark + F(9, 10)*odd_min
    root_affinity = (upper_square_root(excluded_dark * included_dark)
                     + upper_square_root((1-excluded_dark) * (1-included_dark)))
    raw_affinity = 1 - tau*(1-root_affinity)/2
    attempts = 209
    risk = 15 * raw_affinity**attempts
    assert risk < F(1, 20) and ordinary >= 1100
    print(f"{tiles} closed rational tiles cover 8.1 <= b <= 9.9.")
    print(f"Uniform information upper bound {float(cap):.10f} nats/specimen; "
          f"Fano lower numerator {float(fano_lower):.10f}.")
    print(f"95% localization: at least {ordinary} ordinary specimens; "
          f"{attempts} switched specimens suffice (error <= {float(risk):.8f}).")


if __name__ == "__main__":
    main()
