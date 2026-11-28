"""Eight-pair error bounds with iid permissions for multi-photon illumination.

Python 3 standard library. Upper bounds use exact Fraction arithmetic; numerical
bracketing checks also use a feasible allocation and exact downward square roots.
"""
from fractions import Fraction as F
from math import comb, isqrt

N = 8
L = F(1, 96)
H = F(27, 32)
C = F(3, 2)
E = F(1, 16)
PAIR = (F(9, 4)*L)**2
NULL_DARK = F(1, 800)
ALT_DARK = NULL_DARK + F(99, 100)/64


def switch(rate, censor=False):
    keep = (1-rate)**2 if censor else 1
    return 1-(1-keep*NULL_DARK)**N, 1-(1-keep*ALT_DARK)**N


def weights(rate):
    two_low = (1-rate)**2
    one_low = 2*rate*(1-rate)
    return [comb(N, m)*two_low**m*one_low**(N-m) for m in range(N+1)]


def sqrt_lower(x):
    scale = 10**18
    return F(isqrt(x.numerator*scale**2//x.denominator), scale)


def allocation_bounds(rate, alpha, dual):
    p = weights(rate)
    double = 1-sum(p)
    assert double == 1-(1-rate**2)**N
    const = double+sum(prob*((N-m)*E+m*L*H+comb(m, 2)*PAIR)
                       for m, prob in enumerate(p))
    den = [dual-1-m*L*C for m in range(N+1)]
    assert min(den) > 0
    upper = const+dual*alpha+sum(prob*(m*L)**2*H*C/den[m]
                                  for m, prob in enumerate(p))
    # Feasible point for the scalar optimization only. Its value cannot serve
    # as a lower bound on the power of any physical ordinary strategy.
    x = [(m*L)**2*H*C/den[m]**2 for m in range(N+1)]
    mass = sum(prob*value for prob, value in zip(p, x))
    x = [val*alpha/mass for val in x]
    assert max(x) < 1 and sum(prob*val for prob, val in zip(p, x)) == alpha
    lower = const+sum(prob*((1+m*L*C)*x[m]+2*m*L*sqrt_lower(H*C*x[m]))
                      for m, prob in enumerate(p))
    assert lower <= upper
    return lower, upper


def report(rate, dual, censor=False):
    alpha, power = switch(rate, censor)
    _, upper = allocation_bounds(rate, alpha, dual)
    assert upper < power
    print(f"per-opening rate={float(rate):.10f}, censor={censor}, "
          f"false alarm={float(alpha):.12f}, switched power={float(power):.12f}, "
          f"ordinary upper={float(upper):.12f}")


def correlated_bound(double_cap, singles_mean_cap, dual):
    alpha, power = switch(F(0))
    # D_m is convex in m; the chord bounds every flag pattern by its endpoints.
    assert dual > 1+N*L*C
    d8 = N*L*H+comb(N, 2)*PAIR+(N*L)**2*H*C/(dual-1-N*L*C)
    d0 = N*E
    assert d8 < min(1, d0)
    upper = (dual*alpha+d8+double_cap*(1-d8)
             +singles_mean_cap*(d0-d8)/N)
    assert upper < power
    print(f"correlated flags: double cap={float(double_cap):.5f}, "
          f"single-pair count mean cap={float(singles_mean_cap):.5f}, "
          f"ordinary upper={float(upper):.12f}")


if __name__ == "__main__":
    report(F(1, 100), F(20449, 10000))
    report(F(1, 80), F(204, 100))
    report(F(125595, 10**7), F(2039804, 10**6))
    report(F(1, 100), F(2056, 1000), censor=True)
    for censor, lo, hi, dual in [
        (False, F(125595, 10**7), F(125596, 10**7), F(2039804, 10**6)),
        (True, F(103267, 10**7), F(103269, 10**7), F(2055, 1000)),
    ]:
        a_lo, b_lo = switch(lo, censor)
        a_hi, b_hi = switch(hi, censor)
        assert allocation_bounds(lo, a_lo, dual)[1] < b_lo
        assert allocation_bounds(hi, a_hi, dual)[0] > b_hi
        print(f"scalar-bound crossing, censor={censor}: "
              f"{float(lo):.10f} < rate < {float(hi):.10f}")
    correlated_bound(F(0), F(16, 100), F(2055, 1000))
    correlated_bound(F(0), 16*F(13, 1000), F(2052, 1000))
    correlated_bound(F(2, 1000), F(16, 100), F(2054, 1000))
