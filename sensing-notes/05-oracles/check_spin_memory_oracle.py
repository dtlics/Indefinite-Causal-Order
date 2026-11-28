"""Finite character counts, physical pulse phases and a 128-site code."""

import itertools
import math
from fractions import Fraction


def parity(x):
    return x.bit_count() & 1


def phase(bit):
    return 1 - 2*(bit & 1)


def reachable(k, labels):
    # Upper k bits index the exact phase-character component unmasked by U.
    r = max(1, max(labels, default=0).bit_length())
    values = {0}
    for ell in labels:
        step = {0} | {(w << r) | ell for w in range(1 << k)}
        values = {a ^ b for a in values for b in step}
    return values


def curve(K, r, n):
    if n > r:
        return Fraction(1)
    return Fraction(1 + ((1 << n) - 1)*(1 << (K-r)), 1 << K)


def verify_character_curve():
    for k in range(4):
        for r in range(1, 4):
            for n in range(r+1):
                best = max(len(reachable(k, ell)) for ell in itertools.product(range(1 << r), repeat=n))
                assert Fraction(best, 1 << (k+r)) == curve(k+r,r,n)
    # Exact Fourier interference of the achieving support on a nontrivial example.
    K, r, n = 5, 3, 2
    labels = (1, 4)
    chars = reachable(K-r, labels)
    for s in range(1 << K):
        fourier = [sum(phase(parity((s ^ y) & c)) for c in chars) for y in range(1 << K)]
        normalizer = (1 << K)*len(chars)
        assert sum(z*z for z in fourier) == normalizer
        assert Fraction(fourier[s]**2, normalizer) == curve(K, r, n)
    for K in (2,3):
        for s,z,x,b in itertools.product(range(1<<K), range(1<<K), range(1<<K), (0,1)):
            physical = phase(parity((z ^ (s if b else 0)) & x))
            assert physical == phase(parity(z & x))*phase(b*parity(s & x))


CODE = (21,5,36,1,127,113,73,26,13,63,29,103,45,80,38,97,110,90,120,86,66)


def code_failure_bound():
    # A uniform tie between the true and one competing site is charged 1/2.
    # If more than two sites tie, summing these pairwise half-ties still bounds failure.
    by_distance = [Fraction(1,2)]
    dist = [Fraction(1)]
    for _ in CODE:
        new = [Fraction(0)]*(len(dist)+2)
        for i,p in enumerate(dist):
            new[i] += p*Fraction(1,25)         # incorrect retained sign
            new[i+1] += p*Fraction(1,5)        # erasure
            new[i+2] += p*Fraction(19,25)      # correct retained sign
        dist = new
        middle = len(dist)//2
        by_distance.append(sum(dist[:middle])+dist[middle]/2)
    distances = [sum(parity(a & delta) for a in CODE) for delta in range(1,128)]
    assert min(distances) == 7
    return sum(by_distance[d] for d in distances)


def binomial_at_mode(n, p):
    """Normalize at the mode so weakly polarized, long sequences stay stable."""
    mode = int((n+1)*p)
    weights = [0.0]*(n+1)
    weights[mode] = 1.0
    for k in range(mode, n):
        weights[k+1] = weights[k] * (n-k)/(k+1) * p/(1-p)
    for k in range(mode, 0, -1):
        weights[k-1] = weights[k] * k/(n-k+1) * (1-p)/p
    z = math.fsum(weights)
    return [w/z for w in weights]


def ordinary_site_success(n, K, polarization):
    null = binomial_at_mode(n, (1-polarization)/2)
    active = null[::-1]
    cdf, terms = 0., []
    for f, g in zip(null, active):
        cdf = min(1., cdf+f)
        if not cdf or not g:
            continue
        t = min(1., f/cdf)
        ties = 1.
        if t == 1:
            ties = 1/K
        elif t > 0:
            ties = -math.expm1(K*math.log1p(-t))/(K*t)
        terms.append(g*cdf**(K-1)*ties)
    return math.fsum(terms)


def certified_site_success(n, K=128):
    """Outward-rounded exact bounds for a 19/40 versus 21/40 Bernoulli law."""
    scale = 10**22
    counts = [21**n]
    for k in range(n):
        next_count, remainder = divmod(counts[-1]*(n-k)*19, (k+1)*21)
        assert remainder == 0
        counts.append(next_count)
    denom = 40**n
    assert sum(counts) == denom

    def bound(round_up):
        def divide(num, den):
            return (num+den-1)//den if round_up else num//den
        total, partial = 0, 0
        for f, active in zip(counts, reversed(counts)):
            a = divide(scale*partial, denom)
            partial += f
            b = divide(scale*partial, denom)
            # Conditional tie-winning probability is the integral of
            # (a+u(b-a))^(K-1) over u in [0,1], using exact CDF endpoints.
            # Its positive polynomial form permits directed integer rounding.
            power = polynomial = scale
            for _ in range(1, K):
                power = divide(b*power, scale)
                polynomial = power + divide(a*polynomial, scale)
            total += divide(active*polynomial, K*denom)
        return Fraction(total, scale)
    return bound(False), bound(True)


if __name__ == "__main__":
    verify_character_curve()
    failure = code_failure_bound()
    assert .0482469 < float(failure) < .0482471
    print(f"128 sites, 21 attempts: worst success >= {1-float(failure):.9f}")
    print("K=12, mask rank 3:", [str(curve(12,3,i)) for i in range(5)])
    assert curve(12,3,3) == Fraction(3585,4096)
    assert all(curve(8,8,n) == Fraction(2**n,256) for n in range(9))
    K, p, beta = 128, .95, .05
    delta = 1-p
    fano = math.log(K)+p*math.log(p)+delta*math.log(delta)-delta*math.log(K-1)
    assert math.ceil(fano/(beta*math.log((1+beta)/(1-beta)))) == 882
    low, high = 1, 3500
    while low < high:
        mid = (low+high)//2
        if ordinary_site_success(mid, K, beta) < p:
            low = mid+1
        else:
            high = mid
    print(f"5% polarization: optimal ordinary success at 21 attempts {ordinary_site_success(21,K,beta):.9f}")
    print(f"95% crossing at N={low}: previous {ordinary_site_success(low-1,K,beta):.9f}, "
          f"current {ordinary_site_success(low,K,beta):.9f}")
    assert low == 1922
    for n in (21, low-1, low):
        lo, hi = certified_site_success(n)
        assert hi-lo < Fraction(1,10**16)
        assert (hi < Fraction(19,20)) if n < low else (lo > Fraction(19,20))
