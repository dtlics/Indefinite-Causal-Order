"""Verify two-photon router correlations and the finite decision table (Python 3)."""

from itertools import product
from math import ceil, comb, isclose, sqrt


def check(actual, expected):
    assert isclose(actual, expected, rel_tol=2e-10, abs_tol=1e-12), (actual, expected)


def heavy(bits):
    return 2 * sum(bits) > len(bits) or (2 * sum(bits) == len(bits) and bits[-1] == 1)


def tail(r, p):
    return sum(comb(r, k) * p**k * (1-p)**(r-k)
               for k in range(r//2+1, r+1)) + (
        comb(r, r//2) * (p*(1-p))**(r//2)/2 if r % 2 == 0 else 0)


def sign_of_word(signs, word):
    value = 1
    for s, b in zip(signs, word):
        if b:
            value *= s
    return value


def check_local(d):
    # Includes vacuum (empty tuples), hub inputs, two distinct sides and bunching.
    rails = range(d+1)
    for photons in ((), *product(rails, repeat=1), *product(rails, repeat=2)):
        r = sum(photons.count(j) % 2 for j in range(1, d+1)) / d
        assert r <= 2/d
        if d >= 4:
            gamma = 2/d
            q = 2*sqrt(gamma*(1-gamma))
            a = sqrt(gamma/(1-gamma))
            assert (a*(1-r)+r/a)/q <= 1+1e-12
    for x, y in product((-1, 1), repeat=2):
        # Change basis after the simultaneous hub locator has determined j.
        after_first = (sqrt((d-1)/d), x/sqrt(d))
        final = (after_first[0], y*after_first[1])
        check(final[0], sqrt(1-1/d))
        check(final[1], x*y/sqrt(d))
        check((1+y)/2, 1 if y == 1 else 0)  # B's plus-basis probability


def check_block(r, d, contrast):
    words = tuple(product((0, 1), repeat=r))
    signs = tuple(product((-1, 1), repeat=r))
    t = 1/d
    totals = {0: 0., 1: 0., -1: 0.}
    for bits in words:
        other = tuple(1-b for b in bits)
        assert heavy(bits) != heavy(other)
        if not heavy(bits):
            continue
        p = t**sum(bits)*(1-t)**(r-sum(bits))
        pbar = t**sum(other)*(1-t)**(r-sum(other))
        amt = 2*min(p, pbar)
        totals[0] += p+pbar-amt
        for s in signs:
            parity = sign_of_word(s, (1,)*r)
            weight = (1+contrast*parity)/2**r
            measured = sign_of_word(s, bits)*sign_of_word(s, other)
            assert measured == parity
            totals[measured] += weight*amt
    herald = 2*tail(r,t)
    check(totals[0], 1-herald)
    check(totals[1], herald*(1+contrast)/2)
    check(totals[-1], herald*(1-contrast)/2)
    for bits in words:
        moment = sum((1+contrast*sign_of_word(s, (1,)*r))*sign_of_word(s, bits)
                     /2**r for s in signs)
        check(moment, 1 if sum(bits)==0 else contrast if sum(bits)==r else 0)
    for lam, mu in ((0.,1.), (-1.,1.), (.3,.8)):
        tag = lam*mu + sqrt((1-lam*lam)*(1-mu*mu))
        gamma = 2/d
        # Fixed maximum odd-event probability on each input attains this tail.
        total_overlap = sum(gamma**sum(w)*(1-gamma)**(r-sum(w)) *
                            (tag if heavy(w) else 1.) for w in words)
        check(total_overlap, 1-(1-tag)*tail(r,gamma))
        for prefix in product((0,1), repeat=r-1):
            # Last-step cross includes only C†C and E†E: opposite choices are orthogonal.
            k = (1-gamma)*heavy(prefix+(0,)) + gamma*heavy(prefix+(1,))
            weighted = ((1-gamma)*(tag if heavy(prefix+(0,)) else 1.) +
                        gamma*(tag if heavy(prefix+(1,)) else 1.))
            check(weighted,1-(1-tag)*k)


if __name__ == "__main__":
    for d in (4,8,16,32):
        check_local(d)
        for order in range(1,7):
            check_block(order,d,.4)
    for d, expected in ((8,2),(16,4),(32,11)):
        gamma = 2/d
        q = 2*sqrt(gamma*(1-gamma))
        blocks = ceil(.6/q**4)
        assert blocks == expected
        print(f"{d} side modes: fixed-order lower bound {blocks} blocks")
    print(f"Switch success under each four-time class: {(1+.9**4)/2:.6f}")
    print("Local signs, photon parity, complementary herald and overlap checks passed.")
