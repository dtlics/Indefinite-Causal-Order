"""Check independent frame-leakage bounds for the parity sensing experiment.

Run with Python 3.10+ and its standard library.
"""
from fractions import Fraction
from itertools import product
from math import comb, gcd, isclose, lcm, prod, sqrt


def receiver(d, m):
    """Acceptance probability and conditional parity contrast."""
    if m == 0:
        return 1.0, 1.0
    h = m // 2
    tau, c = 1 / (2*d*d), 1 / (2*d)
    weights = {h, m-h}
    total = sum((1-tau)**(m-j)*tau**j for j in weights)
    return comb(m,h)*total, len(weights)*c**m/total


def haar_bound(d, m):
    if m == 0:
        return 1.0
    lam = 2 / ((d-2)**2-2)
    gamma = (d-1)/((d-2)**2*(d+1)) + lam**2/(2*(1+sqrt(1-lam**2)))
    bound = sum(comb(m,j)*gamma**j for j in range(m//2+1,m+1))
    if m % 2 == 0:
        bound += comb(m,m//2)*gamma**(m//2)/2
    return min(1.0, 4*bound)


def information(d, r, p):
    lower, upper, proxy = 0., 0., 0.
    for m in range(r+1):
        weight = comb(r,m)*(1-p)**m*p**(r-m)
        accepted, contrast = receiver(d,m)
        lower += weight*accepted*contrast**2
        upper += weight*haar_bound(d,m)
        proxy += weight*d**(-2*((m+1)//2))
    return lower, upper, proxy


def enumerate_records(r):
    """Marginalize latent signs explicitly, checking flagged and erased flags."""
    p, theta = Fraction(1,5), Fraction(2,3)
    signs = list(product((-1,1), repeat=r))
    flags = list(product((0,1), repeat=r))
    for f in flags:
        hidden = [i for i,v in enumerate(f) if not v]
        seen = [i for i,v in enumerate(f) if v]
        marg = {}
        for s in signs:
            z = tuple(s[i] for i in seen)
            marg[z] = marg.get(z, 0) + (1+theta*prod(s))/2**r
        for s in signs:
            z = tuple(s[i] for i in seen)
            if hidden:
                assert marg[z] == Fraction(1,2**len(z))
                cond = (1+theta*prod(s))/2**r/marg[z]
                assert cond == (1+theta*prod(z)*prod(s[i] for i in hidden))/2**len(hidden)
            else:
                assert marg[z] == (1+theta*prod(z))/2**r
    for read in signs:
        likelihood = sum((1+theta*prod(s))*prod((1+p*si*zi)/2 for si,zi in zip(s,read))/2**r
                         for s in signs)
        assert likelihood == (1+theta*p**r*prod(read))/2**r


def check_haar_gap(d):
    n = lambda s: d*(d+s)//2
    spectrum = []
    adj = Fraction(0)
    for s,t in product((-1,1),repeat=2):
        q = d+s+t
        weight = Fraction(d*q,4) - Fraction(d,2*q)
        rank = n(s)*n(t) - (d*d-1) - int(s==t)
        spectrum.append(weight/rank)
        adj += Fraction(d,2*q*(d*d-1))
    g = Fraction(d-3,d*(d+1)**2)
    assert min([adj]+spectrum) >= g >= Fraction(4,25*d*d)


def check_hidden_normalizer(d):
    order = lambda x: d//gcd(x,d)
    candidates = [x for x in range(d) if 4*x % d == 0]
    four = [(a,b) for a,b in product(candidates, repeat=2) if lcm(order(a),order(b))==4]
    assert len(four) == 12 and all(((-a)%d,(-b)%d) in four for a,b in four)
    h = 12/(d*d-1)
    for p in (0., d**-2, .01, .1, .5, 1.):
        q = p+(1-p)*h
        signed_lower = max(0.,p-(1-p)*h)
        if p >= 2*h:
            assert signed_lower**2/q >= p/6


def main():
    for r in range(1,6):
        enumerate_records(r)
    for d in (4,8,16,64,256,1024):
        check_haar_gap(d)
        check_hidden_normalizer(d)
        for r in range(1,7):
            for p in (0., d**-2, d**-1, .01, .2, 1.):
                lower, upper, proxy = information(d,r,p)
                assert 0 < lower <= upper*(1+1e-12) and upper <= 1+1e-12
                envelope = d**(-2*((r+1)//2)) + p**r
                if r%2:
                    envelope += p*d**(-(r-1))
                if p <= .5:
                    assert 2**(-r-2)*envelope <= proxy <= 2**r*envelope
                # The centered score has exactly linear mean and constant second moment.
                theta, e1, e2 = .43, 0., 0.
                for m in range(r+1):
                    w = comb(r,m)*p**(r-m)*(1-p)**m
                    P, b = receiver(d,m)
                    for y in (-1,1):
                        prob = w*P*(1+theta*b*y)/2
                        e1 += prob*b*y
                        e2 += prob*b*b
                assert isclose(e1,theta*lower,rel_tol=2e-8) and isclose(e2,lower,rel_tol=1e-12)
    print('Flagged posteriors, erased records, hidden normalizer readout, ordinary scores, and Haar support gaps passed.')
    for p in (0.,1/4096,.01,1/64,.1):
        lower, upper, _ = information(64,3,p)
        print(f'd=64 r=3 p={p:.8f}  attained FI={lower:.8g}  upper FI={upper:.8g}')


if __name__ == '__main__':
    main()
