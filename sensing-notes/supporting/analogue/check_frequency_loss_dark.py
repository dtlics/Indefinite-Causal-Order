"""Certify a fixed-attempt dark-click-only decoder for fresh random half-band masks."""
from fractions import Fraction
from math import ceil, comb


SCALE = 10**14


def conditional_bounds(k, dmax):
    """Average the clipped pairwise bound over true hits, at every dark count."""
    q, r, base = k//2, k//2-1, k-1
    qp, rp, lp, two, five, seven = ([x**n for n in range(dmax+1)]
                                    for x in (q, r, base, 2, 5, 7))
    mass, ties_and_exceeds = [], []
    for n in range(dmax+1):
        row = [comb(n,i)*qp[i]*rp[n-i] for i in range(n+1)]
        mass.append(row)
        later = 0
        twice = []
        for value in reversed(row):
            twice.append(value+2*later)
            later += value
        ties_and_exceeds.append(twice[::-1])
    bounds = []
    for d in range(dmax+1):
        weighted = 0
        for u in range(d+1):
            # A~Bin(u,q/base), B~Bin(d-u,q/base) independent.
            # pair/(2*base**d) = Pr(B>A) + Pr(B=A)/2.
            pair = sum(x*y for x,y in zip(mass[u], ties_and_exceeds[d-u]))
            weighted += comb(d,u)*five[u]*two[d-u]*min(2*lp[d],(k-1)*pair)
        den = 2*lp[d]*seven[d]
        bounds.append(ceil(Fraction(SCALE*weighted, den)))
    return bounds


def error(n, bounds):
    """Upper bound; pessimistically charge unit error on the omitted dark tail."""
    denominator = 100**n
    mass = 93**n
    saved = 0
    for d, eps in enumerate(bounds):
        if d > n:
            break
        saved += (SCALE-eps)*mass
        if d < n:
            mass, rem = divmod(mass*(n-d)*7, (d+1)*93)
            assert rem == 0
    total = SCALE*denominator
    return Fraction(total-saved,total)


def verify():
    for k, n, ceiling in ((64,1089,99847902), (256,1378,99902695)):
        conditional = conditional_bounds(k,190)
        eps = error(n,conditional)
        assert eps <= Fraction(ceiling,10**9) < Fraction(1,10)
        print(f'K={k}, N={n}, maximum error <= {ceil(eps*10**9)/10**9:.9f}')


if __name__ == '__main__':
    verify()
