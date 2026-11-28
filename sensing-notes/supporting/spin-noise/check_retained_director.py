"""Exact null-subspace measurement for the retained Bell target and route."""

from fractions import Fraction as F
from math import comb, factorial


def complete_h(m, spectrum):
    h = [F(1)] + [F(0)]*m
    for v in spectrum:
        for i in range(1, m+1):
            h[i] += v*h[i-1]
    return h


def miss(N, f, g, spectrum):
    return sum(comb(N,m)*f**m*g**(N-m)*h for m,h in enumerate(complete_h(N,spectrum)))


def sinc_envelope():
    x = F(112,25)
    def trig_bounds(offset):
        value = sum((-1)**j*x**(2*j+offset)/factorial(2*j+offset) for j in range(20))
        return value, value + x**(40+offset)/factorial(40+offset)
    sinlo, _ = trig_bounds(1)
    _, coshi = trig_bounds(0)
    assert -x*coshi+sinlo > 0
    assert (1+x*x)*F(218,1000)**2 > 1
    # Beyond 3pi/2 the elementary 1/x bound already suffices.
    assert F(2,3)/F(314,100) < F(218,1000)


def check():
    sinc_envelope()
    q, s = F(3,4), F(1,16)
    z, f = 1-s, 2*q*(1-q)
    v1, v2 = F(218,1000), F(16,100)
    L = z+s*z*v1**2/(z-s*(1+v2)/2)
    purity_hi = z*z+s*s*(1+v2*v2)/2+2*s*z*v1*v1
    dark_lo = q*q*(1-purity_hi)
    g = 1-f-dark_lo
    ordinary = miss(68,q,1-q,(L,1-L))
    routed = miss(34,f,g,(L,1-L))
    assert ordinary < F(4812,10**5) and routed < F(4993,10**5)
    print(f"One slow period, all frequencies: 34-pair misses <= {float(routed):.10f} routed, "
          f"{float(ordinary):.10f} ordinary")
    spec = (z,s/2,s/2)
    geometry = 2*s-3*s*s/2
    for n in (1,5,6,10,32,33,65):
        base = miss(2*n,q,1-q,spec)
        iid = miss(n,f,1-f-q*q*geometry,spec)
        differ = miss(n,f,1-f-q*q*geometry*F(33,32),spec)
        if n == 1:
            assert 1-iid == 2*(1-base)
        if n == 32:
            assert base < F(1,20) < iid and differ < F(1,20)
        if n <= 6:
            assert (iid < base) == (n<6)
        if n in (5,6,32,33):
            print(f"{n} pairs, harmonic-bank misses: ordinary iid {float(base):.9f}, "
                  f"switch iid {float(iid):.9f}, switch distinct phases {float(differ):.9f}")
    g = 1-f-q*q*geometry
    assert g+f*z - (1-q+q*z)**2 == q*q*2*(s/2)**2


if __name__ == "__main__":
    check()
