"""Robust eight-pair ROC with rare multiphoton occupations. Python 3.8+ stdlib."""
from fractions import Fraction as F
from math import ceil, isqrt, log, log1p, sqrt
from random import Random


UNIT = 10**22
N = 8
A = 1-(1-F(1,800))**N
B = 1-(1-(F(1,800)+F(99,100*64)))**N


def upper_sqrt(x):
    n = isqrt(x.numerator*UNIT**2//x.denominator)
    return F(n + (n*n*x.denominator < x.numerator*UNIT**2), UNIT)


def ordinary(alpha):
    return alpha+F(1,12)*(upper_sqrt(F(27,32))+upper_sqrt(F(3,2)*alpha))**2+28*F(9,384)**2


def coherent(e0,e1):
    return (upper_sqrt(ordinary((upper_sqrt(A)+upper_sqrt(e0))**2))+upper_sqrt(e1))**2


def flagged(q):
    return q+(1-q)*ordinary(A/(1-q))


def independent_skips(r):
    # The switch skips each flagged pair, while every fault batch grants
    # unrestricted power to the ordinary receiver.
    g=(1-r)**8
    alpha=1-(1-(1-r)*F(1,800))**8
    power=1-(1-(1-r)*(F(1,800)+F(99,6400)))**8
    return 1-g+g*ordinary(alpha/g),power


def floor_at(x,d):
    unit = 10**d
    return float(F(int(x*unit),unit))


def ceil_at(x,d):
    return float(F(ceil(x*10**d),10**d))


def cutoff(fn,hi=F(1,20)):
    lo=F(0)
    for _ in range(65):
        mid=(lo+hi)/2
        if fn(mid)<0:
            lo=mid
        else:
            hi=mid
    return floor_at(lo,12)


def inner(x,y):
    return sum(a.conjugate()*b for a,b in zip(x,y))


def check_projections():
    rng=Random(115)
    psi=[1+0j]+[0j]*8
    for _ in range(12):
        v=psi.copy()
        excess=0.
        for _ in range(16):
            epsilon=10**rng.uniform(-8,-2)
            direction=[complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in range(8)]
            length=sqrt(inner(direction,direction).real)
            q=[sqrt(epsilon)]+[z*sqrt(1-epsilon)/length for z in direction]
            residual=inner(q,v)
            v=[x-y*residual for x,y in zip(v,q)]
            excess+=abs(inner(q,psi))**2
        diff=[x-y for x,y in zip(psi,v)]
        assert inner(diff,diff).real <= excess+1e-12
        for q in (psi,[1/sqrt(2),1j/sqrt(2)]+[0]*7):
            assert abs(abs(inner(q,psi))-abs(inner(q,v))) <= sqrt(excess)+1e-12


if __name__=="__main__":
    check_projections()
    base=ordinary(A)
    assert float(B)>0.12617983604 and base<F(115604,10**6)
    print("Reference alpha, switch power lower, ordinary upper:",
          ceil_at(A,12),floor_at(B,12),ceil_at(base,12))
    q,E = F(1,100),F(1,20000)
    assert flagged(q)<B and coherent(E,E)<B
    print("Independent flagged q=.01, ordinary upper",ceil_at(flagged(q),12))
    print("Measured coherent E0=E1=.00005, ordinary upper",ceil_at(coherent(E,E),12))
    print("Sufficient thresholds (rounded down):")
    for name,fn in (
        ("ordinary independent flagged batch",lambda x:flagged(x)-B),
        ("both: switch aborts entire flagged batch",lambda x:x+(1-x)*base-(1-x)*B),
        ("correlated flags coupled to default settings",lambda x:x+ordinary(A+x)-B),
        ("coherent expected exceedance sum per hypothesis",lambda x:coherent(x,x)-B),
        ("both sources, calibrated cutoff branch on switch",lambda x:coherent(4*x,4*x)-B),
        ("independent pair flags on both, switch skips flagged pair",lambda x:independent_skips(x)[0]-independent_skips(x)[1])):
        print(name,cutoff(fn))
    cutoff_example=F(5,10**6)
    coincidence=F(8,10)**2*cutoff_example/2
    n=ceil(log(.025)/log1p(-float(coincidence)))
    assert (1-float(coincidence))**n <= .025
    print("Zero-coincidence randomized audits per hypothesis (97.5% each):",n)
