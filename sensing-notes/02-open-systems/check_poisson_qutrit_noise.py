"""Hidden qutrit jump direction: exact orbit reduction and finite decisions."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, cos, exp, factorial, log, pi, prod, sin, sqrt


POINTS = list(product(range(3),repeat=2))
SL = [(a,b,c,d) for a,b,c,d in product(range(3),repeat=4) if (a*d-b*c)%3==1]
D_LO, D_HI = F(7886737,10**7),F(788718,10**6)


def det(u,v):
    return (u[0]*v[1]-u[1]*v[0])%3


def signature(u,v):
    return (0,1,-1)[det(u,v)]


def orbit(word):
    return min(tuple(((a*x+b*y)%3,(c*x+d*y)%3) for x,y in word) for a,b,c,d in SL)


def reflected(v):
    return v[0],-v[1]%3


def third_moment(mu):
    return 3*sum(mu[u]**2*mu[v]*signature(u,v) for u,v in product(POINTS,repeat=2))


def orbit_check():
    # Asymmetric law on *all nine* Weyl kicks; the exact proof is in the note.
    masses = [11,17,2,4,3,8,7,1,6]
    mu = {v:F(n,sum(masses)) for v,n in zip(POINTS,masses)}
    gamma = defaultdict(F)
    for sign in (1,-1):
        for singleton in range(3):
            seq = [(1,0)]*3
            seq[singleton] = (0,sign%3)
            gamma[orbit(seq)] += F(sign,3)
    for length in (1,2,3):
        weight = defaultdict(F)
        for word in product(POINTS,repeat=length):
            p = F(1)
            for v in word:
                p *= mu[v]
            weight[orbit(word)] += p
            weight[orbit(tuple(reflected(v) for v in word))] -= p
        factor = third_moment(mu) if length==3 else 0
        assert all(weight[key]==factor*gamma.get(key,0) for key in weight)
    for ns in product(range(3),repeat=3):
        vs = [(1,n) for n in ns]
        for i in range(3):
            phase = sum(det(vs[i],vs[j]) for j in range(3))
            assert (phase-sum(ns))%3==0


def residue_prob(t,r):
    # Roots-of-unity filter, calibrated so r=1 dominates r=2 at small t.
    return (1+2*exp(-1.5*t)*cos(sqrt(3)*t/2-2*pi*r/3))/3


def residue_intervals(t):
    # Normalization cancels exp(-t). Bound the remaining positive power series.
    terms=[t**k/factorial(k) for k in range(41)]
    tail=terms[-1]*(t/41)/(1-t/42)
    assert 0<=t<1
    total=sum(terms)
    grid=10**14
    out=[]
    for r in range(3):
        mass=sum(terms[r::3])
        lo,hi=mass/(total+tail),(mass+tail)/total
        out.append((F(lo*grid//1,grid),F(-(-hi*grid//1),grid)))
    return out


def success(n,good,bad):
    # Effective ± votes and neutral trits; monotone in good, antitone in bad.
    zero=1-good-bad
    total=F(0)
    for k in range(n+1):
        parity=sum(comb(k,j)*good**j*bad**(k-j)*(F(1,2) if 2*j==k else 1)
                   for j in range((k+1)//2,k+1))
        total += comb(n,k)*zero**(n-k)*parity
    return total


def finite_bounds(lam,n):
    q=residue_intervals(3*lam)
    def bounds(m):
        return success(m,q[1][0],q[2][1]),success(m,q[1][1],q[2][0])
    prev,cur=bounds(n-1),bounds(n)
    ordinary=(1-D_HI)*prev[1]+D_HI*cur[1]
    return prev,cur,ordinary


def test():
    orbit_check()
    for lam in (.15,.2,pi/(9*sqrt(3)),1.2):
        q=[residue_prob(3*lam,r) for r in range(3)]
        mu={v:(residue_prob(lam,v[1]) if v[0]==1 else 0) for v in POINTS}
        j=q[1]-q[2]
        assert abs(third_moment(mu)-j)<1e-14
        assert abs(j-2*exp(-4.5*lam)*sin(3*sqrt(3)*lam/2)/sqrt(3))<1e-14
    mu={v:residue_prob(1.0,v[0])*residue_prob(.25,v[1]) for v in POINTS}
    assert abs(third_moment(mu)-.0284736057057)<1e-12
    q=residue_intervals(F(3,5))
    j_lo,j_hi=q[1][0]-q[2][1],q[1][1]-q[2][0]
    print(f"mean .20 per source: cyclic {float((1+j_lo)/2):.9f}, "
          f"ordered upper {float((1+j_hi*D_HI)/2):.9f}, cyclic at eta*V=.81 "
          f"{float((1+j_lo*F(81,100))/2):.9f}")
    label=[residue_prob(.2,r) for r in range(3)]
    known=.5*sum(max(prod(label[i] for i in word),prod(label[-i%3] for i in word))
                 for word in product(range(3),repeat=3))
    assert .68408063<known<.68408064
    for contrast,expected in [(1,.4423568),(.81,.3487764)]:
        threshold=-log(1-contrast*float(j_lo))/.6
        assert abs(threshold-expected)<1e-7
    print(f"calibrated per-slot readout success {known:.9f}")
    omega=complex(-.5,sqrt(3)/2)
    def shared_stat(r):
        t=.2*(1-r)
        groups=[0j]*3
        for n1,n2,n3 in product(range(3),repeat=3):
            p=prod(residue_prob(t,k) for k in (n1,n2,n3))
            groups[(n1+n2+n3)%3] += p*omega**((n2+2*n3)%3)
        assert abs(groups[1])+abs(groups[2]) < 4e-15
        damp=sum(abs(v)**2 for v in groups)
        assert abs(damp-exp(-6*t))<2e-15
        return damp*2/sqrt(3)*exp(-4.5*.2*r)*sin(3*sqrt(3)*.2*r/2)
    for r in (0,.5,.9,.975,.98,1):
        j=shared_stat(r)
        assert (.81*j>float(j_hi*D_HI))==(r>=.98)
        print(f"same jump fraction {r:.3f}, cyclic at eta*V=.81: {(1+.81*j)/2:.9f}")
    for lam,n in [(F(3,20),17),(F(1,5),20)]:
        prev,cur,ordinary=finite_bounds(lam,n)
        assert prev[1]<F(19,20)<cur[0]
        if n==17:
            assert ordinary<F(19,20)
        print(f"mean {float(lam):.2f}, ideal cyclic {n-1} triples <= {float(prev[1]):.9f}, "
              f"{n} >= {float(cur[0]):.9f}, ideal chronological {n} <= {float(ordinary):.9f}")
    # Positive and negative wrapped-Poisson differences handle unequal dwells.
    def direction_interval(t1,t2):
        p,q = residue_intervals(t1),residue_intervals(t2)
        lo=hi=F(0)
        for r in range(3):
            for s in range(3):
                sign=(0,1,-1)[(s-r)%3]
                lower,upper=p[r][0]*q[s][0],p[r][1]*q[s][1]
                lo += lower if sign==1 else -upper if sign==-1 else 0
                hi += upper if sign==1 else -lower if sign==-1 else 0
        return lo,hi
    sqrt3_lo=F(1732050807568877,10**15)
    assert sqrt3_lo**2<3<(sqrt3_lo+F(1,10**15))**2
    jlo,_=direction_interval(F(3,100),F(57,100))
    _,jmax_hi=direction_interval(F(0),F(3,5))
    routed=F(1,2)+F(81,100)*sqrt3_lo*jlo/4
    ord_upper=(1+jmax_hi/sqrt3_lo)/2
    assert routed>F(574227,10**6)>F(567294,10**6)>ord_upper
    print(f"two positive dwells (0.03,0.57), noisy switch >= {float(routed):.9f}, "
          f"best ordinary at total <=.60 <= {float(ord_upper):.9f}")
    shorter,_=direction_interval(F(24,1000),F(576,1000))
    per_contact=F(1,2)+F(9,10)**3*sqrt3_lo*shorter/4
    assert per_contact>F(568176,10**6)>ord_upper
    print(f"90% survival at each contact, 90% measured visibility, 4%/96% split: "
          f"routed success >= {float(per_contact):.9f}")


if __name__=="__main__":
    test()
