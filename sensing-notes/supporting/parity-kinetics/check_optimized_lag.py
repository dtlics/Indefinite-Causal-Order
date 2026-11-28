"""Rational all-delay certificates for a masked bit-flip ring; no packages required.

K=8, b=1/2, total single-spin flip rate gamma=1, each edge rate kappa=10.
The receiver receives the entire noisy terminal bit string. Time may be
chosen afresh on every specimen. Conditioning on the schedule gives a time-
weighted two-parameter Fisher matrix. For the nuisance-rate upper, use
the common tangent d/dgamma - (3/50)d/dkappa for every conditional time.
Along a fixed tangent the signed law derivative divided by t and the
probability law propagate by the same positive convolution. Fisher contraction
therefore makes F(t)/t^2 nonincreasing. A grid point bounds its interval by
evaluating F(t)/t^2 there and multiplying by the next grid time.
At t=0 the product-mask score is a sum of orthogonal single-site and
adjacent-pair scores, giving the explicit short-time bound below.
All Walsh weights lie in integer intervals scaled by UNIT. The alternating
series for exp(-t/4) bounds the only transcendental evaluated by the grid.
"""
from fractions import Fraction as F
from math import ceil

K=8
B=F(1,2)
KAPPA=10
UNIT=2**76
TICKS=10**7
SIZE=2**K


def ceildiv(a,b):
    return -((-a)//b)


def fwht(data):
    ans=data.copy()
    step=1
    while step<len(ans):
        for i in range(0,len(ans),2*step):
            for j in range(i,i+step):
                l=ans[j];r=ans[j+step]
                ans[j]=l+r; ans[j+step]=l-r
        step*=2
    return ans


INDICES=[]
for z in range(SIZE):
    cyclic=((z<<1)&(SIZE-1))|(z>>(K-1))
    INDICES.append((z.bit_count(),(z^cyclic).bit_count()))


def expneg(x):
    assert 0<=x<=1
    term=total=F(1)
    for k in range(1,24):
        term*=-x/k
        total+=term
    lo=total
    hi=lo-term*x/24
    return int(lo*UNIT),ceil(hi*UNIT)


def bounded_power(lo,hi,n):
    a=b=UNIT
    while n:
        if n%2:
            a=a*lo//UNIT
            b=ceildiv(b*hi,UNIT)
        lo=lo*lo//UNIT; hi=ceildiv(hi*hi,UNIT)
        n//=2
    return a,b


def coefficients(t):
    lo,hi=expneg(2*t/K)
    cache={}; centers=[];errors=[]
    for w,bd in INDICES:
        exponent=w+K*KAPPA*bd
        if exponent not in cache:
            cache[exponent]=bounded_power(lo,hi,exponent)
        a,b=cache[exponent]
        assert B==F(1,2)
        a//=2**w; b=ceildiv(b,2**w)
        center=(a+b)//2
        centers.append(center);errors.append(max(center-a,b-center))
    return centers,errors


def calcrate(t,reach,slopes):
    c,e=coefficients(t)
    pc=fwht(c);perr=sum(e)
    assert min(pc)>perr
    out=[]
    for slope in slopes:
        denom=slope.denominator*K
        weights=[slope.denominator*w-slope.numerator*K*bd for w,bd in INDICES]
        h=fwht([w*v for w,v in zip(weights,c)])
        he=sum(abs(w)*a for w,a in zip(weights,e))
        acc=sum(ceildiv((abs(v)+he)**2,p-perr) for v,p in zip(h,pc))
        out.append(4*reach*acc/(SIZE*UNIT*denom**2))
    return out


def attainable(t):
    """Outward-rounded ordinary single-lag Fisher, normalized by its exposure."""
    c,e=coefficients(t)
    pc=fwht(c); pe=sum(e)
    rows=[]
    for feature in (tuple(x[0] for x in INDICES),tuple(K*x[1] for x in INDICES)):
        h=fwht([w*v for w,v in zip(feature,c)])
        he=sum(w*v for w,v in zip(feature,e))
        rows.append([(r-he,r+he) for r in h])
    def gram(a,b):
        lo=0;hi=0
        for p,(amin,amax),(bmin,bmax) in zip(pc,rows[a],rows[b]):
            cross=[amin*bmin,amin*bmax,amax*bmin,amax*bmax]
            L,H=min(cross),max(cross)
            lo+=L//(p+pe if L>=0 else p-pe)
            hi+=ceildiv(H,p-pe if H>=0 else p+pe)
        factor=4*t/(K**2*SIZE*UNIT)
        return factor*lo,factor*hi
    diag,_=gram(0,0);lo,hi=gram(0,1);kk,_=gram(1,1)
    assert kk>0
    return diag,diag-max(abs(lo),abs(hi))**2/kk


def verify():
    slopes=[F(0),F(3,50)]
    first,last=TICKS//1000,2*TICKS
    lam=4*B**2/(1-B**2)
    early=[F(first,TICKS)*K*((F(1,K)-2*a)**2*lam+a*a*lam*lam) for a in slopes]
    # t>=2: each nontrivial non-global mode has >=2 boundaries; e>2.
    # Global mode falls as e^-2t. t*exp(-c t) decreases here for c>=4.
    tend=F(last,TICKS)
    den=1-B**K-SIZE*F(1,2)**int(4*KAPPA*tend)
    late=(4*tend/den)*(B**(2*K)/2**int(4*tend)+F(SIZE,2**int(8*KAPPA*tend)))
    upper=[max(v,late) for v in early]
    x=first
    while x<last:
        z=min(last,ceildiv(101*x,100))
        point=calcrate(F(x,TICKS),F(z,TICKS),slopes)
        upper=[max(a,b) for a,b in zip(upper,point)]
        x=z
    k_lo,_=attainable(F(15243,1000000)) # regular known-kappa design
    _,n_lo=attainable(F(1418,100000)) # single-lag profile benchmark
    print("Known kappa rate lower and all-time upper:",float(k_lo),float(upper[0]))
    print("Unknown kappa rate lower and all-time upper:",float(n_lo),float(upper[1]))
    v=F(9,10); eta=F(4,5); t=F(1,8)
    z=F(expneg(4*t)[0],UNIT)
    switch=4*t*eta*v*v*z/(1-v*v*z)
    print("Switch rate lower and ratios (known, unknown kappa):",
          float(switch),float(switch/upper[0]),float(switch/upper[1]))
    assert switch/upper[0]>526 and switch/upper[1]>1758
    assert n_lo>F(217,10**6) and upper[1]<F(220,10**6)
    assert upper[0]<F(735,10**6)


if __name__=="__main__":
    verify()

