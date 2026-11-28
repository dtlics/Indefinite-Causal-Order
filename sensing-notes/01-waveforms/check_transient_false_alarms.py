"""Finite transient duration converses; all operations use the standard library."""
from math import asin, exp, expm1, log, sqrt


def best_weight(order,d,diffusion,shift):
    # x=w^2 minimizes A/(x−1)+B(x^r−1)/r.
    a=shift**2/(2*diffusion)
    b=2*diffusion/d
    lo,hi=1,2
    while (hi-1)**2*hi**(order-1)<a/b:
        hi*=2
    for _ in range(70):
        x=(lo+hi)/2
        if (x-1)**2*x**(order-1)<a/b: lo=x
        else: hi=x
    x=(lo+hi)/2
    return x,a/(x-1)+b*expm1(order*log(x))/order


def bound(p,q,d,diffusion=1,shift=1):
    # Each order evaluated is a valid certificate. The grid need not maximize it.
    opts=[]
    for i in range(1,451):
        r=1+exp(-4+i/80)
        w2,rate=best_weight(r,d,diffusion,shift)
        opts.append(((log(p)-(1-1/r)*log(q))/rate,r,w2))
    b,r,w2=max(opts)
    kl=p*log(p/q)+(1-p)*log((1-p)/(1-q))
    ang=asin(sqrt(p))-asin(sqrt(q))
    return b,4*diffusion*kl/shift**2,2*d*diffusion*ang**2/shift**2,r,w2


def self_test():
    for s in (.0001,.01,.1,1.,10.):
        for w2 in (1.01,2.,10.,100.):
            c=1+s*s/(w2-1)
            determinant=(c-1)*(c*w2-1-s*s)-s*s
            assert determinant>=-1e-7
    for d in (128,1024,1000000):
        for k in (5,100,10**6,10**30):
            a,g,b,r,w2=bound(.8,.05/k,d)
            print(f"d={d}, K={k}: tilted={a:.4f}, Gaussian={g:.4f}, "
                  f"Bures={b:.4f}, r={r:.4f}, w^2={w2:.4f}")


if __name__=="__main__":
    self_test()
