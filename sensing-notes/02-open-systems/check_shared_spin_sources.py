"""Verify the shared-spin fringe, chronological echo and finite decisions. Python 3."""
from cmath import exp
from fractions import Fraction as F
from itertools import product
from math import acos, asin, comb, cos, log, pi, sin, sqrt


def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def adj(a):
    return [[x.conjugate() for x in col] for col in zip(*a)]


def single_trace(g,h,r):
    # A about X, B about the unit axis (r,0,sqrt(1-r^2)).
    a=[[cos(g),-1j*sin(g)],[-1j*sin(g),cos(g)]]
    z=sqrt(1-r*r)
    b=[[cos(h)-1j*z*sin(h),-1j*r*sin(h)],
       [-1j*r*sin(h),cos(h)+1j*z*sin(h)]]
    w=multiply(multiply(adj(a),adj(b)),multiply(a,b))
    return (w[0][0]+w[1][1])/2


def bin_probability(n,p,lower,upper):
    return sum(comb(n,j)*p**j*(1-p)**(n-j) for j in range(lower,upper+1))


def check_spectral_laws(n,sites_a,sites_b,g,h):
    # Complete X and Z product bases on the bath, then coarse-grain each value.
    labels=list(product([0,1],repeat=n))
    def probe_value(bits,sites):
        return sum(strength*(1-2*bits[i]) for i,strength in sites.items())
    def sign(x,z):
        return (-1)**sum(a*b for a,b in zip(x,z))
    dim=len(labels)
    ax=[probe_value(x,sites_a) for x in labels]
    bz=[probe_value(z,sites_b) for z in labels]
    for av in set(ax):
        for bv in set(bz):
            # Sum Tr(P^X_x Q^Z_z)/dim over coincident eigenvalue classes.
            joint=sum(F(sign(x,z)**2,dim**2) for k,x in enumerate(labels) if ax[k]==av
                      for l,z in enumerate(labels) if bz[l]==bv)
            assert joint==F(ax.count(av)*bz.count(bv),dim**2)
    echo=0j
    for i,x in enumerate(labels):
        for j,y in enumerate(labels):
            amplitude=sum(sign(y,z)*exp(-1j*h*bz[k])*sign(x,z)
                          for k,z in enumerate(labels))/dim
            echo+=abs(amplitude)**2*exp(1j*g*(ax[j]-ax[i]))/dim
    vis=1.
    for i in set(sites_a)&set(sites_b):
        vis*=1-2*sin(g*sites_a[i])**2*sin(h*sites_b[i])**2
    assert abs(echo-vis)<1e-12
    return abs(echo-vis)


if __name__=="__main__":
    worst=0.
    for g,h,r in product((.16,.77,pi/2),(.39,.92,pi/2),(-.87,0.,.43,1.)):
        analytic=1-2*(1-r*r)*sin(g)**2*sin(h)**2
        worst=max(worst,abs(single_trace(g,h,r)-analytic))
    for g,h in ((.41,.73),(.75,1.31),(pi/4,pi/2)):
        for b in ({2:3,3:1},{1:1,3:3},{0:3,1:1}):
            worst=max(worst,check_spectral_laws(4,{0:2,1:1},b,g,h))
    assert worst<1e-12
    print(f"Direct SU(2) fringes, coarse spectral laws, and three-contact echo agree to {worst:.2e}.")

    n=11
    fp=bin_probability(n,F(1,20),3,n)
    miss=bin_probability(n,F(1,2),0,2)
    print(f"Presence in 11 trials: false positive {float(fp):.9f}, worst miss {float(miss):.9f}.")
    assert fp<F(153,10000) and miss<F(328,10000)

    n=160
    ranges=[(0,19),(126,160),(20,45),(85,125),(46,84)]
    v,c=F(9,10),F(-77,100)
    scores=[bin_probability(n,(1-v*c**m)/2,*ranges[m]) for m in range(5)]
    assert min(scores)>F(9344,10000)
    print("Exact count success for m=0,...,4:",*[f"{float(p):.8f}" for p in scores])
    print(f"Minimum equal-rate total pulse area for c=-0.77: {2*asin(float((1-c)/2)**.25):.8f}.")

    # Each nominal area may drift by 10%; the local dot product is at most .05.
    lower=(1-.05**2)*sin(.9*pi/4)**2*sin(.9*pi/2)**2
    upper=sin(1.1*pi/4)**2
    bound=max(abs(1-2*lower),abs(1-2*upper))
    assert bound<.18
    robust_p=(1-F(9,10)*F(18,100))/2
    robust_miss=bin_probability(13,robust_p,0,2)
    robust_fp=bin_probability(13,F(1,20),3,13)
    assert robust_miss<F(44,1000) and robust_fp<F(246,10000)
    print(f"Robust 13-trial presence test: false positive {float(robust_fp):.8f}, worst miss <= {float(robust_miss):.8f}.")
    for i in range(5):  # four known strengths 1,2,4,8, or no shared nucleus
        decoded=None
        for j in range(4):
            v=cos(pi*2**(i-j)) if i<4 else 1.
            if j<=i:
                assert abs(abs(v)-1)<1e-12
            if v<-.99999999999:
                decoded=j
                break
        assert decoded==(i if i<4 else None)
    print("Four candidate couplings and the no-overlap case are identified by the ideal sequential filter.")
