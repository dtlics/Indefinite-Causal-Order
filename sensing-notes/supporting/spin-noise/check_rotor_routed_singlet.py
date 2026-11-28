"""Forward-only two-photon routing and parallel qutrit receivers for axial records.

Run with Python 3, with the sparse matrix helper in the same sensing-notes package.
"""
from fractions import Fraction as F
from itertools import product
from math import sqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'03-models'))
from check_elliptical_filter_axes import Matrix,embed,eye,permute,symmetric


def pulse(axis, sign, q):
    a,b,c=axis
    p=sqrt(1-q)
    r=-1j*sign*sqrt(q)
    return ((p+r*c,r*(a-1j*b)),(r*(a+1j*b),p-r*c))


def act(state,u,wing):
    if wing==0:
        return [sum(u[a][i]*state[2*i+b] for i in range(2))
                for a,b in product(range(2),repeat=2)]
    return [sum(u[b][i]*state[2*a+i] for i in range(2))
            for a,b in product(range(2),repeat=2)]


def direct(n,m,q,sign_correlation=1):
    sing=[0,1/sqrt(2),-1/sqrt(2),0]
    probs=[0.]*4
    for ea,eb,ec in product((-1,1),repeat=3):
        weight=(1+sign_correlation*eb*ec)/8
        after=act(sing,pulse(n,ea,q),0)
        u=pulse(m,eb,q)
        left,right=act(after,u,0),act(after,pulse(m,ec,q),1)
        for i,sign in enumerate((1,-1)):
            v=[(a+sign*b)/2 for a,b in zip(left,right)]
            scalar=abs(sum(c*z for c,z in zip(sing,v)))**2
            probs[i]+=weight*scalar
            probs[2+i]+=weight*(sum(abs(z)**2 for z in v)-scalar)
    return probs


def routed(q,t,sign_correlation=1):
    hi,lo=(1+sign_correlation)/2,(1-sign_correlation)/2
    p=1-q
    return (p*p+lo*q*q*(1-t),hi*q*q*(1-t),
            q*p+lo*q*p+hi*q*q*t,hi*q*p+lo*q*q*t)


def fi_route(q,t):
    return q*q/((1-t)*(1-q+q*t))


def fi_switch(q,t):
    p=1-q
    return q*q*(p*p+q*q)/(t*(p*p+q*q*(1-t)))


def occupancy(s,x,y,f,g,c2):
    # x is singlet probability; y/3 is the eigenvalue on each incoming triplet.
    # f/4 is the eigenvalue on each sector with exactly one occupied input.
    e=y/3
    sing_w=F(3,4) if s==0 else F(1,2)
    extra=f/(4*c2)+g/(4*c2*c2) if s==0 else f/(8*c2)
    r=e+(x-e)*(1-sing_w)+extra
    d=e+(x-e)*sing_w
    return r,d,x-e,sing_w*(1-sing_w)


def parallel_value_gradient(q,t,weights):
    # Homogeneous concave function. Any tangent gives a certified upper bound
    # over the complete probability simplex, including coherent vacuum selectors.
    dq=2*q*q/15
    value=F(5,3)*weights[1]*dq/(4-t)
    grad=[F(0),F(5,3)*dq/(4-t),F(0),F(0)]
    sectors=((1,4*(1-q)**2,4*q*q*(1-t)/3,-4*q*q/3),
             (3,4*q*(1-q)/3,2*q*q*t/3,2*q*q/3))
    for sector,(mult,a,b,db) in enumerate(sectors):
        r,d,h,k=occupancy(sector,*weights,1-q)
        z=a*r+b*d
        factor=mult*db**2/b
        value+=factor*(d-a*k*h*h/z)
        for i in range(4):
            unit=[F(int(j==i)) for j in range(4)]
            dr,dd,dh,_=occupancy(sector,*unit,1-q)
            grad[i]+=factor*(dd-a*k*(2*h*dh*z-h*h*(a*dr+b*dd))/z**2)
    assert sum(x*y for x,y in zip(weights,grad))==value
    return value,grad


def check_sectors(c):
    # Physical input order Ai,Bi; process order Ai,Ao,Bi,Bo, with vacuum=2.
    e2=embed(2)
    trip=symmetric(2); sing=eye(4)-trip
    xa,xe,xf,xg=F(1,4),F(9,20),F(1,5),F(1,10)
    rho=e2@(xa*sing+(xe/3)*trip)@e2.transpose()
    onevac=Matrix(9,9,{(i,i):xf/4 for i in (2,5,6,7)})
    rho+=onevac+Matrix(9,9,{(8,8):xg})
    data={}
    for (ij,kl),v in rho.items():
        i,j=divmod(ij,3); k,l=divmod(kl,3)
        for ao,bo in product(range(3),repeat=2):
            data[((3*i+ao)*9+3*j+bo,(3*k+ao)*9+3*l+bo)]=v
    tester=Matrix(81,81,data)
    lift=e2+Matrix(9,4,{(8,1):1/(2*c),(8,2):-1/(2*c)})
    both_lift=lift.kron(lift)
    T=both_lift.transpose()@tester@both_lift
    swap=permute([2,3,0,1])
    anti=F(1,2)*(eye(16)-swap)
    p1=trip.kron(trip)@anti
    p2=symmetric(4)
    p0=trip.kron(trip)-p1-p2
    single_odd=(sing.kron(trip)+trip.kron(sing))@anti
    for sector,bright,dark in ((0,sing.kron(sing),p0),(1,single_odd,p1)):
        r,d,h,k=occupancy(sector,xa,xe,xf,xg,c*c)
        assert bright@T@bright==r*bright
        assert dark@T@dark==d*dark
        assert dark@T@bright@T@dark==k*h*h*dark
        assert not ((eye(16)-dark-bright)@T@(dark+bright))
    assert p2@T@p2==(xe/3)*p2


if __name__=='__main__':
    for n,m in [((0,0,1),(1,0,0)),((2/3,1/3,2/3),(1/3,2/3,-2/3)),
                ((1/3,2/3,-2/3),(1/3,2/3,-2/3)),
                ((2/3,1/3,2/3),(-2/3,-1/3,-2/3))]:
        t=1-sum(a*b for a,b in zip(n,m))**2
        for q in (.02,.25,.5,.94,1.):
            for chi in (-1.,-.4,0.,.7,1.):
                assert max(abs(a-b) for a,b in zip(direct(n,m,q,chi),routed(q,t,chi)))<2e-14
    for c in (F(4,5),F(1,10)):check_sectors(c)
    q=F(1,4)
    for t in [F(1,15),F(1,2)]:
        fs,fr=fi_switch(q,t),fi_route(q,t)
        p=1-q
        assert (fr>fs)==(t*t*p>(1-t)**2*(p*p+q*q))
        print(f"q=1/4, t={t}: routed F_t={float(fr):.10f}, switch F_t={float(fs):.10f}")
    x=F(374251645,10**9)
    value,grad=parallel_value_gradient(q,F(1,15),(x,1-x,F(0),F(0)))
    assert F(53291461,10**8)<value<=max(grad)<F(53291463,10**8)
    print(f"q=1/4, t=1/15, optimal parallel F_t in "
          f"[{float(value):.10f}, {float(max(grad)):.10f}]")
    print(f"crossing t={sqrt(.75**2+.25**2)/(sqrt(.75)+sqrt(.75**2+.25**2)):.10f}")
