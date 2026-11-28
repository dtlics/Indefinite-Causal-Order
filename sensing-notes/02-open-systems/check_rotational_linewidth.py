"""Exact dephasing-process certificate and finite rotor checks. Python standard library."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import sys

# Reuse exact sparse matrices from the notebook's optical angular benchmark.
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"03-models"))
from check_elliptical_filter_axes import Matrix, carry, embed, eye, permute, symmetric


def gauge(q,t):
    trip=symmetric(2)
    scalar=eye(4)-trip
    pair=trip.kron(trip)
    p1=F(1,2)*pair @ (eye(16)-permute([2,3,0,1]))
    p2=symmetric(4)
    p0=pair-p1-p2
    hi=symmetric(3)
    lo=trip.kron(eye(2))-hi
    other=eye(8)-hi-lo
    t3=F(3,16)*hi+F(3,8)*lo+F(1,4)*other
    ti=F(16,3)*hi+F(8,3)*lo+4*other
    assert t3 @ ti == eye(8) and t3.trace_last(2)==F(1,2)*eye(4)
    assert p1 @ ti.kron(eye(2)) @ p1 == F(32,9)*p1
    # T >= (9/32)P1 follows by the congruence T^(-1/2) E T^(-1/2).
    r=F(9,32)*ti.kron(eye(2)) @ p1
    u=r-p1
    assert not (p1 @ u) and u.transpose() @ u == F(1,8)*p1
    assert (r @ r.transpose()).trace_last(2)==F(9,16)*trip.kron(eye(2))
    assert p0.trace_last(2)==F(1,2)*lo
    assert p1.trace_last(2)==F(1,4)*hi+lo
    assert p2.trace_last(2)==F(5,4)*hi
    k=2*q*q/3
    sectors=[scalar.kron(scalar),trip.kron(scalar)+scalar.kron(trip),p0,p1,p2]
    weights=[4*(1-q)**2,4*q*(1-q)/3,2*k*(1-t),k*t,k*(4-t)/5]
    j=sum((v*p for v,p in zip(weights,sectors)),0*eye(16))
    ji=sum((1/v*p for v,p in zip(weights,sectors)),0*eye(16))
    assert j @ ji == eye(16)
    dj=k*(-2*p0+p1-F(1,5)*p2)
    direction=F(1,2)*(dj+k*(u-u.transpose()))
    assert direction+direction.transpose()==dj and not direction.trace_last(2)
    h=4*direction @ ji @ direction.transpose()
    c0,c1,c2=2*k/(1-t),q**3/(24*(1-q)), k/(5*(4-t))
    assert h==(k/t)*r @ r.transpose()+c0*p0+c1*p1+c2*p2
    high=F(9,16)*k/t+c1/4+5*c2/4
    low=F(9,16)*k/t+c0/2+c1
    assert h.trace_last(2)==high*hi+low*lo and low>=high
    assert trip.trace_last(2)==F(3,2)*eye(2)
    assert 3*low/2==q*q*(F(9,16)/t+1/(1-t)+q/(16*(1-q)))
    assert F(9,32)*3*k*t==F(9,16)*q*q*t


def bypass(a,t):
    """Full spin-plus-vacuum certificate for phase-stable bypass, q=1-a^2."""
    q=1-a*a
    trip=symmetric(2); pair=trip.kron(trip)
    odd=F(1,2)*pair @ (eye(16)-permute([2,3,0,1]))
    sing=pair-odd-symmetric(4)
    hi=symmetric(3); lo=trip.kron(eye(2))-hi
    inv=F(16,3)*hi+F(8,3)*lo+4*(eye(8)-hi-lo)
    correction=F(9,32)*inv.kron(eye(2)) @ odd-odd
    e2,e3,e4=embed(2),embed(3),embed(4)
    lift=e2+Matrix(9,4,{(8,1):1/(2*a),(8,2):-1/(2*a)})
    r=e2.kron(lift) @ (odd+correction) @ e4.transpose()
    p0,p1,p2=[carry(e4,p) for p in (sing,odd,symmetric(4))]
    trip3=carry(e2,trip)
    high,low=carry(e3,hi),carry(e3,lo)
    vacuum=Matrix(3,3,{(2,2):1})
    h=Matrix(9,1,{(1,0):a,(3,0):-a,(8,0):1})
    h2=h @ h.transpose()
    hs=F(1,1)/(1+2*a*a)*h2
    scalar=hs.kron(hs)
    mixed=hs.kron(trip3)+trip3.kron(hs)
    k=2*q*q/3
    sectors=[scalar,mixed,p0,p1,p2]
    weights=[(1+2*a*a)**2,(1+2*a*a)*2*q/3,2*k*(1-t),k*t,k*(4-t)/5]
    j=sum((v*p for v,p in zip(weights,sectors)),0*eye(81))
    ji=sum((1/v*p for v,p in zip(weights,sectors)),0*eye(81))
    assert j @ ji @ j==j
    u=r-p1
    assert not (u-u.transpose()).trace_last(3)
    rr=r @ r.transpose()
    assert rr.trace_last(3)==F(9,16)*(high+low)+1/(16*a*a)*trip3.kron(vacuum)
    assert 1/(16*a*a)<=F(9,16)
    dj=k*(-2*p0+p1-F(1,5)*p2)
    direction=F(1,2)*(dj+k*(u-u.transpose()))
    assert not direction.trace_last(3) and direction @ ji @ j == direction
    cost=4*direction @ ji @ direction.transpose()
    c0,c1,c2=2*k/(1-t),q**3/(24*(1-q)),k/(5*(4-t))
    assert cost==(k/t)*rr+c0*p0+c1*p1+c2*p2
    assert trip3.trace_last(3)==F(3,2)*(eye(3)-vacuum)


def switch_info(q,t,visibility):
    high,low=(1+visibility)/2,(1-visibility)/2
    def read(v):
        return [v[0],high*v[1]+low*v[2],low*v[1]+high*v[2]]
    p=read([(1-q)**2+q*q*(1-t),2*q*(1-q),q*q*t])
    dt=read([-q*q,0,q*q])
    dq=read([-2*(1-q)+2*q*(1-t),2*(1-2*q),2*q*t])
    def inner(a,b):
        return sum(x*y/z for x,y,z in zip(a,b,p))
    return inner(dt,dt)-inner(dt,dq)**2/inner(dq,dq)


def rank1_probability(q,r2,r4):
    m2=(1+2*r2)/3
    m4=(7+20*r2+8*r4)/35
    i=(1-q)**2
    return F(4,3)*(i*(1-i)+q*q*(1-2*i+q*q)*m2-2*q**4*m4)


def validate_mark_mixture():
    from itertools import product
    for q in (F(1,5),F(4,5),F(1)):
        for c in (F(0),F(3,5),F(1)):
            # Coordinates n,m are in the real x-z plane. C's vector is i(m x n).
            sn=(1-float(c)**2)**.5
            forms=[(1,[0,0,0]),(0,[0,0,1]),(0,[sn,0,float(c)]),(float(c),[0,-1j*sn,0])]
            wt=[(1-q)**2,q*(1-q),q*(1-q),q*q]
            direct=0.
            for i,j in product(range(4),repeat=2):
                a,x=forms[i]; b,y=forms[j]
                direct+=float(wt[i]*wt[j])*2/3*sum(abs(a*v+b*u)**2 for u,v in zip(x,y))
            p2=(3*c*c-1)/2; p4=(35*c**4-30*c*c+3)/8
            assert abs(direct-float(rank1_probability(q,p2,p4)))<3e-14


if __name__=="__main__":
    for q,t in ((F(1,20),F(1,4)),(F(1,4),F(1,15)),(F(17,21),F(3,5))):
        gauge(q,t)
    for a in (F(1,2),F(5,6),F(7,8),F(9,10)):
        bypass(a,F(1,15))
    q=F(1,4)
    r=F(9,10)
    t=F(2,3)*(1-r)
    # x=ln(10/9)=2 atanh(1/19), positive Taylor remainder.
    y=F(1,19)
    xlo=2*sum(y**(2*i+1)/(2*i+1) for i in range(12))
    xhi=xlo+2*y**25/(25*(1-y*y))
    ceiling=F(3,8)*q*q
    for v in (F(1),F(199,200)):
        ft=switch_info(q,t,v)
        per_lag=F(4,9)*xlo*r*r*ft
        h=F(1,100)
        with_reset=per_lag*xlo/(xhi+h)
        print("q=1/4, C2=.9, V=",float(v),"Gamma * FI/time >=",float(per_lag),
              "ordinary <=",float(ceiling),"ratio >=",float(per_lag/ceiling),
              "with Gamma * switch-only reset=.01 >=",float(with_reset/ceiling))
        assert per_lag>ceiling and with_reset>ceiling
    validate_mark_mixture()
    r=F(5,6)**3
    diffusion=rank1_probability(F(1),r,F(5,6)**10)
    refresh=rank1_probability(F(1),r,r)
    def alarm(p):
        return sum(comb(21,k)*p**k*(1-p)**(21-k) for k in range(6,22))
    miss,fa=1-alarm(diffusion),alarm(refresh)
    assert diffusion==F(40086311,99202320) and refresh==F(182,1215)
    assert max(miss,fa)<F(9,100)
    print("Four contacts, 21 fresh packets: diffusion/renewal bin probabilities:",
          float(diffusion),float(refresh),"false alarm/miss",float(fa),float(miss))

