"""Exact rational interval certificates for single-gap bosonic Davies thermometry.

Use Python >=3.8, davies_bounds.json, and the standard library.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil,floor
from pathlib import Path
import json


def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def scale(m,a): return [[a*v for v in row] for row in m]
def add(*m): return [[sum(col) for col in zip(*rows)] for rows in zip(*m)]
def trans(m): return [list(a) for a in zip(*m)]
def kron(m,n): return [[a*b for a in r for b in q] for r in m for q in n]
def mm(m,n): return [[sum(x*y for x,y in zip(r,col) if x and y) for col in zip(*n)] for r in m]
def trace(m): return sum(m[i][i] for i in range(len(m)))
def trlast(m):
    n=len(m)//2
    return [[m[2*i][2*j]+m[2*i+1][2*j+1] for j in range(n)] for i in range(n)]

def inv(m):
    n=len(m)
    a=[r+u for r,u in zip(m,eye(n))]
    for j in range(n):
        pivot=a[j][j]
        assert pivot>0
        a[j]=[F(v,pivot) for v in a[j]]
        for i in range(n):
            if i!=j and a[i][j]:
                v=a[i][j]
                a[i]=[x-v*y for x,y in zip(a[i],a[j])]
    return [row[n:] for row in a]

def pos(m):
    if m:
        assert m==trans(m) and m[0][0]>0
        pos([[m[i][j]-F(m[i][0]*m[0][j],m[0][0]) for j in range(1,len(m))]
             for i in range(1,len(m))])

def model(g,s,r,dg=0,ds=0,dr=0):
    i=eye(2); b=1-g-s
    # Real factors for Pauli X,Y/i,Z. Every surviving term has an even
    # number of Y's, hence simply a factor +1 or -1 from its phase.
    p=[[[0,1],[1,0]],[[0,-1],[1,0]],[[1,0],[0,-1]]]
    v={(a,b):kron(trans(p[a]),p[b]) for a,b in product(range(3),repeat=2)}
    su=add(*(scale(v[a,a],(-1)**int(a==1)) for a in range(3)))
    av=scale(su,F(1,6))
    c=scale(add(eye(4),scale(su,s)),F(1,2))
    dc=scale(su,F(1,2)*ds)
    k0=add(kron(av,c),kron(c,av))
    db=-dg-ds
    j=add(kron(c,c),scale(k0,b))
    dj=add(kron(c,dc),kron(dc,c),scale(k0,db),
           scale(add(kron(av,dc),kron(dc,av)),b))
    for a,h,k,l in product(range(3),repeat=4):
        mult=int(a==h and k==l)+int(a==k and h==l)+int(a==l and h==k)
        if mult:
            phase=(-1)**((a,h,k,l).count(1)//2)
            j=add(j,scale(kron(v[a,h],v[k,l]),b*b*phase*mult/60))
            dj=add(dj,scale(kron(v[a,h],v[k,l]),2*b*db*phase*mult/60))
    z=[kron(i,pauli) for pauli in p]
    d=scale(add(*(scale(kron(q,q),(-1)**int(a==1)) for a,q in enumerate(z))),F(1,12))
    return add(j,scale(d,g*g*r)),add(dj,scale(d,2*g*r*dg+g*g*dr))


def log_bounds(x,places=13):
    """Enclose log(x), x>=1, via atanh series with a geometric tail."""
    assert x>=1
    z=(x-1)/(x+1)
    total=F(0); power=z; k=0; den=10**places
    while True:
        total+=2*power/(2*k+1)
        power*=z*z; k+=1
        tail=2*power/((2*k+1)*(1-z*z))
        low=F(floor(total*den),den)
        high=F(ceil((total+tail)*den),den)
        if high-low<=F(2,den):
            return low,high


def read(entries,n,den,*,skew=False):
    m=scale(eye(n),0)
    for i,k,v in entries:
        m[i][k]=F(v,den)
        m[k][i]=-m[i][k] if skew else m[i][k]
    return m


def exact_upper(j,derivatives,witness,den,*,memory=False,precision=10**10):
    """Bound a whole convex hull of tangents at the same positive rational J.

    witness={"A":[i,j,scaled upper triangle entries], "Y":[same]}.
    All tangents must satisfy chronological homogeneous comb normalization.
    """
    a=read(witness["A"],16,den,skew=True)
    if memory:
        a=add(a,scale(kron(trlast(a),eye(2)),F(-1,2)))
    y=read(witness["Y"],4,den)
    ji=inv(j)
    for d in derivatives:
        q=add(scale(d,F(1,2)),a)
        assert add(q,trans(q))==d
        if memory:
            partial=trlast(q)
            first=scale(trlast(partial),F(1,2))
            assert partial==kron(first,eye(2))
            assert trlast(first)==scale(eye(2),0)
        h=scale(mm(mm(q,ji),trans(q)),4)
        pos(add(kron(y,eye(2)),scale(trlast(h),-1)))
    yy=trlast(y)
    bound=max(yy[i][i]+abs(yy[0][1]) for i in (0,1))
    upper=F(ceil(bound*precision)+1,precision)
    pos(add(scale(eye(2),upper),scale(yy,-1)))
    return upper


def switch_bins(g,b,r,dg,db,dr,vis=F(1)):
    s=(3-2*b*b-(1-g)**2)/4
    p=g*g*(1-r)/8+g*(2-g-2*b)/4
    ds=((1-g)*dg-2*b*db)/2
    dp=g*(1-r)*dg/4-g*g*dr/8+((2-2*g-2*b)*dg-2*g*db)/4
    p,dp=vis*p+(1-vis)*s/2,vis*dp+(1-vis)*ds/2
    return [1-s,s-p,p],[-ds,ds-dp,dp]


def minimum_fi(probs,d0,d1):
    """Exactly minimize sum (d0+z(d1-d0))²/p for z in [0,1]."""
    assert all(p>0 for p in probs)
    v=[b-a for a,b in zip(d0,d1)]
    den=sum(c*c/p for p,c in zip(probs,v))
    z=max(0,min(1,-sum(a*c/p for p,a,c in zip(probs,d0,v))/den)) if den else 0
    return sum((a+z*c)**2/p for p,a,c in zip(probs,d0,v))


def check(data):
    g,b,u=[F(data[k]) for k in ("g","B","u")]
    r=u*u
    logrange=log_bounds(1/(1-g))
    tangents=[(-(1-g)*eta,b*eta/2,2*r) for eta in logrange]
    derivs=[model(g,b,r,*der)[1] for der in tangents]
    j,_=model(g,b,r)
    den=data["den"]
    pos(j)
    ub=exact_upper(j,derivs,data["single"],den)
    ub_mem=exact_upper(j,derivs,data["multi"],den,memory=True)
    s=read(data["S"],8,den)
    correction=add(scale(eye(4),F(1,2)),scale(trlast(s),-1))
    s=add(s,kron(correction,scale(eye(2),F(1,2))))
    pos(s)
    assert trlast(s)==scale(eye(4),F(1,2))
    t=kron(s,eye(2)); w=read(data["W"],16,den)
    assert trace(mm(t,j))==1
    penalty=trace(mm(mm(mm(j,w),inv(t)),w))
    lower=min(2*trace(mm(d,w))-penalty for d in derivs)
    lb=F(floor(lower*10**10),10**10)
    assert ub>=lower
    print(f"g={g}, B={b}, u={u}: F_ord,log(u) in [{float(lb):.10f}, {float(ub):.10f}], "
          f"coherent ordinary per-pair upper {float(ub_mem):.10f}")
    temp_log_lo,_=log_bounds((1+u)/(1-u))
    conversion=((1-u*u)*temp_log_lo/(2*u))**2
    for vis in (F(1),F(19,20),F(9,10)):
        arrays=[switch_bins(g,b,r,*d,vis) for d in tangents]
        p,d0=arrays[0]; _,d1=arrays[1]
        fi=minimum_fi(p,d0,d1)
        assert fi>ub_mem
        print(f"  V={vis}: F_sw,log(u)>={float(fi):.10f}, "
              f"F_sw,log(T)>={float(fi*conversion):.10f}, "
              f"guaranteed ratio>={float(fi/ub_mem):.8f}")


if __name__=="__main__":
    for row in json.loads(Path(__file__).with_name("davies_bounds.json").read_text()):
        check(row)

