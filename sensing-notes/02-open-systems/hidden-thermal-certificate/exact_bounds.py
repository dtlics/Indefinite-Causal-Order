"""Exact fixed-order bracket and bare-switch value for a hidden-axis GAD pair.

Use Python >=3.8. Only regular_bounds.json (same directory) and the standard
library are needed. Gamma=3/4 and r=(1-2p)^2=1/4.
"""
from fractions import Fraction as F
from itertools import product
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

def model():
    i=eye(2); g=F(3,4); s=F(1,2); r=F(1,4); b=1-g-s
    # Real factors for Pauli X,Y/i,Z. Every surviving term has an even
    # number of Y's, hence simply a factor +1 or -1 from its phase.
    p=[[[0,1],[1,0]],[[0,-1],[1,0]],[[1,0],[0,-1]]]
    v={(a,b):kron(trans(p[a]),p[b]) for a,b in product(range(3),repeat=2)}
    su=add(*(scale(v[a,a],(-1)**int(a==1)) for a in range(3)))
    av=scale(su,F(1,6))
    c=scale(add(eye(4),scale(su,s)),F(1,2))
    j=add(kron(c,c),scale(add(kron(av,c),kron(c,av)),b))
    for a,h,k,l in product(range(3),repeat=4):
        mult=int(a==h and k==l)+int(a==k and h==l)+int(a==l and h==k)
        if mult:
            phase=(-1)**((a,h,k,l).count(1)//2)
            j=add(j,scale(kron(v[a,h],v[k,l]),b*b*phase*mult/60))
    z=[kron(i,pauli) for pauli in p]
    d=scale(add(*(scale(kron(q,q),(-1)**int(a==1)) for a,q in enumerate(z))),g*g/12)
    return add(j,scale(d,r)),d

def main():
    j,d=model()
    pos(j)
    data=json.loads(Path(__file__).with_name("regular_bounds.json").read_text())
    def read(name,n,skew=False):
        m=scale(eye(n),0)
        for i,k,v in data[name]:
            m[i][k]=F(v,data["scale"])
            m[k][i]=-m[i][k] if skew else m[i][k]
        return m
    # General adaptive two-slot purified-tester upper bound.
    q=add(scale(d,F(1,2)),read("gauge",16,True))
    assert add(q,trans(q))==d
    y=read("Y",4)
    h=scale(mm(mm(q,inv(j)),trans(q)),4)
    pos(add(kron(y,eye(2)),scale(trlast(h),-1)))
    upper=F(19263634,10**8)
    pos(add(scale(eye(2),upper),scale(trlast(y),-1)))
    # Deterministic feasible tester and a quadratic SLD variational witness.
    # With W=sqrt(T) L sqrt(T),  F >= 2 Tr(dJ W) - Tr(J W T^-1 W).
    s=read("S",8)
    correction=add(scale(eye(4),F(1,2)),scale(trlast(s),-1))
    s=add(s,kron(correction,scale(eye(2),F(1,2))))
    pos(s)
    assert trlast(s)==scale(eye(4),F(1,2))
    t=kron(s,eye(2)); w=read("W",16)
    assert trace(mm(t,j))==1 and trace(mm(t,d))==0
    value=2*trace(mm(d,w))-trace(mm(mm(mm(j,w),inv(t)),w))
    lower=F(19263632,10**8)
    assert value>lower
    g=F(3,4); r=F(1,4)
    ident=(2-g)**2/4
    minus=g*g*(1-r)/8+g*F(1,2)**2/4
    switch=g**4/64*(1/minus+1/(1-minus-ident))
    assert upper>value>lower>switch
    print(f"Exact one-pair ordered bracket: [{lower}, {upper}]")
    print(f"Decimal bracket: [{float(lower):.8f}, {float(upper):.8f}]")
    print(f"Exact optimized bare switch: {switch} = {float(switch):.10f}")

if __name__=="__main__":
    main()
