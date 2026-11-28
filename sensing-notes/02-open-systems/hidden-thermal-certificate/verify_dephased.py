"""Exact certificates for a hidden-axis thermal pair with independent dephasing.

Use Python >=3.8. Requires dephased_bounds.json (same directory), and only
the standard library. The estimator target r is squared bath polarization.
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

def model(g,s,r):
    i=eye(2); b=1-g-s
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

def switch(g,b,r,v=F(1)):
    a=g/4
    h=(2-g-2*b)/4
    minus=2*a*a*(1-r)+4*a*h
    surviving=(3-2*b*b-(1-g)**2)/4
    assert 0<minus<surviving
    minus=v*minus+(1-v)*surviving/2
    return (v*g*g/8)**2*(1/minus+1/(surviving-minus))

def check(data):
    g,b,r=[F(data[k]) for k in ("g","B","r")]
    j,d=model(g,b,r)
    pos(j)
    def read(entries,n,skew=False):
        m=scale(eye(n),0)
        for i,k,v in entries:
            m[i][k]=F(v,data["den"])
            m[k][i]=-m[i][k] if skew else m[i][k]
        return m
    upper={}
    for mode in ("single","multi"):
        a=read(data[mode]["A"],16,True)
        if mode=="multi":
            a=add(a,scale(kron(trlast(a),eye(2)),F(-1,2)))
        q=add(scale(d,F(1,2)),a)
        assert add(q,trans(q))==d
        if mode=="multi":
            assert trlast(q)==scale(eye(8),0)
        y=read(data[mode]["Y"],4)
        h=scale(mm(mm(q,inv(j)),trans(q)),4)
        pos(add(kron(y,eye(2)),scale(trlast(h),-1)))
        yy=trlast(y)
        bound=max(yy[i][i]+abs(yy[0][1]) for i in (0,1))
        upper[mode]=F(ceil(bound*10**13)+1,10**13)
        pos(add(scale(eye(2),upper[mode]),scale(yy,-1)))
    # Deterministic feasible tester and a quadratic SLD variational witness.
    # With W=sqrt(T) L sqrt(T),  F >= 2 Tr(dJ W) - Tr(J W T^-1 W).
    s=read(data["S"],8)
    correction=add(scale(eye(4),F(1,2)),scale(trlast(s),-1))
    s=add(s,kron(correction,scale(eye(2),F(1,2))))
    pos(s)
    assert trlast(s)==scale(eye(4),F(1,2))
    t=kron(s,eye(2)); w=read(data["W"],16)
    assert trace(mm(t,j))==1 and trace(mm(t,d))==0
    value=2*trace(mm(d,w))-trace(mm(mm(mm(j,w),inv(t)),w))
    lower=F(floor(value*10**13)-1,10**13)
    assert value>lower
    sw=switch(g,b,r)
    assert sw>upper["multi"]>=upper["single"]>value>lower
    # Exact Loewner certificate transfers the (multi-block) gauge to all r.
    delta=F(249,250) if g==F(1,50) else F(99,100)
    for endpoint in (0,1):
        end,_=model(g,b,F(endpoint))
        pos(add(end,scale(j,-delta)))
    # At these points both endpoint probabilities of the informative minus
    # outcome are below S/2, so Fisher information is smallest at r=0.
    a=g/4; h=(2-g-2*b)/4; surviving=(3-2*b*b-(1-g)**2)/4
    assert 2*a*a+4*a*h<surviving/2
    v=F(999,1000)
    ratio_all=delta*switch(g,b,F(0))/upper["multi"]
    noisy_all=delta*switch(g,b,F(0),v)/upper["multi"]
    assert ratio_all>1 and noisy_all>1
    print(f"g={g}, B={b}, r={r}, exact switch FI = {sw} ({float(sw):.10g})")
    print(f" one-pair ordered bracket [{lower}, {upper['single']}]")
    print(f" one-pair ratio >= {float(sw/upper['single']):.8f}")
    print(f" coherent-memory per-pair upper {upper['multi']}; ratio >= {float(sw/upper['multi']):.8f}")
    print(f" all r, coherent memory, ratio >= {float(ratio_all):.8f}")
    print(f" all r, V={v}, coherent memory, ratio >= {float(noisy_all):.8f}")

if __name__=="__main__":
    for row in json.loads(Path(__file__).with_name("dephased_bounds.json").read_text()):
        check(row)
