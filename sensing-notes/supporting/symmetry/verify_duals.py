"""Exact rational verification of ordinary unambiguous spin-detector upper bounds.

Uses only the Python standard library. Recouplings are rational radicals,
enclosed by integer-square-root dyadic intervals. All PSD tests use strict
rational elimination. Input JSON stores rational matrices as integer numerators.
"""
from fractions import Fraction as F
from math import factorial as fact, prod, isqrt
from pathlib import Path
import json
import sys


def tri(a,b,c):
    return abs(a-b)<=c<=a+b and (a+b+c)%2==0


def six_square(a,b,c,d,e,f):
    faces=[(a,b,c),(a,e,f),(d,b,f),(d,e,c)]
    if not all(tri(*face) for face in faces):
        return 0,F(0)
    def fsq(x,y,z):
        return F(fact((x+y-z)//2)*fact((x-y+z)//2)*fact((-x+y+z)//2),fact((x+y+z)//2+1))
    mins=[sum(face)//2 for face in faces]
    maxs=[(a+b+d+e)//2,(b+c+e+f)//2,(a+c+d+f)//2]
    signed=sum(F((-1)**z*fact(z+1),
                 prod(fact(z-u) for u in mins)*prod(fact(u-z) for u in maxs))
               for z in range(max(mins),min(maxs)+1))
    return (1 if signed>0 else -1),signed**2*prod(fsq(*f) for f in faces)


def cg_sq(a,b,k,r):
    if not abs(a-b)<=k<=a+b or k<r or b<r:
        return F(0)
    pref=F((2*k+1)*fact(k+a-b)*fact(k-a+b)*fact(a+b-k),fact(a+b+k+1))
    pref*=fact(k+r)*fact(k-r)*fact(a)**2*fact(b-r)*fact(b+r)
    s=F(0)
    for z in range(a+b+k+2):
        den=[z,a+b-k-z,a-z,b+r-z,k-b+z,k-a-r+z]
        if min(den)>=0:
            s+=F((-1)**z,prod(fact(i) for i in den))
    return pref*s*s


def legendre_der(b,r,x):
    """Coefficient formula for a derivative of P_b."""
    return sum(F((-1)**k*fact(2*b-2*k),
                 2**b*fact(k)*fact(b-k)*fact(b-2*k-r))*x**(b-2*k-r)
               for k in range((b-r)//2+1))


def weights(a,b,k,x):
    if not (a and b): return F(0)
    if x is None: return F(b*(b+1),2)*cg_sq(a,b,k,1)
    return sum(2*F(fact(b-r),fact(b+r))*(1-x*x)**r*legendre_der(b,r,x)**2
               *cg_sq(a,b,k,r) for r in range(1,b+1))


def positive(M):
    B=[row.copy() for row in M]
    for i in range(len(B)):
        assert B[i][i]>0, ("non-positive pivot",i,float(B[i][i]))
        for k in range(i+1,len(B)):
            for l in range(k,len(B)):
                B[k][l]-=B[i][l]*B[i][k]/B[i][i]
    return True


def verify(path):
    data=json.loads(Path(path).read_text())
    d=data['d']
    x=None if data['x'] is None else F(data['x'])
    fp=None if data.get('false_positive') is None else F(data['false_positive'])
    lam=F(data.get('lambda',0),data['den'])
    assert lam>=0
    den=data["den"]
    j=d-1
    y=[F(v,den) for v in data["y"]]
    Y={int(kk):[[F(v,den) for v in row] for row in vals] for kk,vals in data["Y"].items()}
    paths={}
    for a in range(d):
        for c in range(abs(2*a-j),2*a+j+1,2):
            paths.setdefault(c,[]).append(a)
    masks={}
    for k in range(2*d-1):
        ac=[(a,c) for c,al in paths.items() if tri(c,j,2*k) for a in al]
        ab=[(a,b) for a in range(d) for b in range(d)
            if tri(2*a,2*b,2*k) and (fp is not None or (a+b-k)%2==1)]
        masks[k]=ac
        YY=Y[k]
        assert len(YY)==len(ac) and all(YY[i][j]==YY[j][i] for i in range(len(ac)) for j in range(len(ac)))
        positive(YY)
        if not ab: continue
        precision=2**65
        V=[]
        for a,c in ac:
            row=[]
            for aa,b in ab:
                if aa!=a:
                    row.append(F(0));continue
                sg,rsq=six_square(2*a,j,c,j,2*k,2*b)
                rsq*=(c+1)*(2*b+1)
                v=F(isqrt(rsq.numerator*precision**2//rsq.denominator),precision)
                row.append((-1)**(a+j+k)*sg*v)
            V.append(row)
        # Entrywise |V-Vtrue| <= 1/precision; both V and Vtrue are bounded by 1.
        err=2*sum(abs(e) for row in YY for e in row)*len(ab)/precision
        YV=[[sum(YY[p][q]*V[q][l] for q in range(len(ac))) for l in range(len(ab))] for p in range(len(ac))]
        G=[[sum(V[p][i]*YV[p][l] for p in range(len(ac))) for l in range(len(ab))] for i in range(len(ab))]
        for i,(a,b) in enumerate(ab):
            w=weights(a,b,k,x)
            if fp is not None:
                w0=cg_sq(a,b,k,0)
                w+=w0*(legendre_der(b,0,x)**2-lam)
                # Terms with a=0 are allowed in a generic, nonzero-FP test.
                if a==0 and b>0:
                    w+=sum(2*F(fact(b-r),fact(b+r))*(1-x*x)**r*legendre_der(b,r,x)**2
                           *cg_sq(a,b,k,r) for r in range(1,b+1))
            G[i][i]-=w+err
        positive(G)
    for c,al in paths.items():
        S=[[F(0) for _ in al] for _ in al]
        for i,a in enumerate(al):
            S[i][i]=F(c+1,2*a+1)*y[a]
        for k,ac in masks.items():
            if (al[0],c) not in ac: continue
            for i,a in enumerate(al):
                for l,b in enumerate(al):
                    S[i][l]-=Y[k][ac.index((a,c))][ac.index((b,c))]
        positive(S)
    upper=sum(y)/d+lam*(fp or 0)
    sw=F(d*d-1,12) if x is None else (1-sum(legendre_der(b,0,x)**2 for b in range(d))/d)/2
    if fp is not None:
        sw=fp+(1-2*fp)*sw
    assert upper<sw
    print(f"d={d} x={x} FP={fp} exact dual={upper}, upper={float(upper):.10g}, "
          f"switch={sw}, gain>={float(sw/upper):.7f}")


if __name__=="__main__":
    paths=sys.argv[1:] or sorted(Path(__file__).parent.glob("cert-spin*.json"))
    for path in paths: verify(path)
