"""Exact rational dual bounds for two correlated spin rotations. Python 3.9+."""
import json
from fractions import Fraction as F
from itertools import product
from math import log
from pathlib import Path


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def scaled(a, k):
    return [[k * x for x in row] for row in a]


def plus(*matrices):
    return [[sum(xs) for xs in zip(*rows)] for rows in zip(*matrices)]


def transpose(a):
    return [list(row) for row in zip(*a)]


def kron(a, b):
    return [[x*y for x in row for y in other] for row in a for other in b]


def multiply(a, b):
    return [[sum(x*y for x,y in zip(row,col) if x and y)
             for col in zip(*b)] for row in a]


def trlast(a):
    n = len(a)//2
    return [[a[2*i][2*j]+a[2*i+1][2*j+1] for j in range(n)] for i in range(n)]


def check_positive(a):
    assert a == transpose(a)
    while a:
        pivot = a[0][0]
        assert pivot > 0
        a = [[a[i][j]-F(a[i][0]*a[0][j],pivot) for j in range(1,len(a))]
             for i in range(1,len(a))]


def inverse(a):
    n = len(a)
    work = [row+unit for row,unit in zip(a,eye(n))]
    for j in range(n):
        pivot = work[j][j]
        assert pivot > 0
        work[j] = [F(x,pivot) for x in work[j]]
        for i in range(n):
            if i != j and work[i][j]:
                c = work[i][j]
                work[i] = [x-c*y for x,y in zip(work[i],work[j])]
    return [row[n:] for row in work]


def integer_real(a):
    # Calls on Gaussian integers only. Noninteger orientation weights enter later.
    assert all(x.imag == 0 and x.real == int(x.real) for row in a for x in row)
    return [[int(x.real) for x in row] for row in a]


def choi(sign):
    vectors = [[1,0,0,1],[0,1,1,0],[0,1j,-1j,0],[1,0,0,-1]]
    bra_ket = {(i,j):[[a*b.conjugate() for b in vectors[j]] for a in vectors[i]]
               for i,j in product(range(4),repeat=2)}
    axes = range(1,4)
    p = integer_real(bra_ket[0,0])
    q = scaled(integer_real(plus(*(bra_ket[i,i] for i in axes))),F(1,3))
    linear = []
    for i in axes:
        o = scaled(plus(bra_ket[0,i],scaled(bra_ket[i,0],-1)),1j)
        linear.append(integer_real(kron(o,o)))
    linear = scaled(plus(*linear),F(1,3))
    x = F(1,2)
    z = scaled(eye(16),0)
    for i,j,k,l in product(axes,repeat=4):
        w = (2-x*x)*int(i==j and k==l)/15
        w += (3*x*x-1)*(int(i==k and j==l)+int(i==l and j==k))/30
        if w:
            term = integer_real(kron(bra_ket[i,j],bra_ket[k,l]))
            z = plus(z,scaled(term,w))
    pp, qp, pq = kron(p,p), kron(q,p), kron(p,q)
    t, s, ds = F(5,64), sign*F(3,64), F(5,64)
    j = plus(scaled(pp,F(1,2)+t),scaled(plus(qp,pq),F(1,4)-t),
             scaled(z,t),scaled(linear,s*x))
    dj = plus(scaled(plus(pp,scaled(qp,-1),scaled(pq,-1),z),s),scaled(linear,ds*x))
    assert trlast(dj) == scaled(eye(8),0)
    assert sum(j[i][i] for i in range(16)) == 4
    return j,dj


def certify(entries,den,j,dj,multi,bound):
    def read(key,n):
        out = scaled(eye(n),0)
        for i,k,integer in entries[key]:
            v = F(integer,den)
            out[i][k] = v
            out[k][i] = -v if key == "skew" else v
        return out
    a = read("skew",16)
    if multi:
        a = plus(a,scaled(kron(trlast(a),eye(2)),F(-1,2)))
    m = plus(scaled(dj,F(1,2)),a)
    assert plus(m,transpose(m)) == dj
    if multi:
        assert trlast(m) == scaled(eye(8),0)
    h = scaled(multiply(multiply(m,inverse(j)),transpose(m)),4)
    y = read("Y",4)
    check_positive(plus(kron(y,eye(2)),scaled(trlast(h),-1)))
    check_positive(plus(scaled(eye(2),bound),scaled(trlast(y),-1)))


def switch_fisher(visibility):
    p = [165, (91+61*visibility)/2, (91-61*visibility)/2]
    dp = [-35, (35+53*visibility)/2, (35-53*visibility)/2]
    return sum(F(a*a,b) for a,b in zip(dp,p))/256


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("bounds.json").read_text(encoding="utf8"))
    single, multi = F("0.10501"), F("0.13833")
    for label,sign in (("negative",-1),("positive",1)):
        j,dj = choi(sign)
        check_positive(j)
        for mode,bound in (("single",single),("multi",multi)):
            certify(data[label][mode],data["denominator"],j,dj,mode=="multi",bound)
            print(f"{label} covariance {mode}: upper bound {float(bound):.5f} verified")
    for v in (F(1),F(".98"),F(".95"),F(".90")):
        print(f"control visibility {float(v):.2f}: switched Fisher {float(switch_fisher(v)):.10f}")
    assert switch_fisher(F(1)) == F(1225,165*256)+F(1936,76*256)+F(81,15*256)
    assert switch_fisher(F(".95")) > multi
    assert F(".96")*switch_fisher(F(".98")) > multi
    # The finite binary distance has a common factor sinh(u) for either receiver.
    slope_l1 = F(sum(abs(i) for i in [-35,44,-9]),256)
    assert slope_l1*slope_l1 > single
    assert (1+F(3,4)*slope_l1)/2 == F("0.62890625")
    # Local Fisher matrix in (w=Gamma*tau, v), with c=-v*exp(-w).
    weights = [F(i,256) for i in (165,76,15)]
    dc = [F(i,256) for i in (-35,44,-9)]
    dv = [F(i,512) for i in (-87,60,27)]
    def metric(a,b):
        return sum(i*j/p for i,j,p in zip(a,b,weights))
    efficient = log(2)**2*(metric(dc,dc)-metric(dc,dv)**2/metric(dv,dv))
    assert round(efficient,5) == 0.05377
