"""Exact fixed-area rotational linewidth witnesses, including all positive lags.

Python 3 standard library. Keep the provided JSON witness and the sibling
03-models/check_elliptical_filter_axes.py from the same notes package.
"""
import json
from pathlib import Path
import sys
from fractions import Fraction as F
from itertools import product
from math import comb
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'03-models'))
from check_elliptical_filter_axes import Matrix,eye

def vec(values):
    return Matrix(len(values),1,{(i,0):v for i,v in enumerate(values)})


def outer(a,b):
    return a@b.transpose()


def sum_m(mats):
    return sum(mats,Matrix(16,16,{}))


def swap(a,b,sign):
    return outer(a,b)+sign*outer(b,a)


bell=list(map(vec,[[1,0,0,1],[0,1,1,0],[0,1,-1,0],[1,0,0,-1]]))
vv={(i,j):bell[i].kron(bell[j]) for i,j in product(range(4),repeat=2)}
s=vv[1,1]-vv[2,2]+vv[3,3]
p0=F(1,12)*outer(s,s)
darks=[vv[i,j]-vv[j,i] for i,j in ((2,3),(3,1),(1,2))]
p1=F(1,8)*sum_m([outer(v,v) for v in darks])
both=F(1,4)*sum_m([outer(vv[i,j],vv[i,j]) for i,j in product((1,2,3),repeat=2)])
p2=both-p0-p1
pi=F(1,4)*outer(vv[0,0],vv[0,0])
pb=F(1,2)*outer(bell[0],bell[0])
single=eye(16)-both-pi
cross=sum_m([swap(vv[i,0],vv[0,i],1) for i in (1,2,3)])
g=swap(vv[0,0],s,1)
gd=F(1,3)*(cross-g)
td=F(1,3)*p0-F(1,6)*p1+F(1,30)*p2
odd=[(-1)*darks[0],darks[1],(-1)*darks[2]]
skews=[swap(vv[0,0],s,-1),sum_m([swap(vv[i,0],vv[0,i],-1) for i in (1,2,3)]),
        sum_m([swap(vv[i,0],d,-1) for i,d in zip((1,2,3),odd)]),
        sum_m([swap(vv[0,i],d,-1) for i,d in zip((1,2,3),odd)])]


def inverse(q,x,y):
    p=1-q
    assert 0<=x<1 and x*x<y<1
    det=y-x*x
    return (y/(4*p*p*det))*pi+(3/(4*q*q*det))*p0+(x/(16*p*q*det))*g + (
        3/(4*p*q*(1-x*x)))*(single-(x/4)*cross)+(3/(2*q*q*(1-y)))*p1+(15/(2*q*q*(3+y)))*p2


def tangent(q,dx,dy):
    return (q*(1-q)*dx)*gd+(4*q*q*dy)*td


def psd(a):
    if a.rows==0:return
    pivot=a.get((0,0),0)
    assert pivot>=0 and a == a.transpose()
    if pivot==0:
        assert all(i and j for i,j in a)
    rest={(i-1,j-1):v for (i,j),v in a.items() if i and j}
    if pivot:
        for i in range(1,a.rows):
            for j in range(1,a.rows):
                ij=i-1,j-1
                rest[ij]=rest.get(ij,0)-F(a.get((i,0),0)*a.get((j,0),0),pivot)
    psd(Matrix(a.rows-1,a.cols-1,rest))


def cost(q,x,y,dx,dy,coeff):
    ar=sum_m([v*m for v,m in zip(coeff,skews)])
    twice=tangent(q,dx,dy)+2*ar
    return twice@inverse(q,x,y)@twice.transpose()


def check(q,x,y,dx,dy,coeff,ys,yt,memory,bypass=False):
    if memory: assert not sum_m([v*m for v,m in zip(coeff,skews)]).trace_last(2)
    h=cost(q,x,y,dx,dy,coeff)
    y0=ys*pb+yt*(eye(4)-pb)
    psd(y0.kron(eye(2))-h.trace_last(2))
    if bypass:
        vv=eye(4).kron(bell[0].transpose())
        psd(y0-(1/(4*(1-q)))*(vv@h@vv.transpose()))
        return max((ys+3*yt)/2,ys/(2*(1-q)))
    return (ys+3*yt)/2


def log_bounds(x):
    # Return a tight rational enclosure of -log(x) on (0,1].
    assert 0<x<=1
    k=0
    while x<F(1,2):
        x*=2
        k+=1
    def series(z):
        w=(1-z)/(1+z)
        lo=2*sum(w**(2*j+1)/(2*j+1) for j in range(16))
        return lo, lo+2*w**33/(33*(1-w*w))
    lo1,hi1=series(F(1,2))
    lo2,hi2=series(x)
    return k*lo1+lo2,k*hi1+hi2


def switch(q,x,visibility=F(1),fit_area=False):
    p=1-q;y=(1+2*x**3)/3; dy=2*x*x
    weights=(p*p-2*p*q*x+q*q*y,2*p*q*(1+x),q*q*(1-y))
    deriv=(-2*p*q+q*q*dy,2*p*q,-q*q*dy)
    h=(1+visibility)/2; lo=(1-visibility)/2
    def mix(z):
        s,p,m=z
        return s,h*p+lo*m,lo*p+h*m
    dx,probs=mix(deriv),mix(weights)
    fxx=sum(a*a/v for a,v in zip(dx,probs) if v)
    if not fit_area:return fxx
    dq=mix((-2*p-2*(p-q)*x+2*q*y,2*(p-q)*(1+x),2*q*(1-y)))
    fxq=sum(a*b/v for a,b,v in zip(dx,dq,probs) if v)
    fqq=sum(a*a/v for a,v in zip(dq,probs) if v)
    return fxx-fxq**2/fqq


def corners(a,b,logcap):
    h=b-a;c=(a+b)/2
    assert logcap>=log_bounds(c)[1]
    for i in range(4):
        xx=a+i*h/3
        xx2=a*a+2*i*a*h/3+F(comb(i,2),3)*h*h
        xx3=a**3+i*a*a*h+comb(i,2)*a*h*h+comb(i,3)*h**3
        yield xx,(1+2*xx3)/3,c+(logcap-1)*xx,2*(c*xx2+(logcap-1)*xx3)


def tail(q,a):
    p=1-q
    w=p*q/6
    coeff=[w,w,0,0]
    assert not (w*(skews[0]+skews[1])).trace_last(2)
    left=F(1,4)*sum_m([outer(vv[i,0],vv[i,0]) for i in (1,2,3)])
    for x in (F(4,5),a,F(99,100)):
        y=(1+2*x**3)/3
        actual=cost(q,x,y,1,2*x*x,coeff)
        expected=(16*q*q/3*(1+3*x*x/(1+2*x)))*p0
        expected+=(16*p*q/(3*(1-x*x)))*left
        expected+=(4*q*q*x**4/(1-x**3))*p1
        expected+=(8*q*q*x**4/(15*(3+y)))*p2
        assert expected==actual
    delta=1-a
    # -x log(x) <= 1-x. The four rational functions above, multiplied
    # by (1-x)^2, are bounded by the following constants throughout [a,1).
    return 4*max(32*q*q/3*delta**2,16*p*q/(3*(1+a))*delta,
                 4*q*q/(1+a+a*a)*delta,8*q*q/45*delta**2)


if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('rotational_linewidth_witnesses.json').read_text())
    den=10**8
    for xx,xx0,tag,*row in data['fixed']:
        q,x=F(xx),F(xx0)
        y=(1+2*x**3)/3
        co=[F(k,den) for k in row]
        limit=check(q,x,y,1,2*x*x,co[:4],*co[4:],tag=='memory',tag=='bypass')
        achieved=switch(q,x)
        print(f"q={q}, x={x}, {tag}: ordinary <= {float(limit):.10f}, "
              f"switch={float(achieved):.10f}, ratio >= {float(achieved/limit):.7f}")
    q,x=F(11,20),F(17,40)
    factor=(x*log_bounds(x)[0])**2
    achieved=factor*switch(q,x)
    visible=factor*switch(q,x,F(49,50))
    assert achieved>F(23586690,10**8) and visible>F(23396700,10**8)
    for tag in ('lag_single','lag_memory','lag_bypass'):
        end=F(0)
        upper=F(0)
        for aa,bb,logcap,*row in data[tag]:
            a,b=F(aa),F(bb)
            assert a==end and b>a
            cc=[F(k,den) for k in row]
            for xx,y,dx,dy in corners(a,b,F(logcap,den)):
                result=check(q,xx,y,dx,dy,cc[:4],*cc[4:],
                             tag=='lag_memory',tag=='lag_bypass')
                upper=max(upper,result)
            end=b
        assert end==F(19,20)
        tail_upper=tail(q,end)
        upper=max(upper,tail_upper)
        assert visible>upper
        print(f"{tag}, {len(data[tag])} intervals + tail: upper={float(upper):.10f}, "
              f"ideal ratio >= {float(achieved/upper):.7f}, "
              f"98%-visibility ratio >= {float(visible/upper):.7f}")
    x=F(93,200)
    prof=(x*log_bounds(x)[0])**2*switch(q,x,F(199,200),True)
    assert prof>F(21521371,10**8)
    fixed_profile=switch(F(5,8),F(1,4),F(9,10),True)
    assert fixed_profile>F(146415005,10**8)
    print(f"Unknown pulse area: 99.5%-visibility F_logD={float(prof):.10f}, "
          f"90%-visibility fixed-lag F_x={float(fixed_profile):.10f}")
