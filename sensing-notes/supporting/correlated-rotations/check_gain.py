"""Verify a square of independently selectable pulse attenuations. Python 3.9+."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,floor,gcd,comb
from pathlib import Path
import json

from check_covariance import (choi,eye,scaled,plus,transpose,kron,multiply,
                              trlast,inverse,check_positive)
from check_lag import round_out,log_interval,matrices


@lru_cache(maxsize=None)
def two_power(value):
    lo,hi=log_interval(F(2))
    zlo,zhi=round_out(lo*value,False),round_out(hi*value,True)
    def approx(z):
        term,total=F(1),F(1)
        for k in range(1,18):
            term*=z/k
            total+=term
        return total,2*term*z/18
    low=approx(zlo)[0]
    h0,h1=approx(zhi)
    return round_out(low,False),round_out(h0+h1,True)


def gaussian_box(box):
    f,ff,h,hh=box
    al,ah=1/two_power(ff*ff)[1],1/two_power(f*f)[0]
    bl,bh=1/two_power(hh*hh)[1],1/two_power(h*h)[0]
    ul,uh=f*h,ff*hh
    el,eh=two_power(ul)[0],two_power(uh)[1]
    dl,dh=al*bl*(el+1/el)/2,ah*bh*(eh+1/eh)/2
    sl,sh=al*bl*(el-1/el)/8,ah*bh*(eh-1/eh)/8
    low=lambda a:F(floor(a*10**9)-1,10**9)
    high=lambda a:F(ceil(a*10**9)+1,10**9)
    coefficients=[low(i/4) for i in (1+al+bl+dl,1-ah+bl-dh,
                                     1+al-bh-dh,1-ah-bh+dl)]
    return coefficients,low(sl),high(sh),(low(ul*sl),high(uh*sh)),(low(ul*dl/4),high(uh*dh/4))


def integral(a):
    den=1
    for row in a:
        for v in row:
            d=v.denominator
            den*=d//gcd(den,d)
    return [[v.numerator*(den//v.denominator) for v in row] for row in a],den


def positive_integer(a):
    # Fraction-free Schur complement, positive leading pivots certify positivity.
    assert a==transpose(a)
    last=1
    while a:
        first=a[0][0]
        assert first>0
        a=[[(first*a[i][j]-a[i][0]*a[0][j])//last for j in range(1,len(a))]
           for i in range(1,len(a))]
        last=first


def tiling(cells,a):
    one=F(1)
    area=F(0)
    sides={}
    for row in cells:
        f,ff,h,hh=map(F,row["box"])
        assert a<=f<ff<=one and a<=h<hh<=one
        area+=(ff-f)*(hh-h)
        for edge,weight in ((f,1),(ff,-1)):
            sides.setdefault(edge,[]).append((h,hh,weight))
    assert area==(one-a)**2
    # Sweep all vertical cuts to rule out overlap or an uncovered horizontal band.
    cuts={a:0,one:0}
    for edge,edges in sorted(sides.items()):
        for h,hh,w in edges:
            cuts[h]=cuts.get(h,0)+w
            cuts[hh]=cuts.get(hh,0)-w
        depth=0
        for y,change in sorted(cuts.items()):
            depth+=change
            assert depth==int(edge<one and y<one)


def switched_dose_lower(f):
    e1,e2=two_power(f*f)
    al,ah=1/e2,1/e1
    dl,dh=al**2*(e1+1/e1)/2,ah**2*(e2+1/e2)/2
    sl,sh=al**2*(e1-1/e1)/8,ah**2*(e2-1/e2)/8
    tl,th=(1-2*ah+dl)/4,(1-2*al+dh)/4
    pmax=[ah+F(5,4)*th+sh,1-al-2*tl-sl,F(3,4)*th]
    abs_slope=[F(5,4)*sl+dl/4,2*sl+dl/4,F(3,4)*sl]
    return sum((f*f*s)**2/p for s,p in zip(abs_slope,pmax))/(2*f*f)


def repeated_bell(n):
    def convolve(a,b):
        c={}
        for k,v in a.items():
            for l,w in b.items():
                c[k+l]=c.get(k+l,0)+v*w
        return c
    def likelihood(hits):
        p={0:F(comb(n,hits))}
        for j in range(n):
            side=F(1,4) if j<hits else F(-1,4)
            p=convolve(p,{-1:side,0:F(1,2),1:side})
        return p
    weights=[likelihood(j) for j in range(n+1)]
    fi=F(0)
    for a in weights:
        for b in weights:
            p,dp=F(0),F(0)
            for k,v in a.items():
                for l,w in b.items():
                    moment=v*w*F(2)**(-k*k-l*l+k*l)
                    p+=moment
                    dp-=k*l*moment
            fi+=dp*dp/p
    return fi


def run(name):
    dose=name=="dose-cover.json"
    data=json.loads(Path(__file__).with_name(name).read_text(encoding="utf8"))
    gauges={key:matrices(value,data["den"]) for key,value in data["gauges"].items()}
    tiling(data["cells"],F(9,10) if dose else F(1,2))
    _,dp=choi(1)
    _,dm=choi(-1)
    D=scaled(plus(dp,scaled(dm,-1)),F(32,3))
    K=scaled(plus(dp,dm),F(32,5))
    abs_upper=scaled(multiply(K,K),F(3,2))
    vec=(1,0,0,1)
    p=[[i*j for j in vec] for i in vec]
    q=scaled(plus(scaled(eye(4),2),scaled(p,-1)),F(1,3))
    pp,qp,pq=kron(p,p),kron(q,p),kron(p,q)
    Z=plus(D,scaled(pp,-1),qp,pq)
    bmax=F(0)
    for row in data["cells"]:
        upper=F(row["upper"],10**6)
        box=tuple(map(F,row["box"]))
        bmax=max(bmax,upper/(box[0]**2+box[2]**2) if dose else upper)
        coeff,sl,sh,dt,ds=gaussian_box(box)
        base=plus(*(scaled(m,a) for m,a in zip((pp,qp,pq,Z),coeff)),
                  scaled(abs_upper,-(sh-sl)/2))
        for sign,polarity in ((-1,"neg"),(1,"pos")):
            j=plus(base,scaled(K,sign*(sl+sh)/2))
            check_positive(j)
            ji,ji_den=integral(inverse(j))
            tag,bump=row["g"][polarity]
            a,y=gauges[tag]
            y=plus(y,scaled(eye(4),F(bump,data["den"])))
            check_positive(plus(scaled(eye(2),upper),scaled(trlast(y),-1)))
            yi,yi_den=integral(kron(y,eye(2)))
            for t in dt:
                for s in ds:
                    dj=plus(scaled(D,sign*t),scaled(K,s))
                    m=plus(a,scaled(dj,F(1,2)))
                    assert trlast(m)==scaled(eye(8),0)
                    mi,mi_den=integral(m)
                    h=trlast(multiply(multiply(mi,ji),transpose(mi)))
                    mat=plus(scaled(yi,ji_den*mi_den**2),scaled(h,-4*yi_den))
                    positive_integer(mat)
    assert bmax<=(F(".0809") if dose else F(".146"))
    print(name,len(data["cells"]),"rectangles. Ordinary bound for both signs:",float(bmax),flush=True)
    if dose:
        lower=switched_dose_lower(F(9,10))
        assert lower>F(".08185")
        print("Switched information per unit quadratic exposure exceeds",float(lower))


if __name__=="__main__":
    import sys
    assert repeated_bell(3)>F(".16752")
    for filename in sys.argv[1:] or ["gain-cover.json","dose-cover.json"]:
        assert filename in ("gain-cover.json","dose-cover.json")
        run(filename)
