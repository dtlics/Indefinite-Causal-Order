"""Finite line-identification comparisons; run with Python 3 -B."""
from fractions import Fraction as F
from math import isqrt


def roots(x, denominator=10**10):
    """Rational interval enclosing the square root of x."""
    n=isqrt(x.numerator*denominator**2//x.denominator)
    return F(n,denominator), F(n+1,denominator)


def geometry(s,z):
    return 4*s*z*(1-s*z)


def label_cap(q,z,t):
    # Coherent forward-gain bound, at q=3/4.
    assert q==F(3,4)
    m=F(7,12)
    d=q/(16*(1-q))
    cap=(q*roots(m)[1]+roots(d*z)[1])**2
    return z+t*cap


def binary():
    q,s=F(3,4),F(1,16)
    v,eta=F(99,100),F(9,10)
    f=eta*(1-v)*q*(1-q)
    t=geometry(s,1)
    g=f+eta*(1+v)*q*q*t/2
    assert f==F(27,16000) and t==F(15,64)
    assert label_cap(q,f/(1-t),t)<F(84664,10**6)
    d,m=q/(16*(1-q)),F(7,12)
    a,b=t*q*q*m,(1+t*d)/(1-t)
    c2=4*t*t*q*q*m*d/(1-t)
    odds=2
    assert b<odds
    bound=(odds+a+c2/(4*(odds-b)))/(odds+1)
    success=(odds+g-odds*f)/(odds+1)
    assert success>F(7054571,10**7) and bound<F(6946132,10**7)
    print("2:1 prior decisional success",float(success),"ordinary bound",float(bound))


def triple():
    q,s=F(3,4),F(1,4)
    eta,v=F(9,10),F(99,100)
    f=eta*(1-v)*q*(1-q)
    c=eta*(1+v)*q*q/2
    p=(F(324,1000),F(373,1000),F(303,1000))
    assert sum(p)==1
    # The first entry is rounded down; geometry is increasing on [0,1].
    z=[(5+roots(F(5))[0])/8,F(3,4),F(1)]
    correct=min(a*(f+c*geometry(s,b)) for a,b in zip(p,z))
    wrong=f*(1-min(p))
    aligned=3*wrong/(2*(1-geometry(s,1)))
    ordinary=label_cap(q,aligned,geometry(s,1))/3
    assert correct>F(114786,10**6)
    assert wrong==F(18819,16000000)
    assert ordinary<F(95133,10**6)
    print("3 bands correct worst case >=",float(correct),"wrong <=",float(wrong),
          "ordinary correct <=",float(ordinary))
    phase=F(1,50)*F(355,113)
    interval_correct=correct-max(p)*c*2*s*phase
    interval_error=wrong+(1-min(p))*c*s*phase**2
    interval_budget=F(15228,10**7)
    interval_ordinary=label_cap(q,6*interval_budget,geometry(s,1))/3
    assert interval_correct>F(108883,10**6)
    assert interval_error<interval_budget
    assert interval_ordinary<F(97361,10**6)
    print("3 finite intervals",float(interval_correct),float(interval_error),float(interval_ordinary))
    cone_error=wrong+(1-min(p))*c*F(1,2)*phase**2
    cone_budget=F(18693,10**7)
    assert cone_error<cone_budget
    assert label_cap(q,6*cone_budget,geometry(s,1))/3<F(9944,10**5)


def repeated():
    q,s=F(3,4),F(1,64)
    eta,v=F(199,200),F(9999,10000)
    t=geometry(s,1)
    a=eta*(1-v)*q*(1-q)
    b=a+eta*(1+v)*q*q*t/2
    a,b=1-(1-a)**20,1-(1-b)**20
    a_ceiling,b_floor=F(374,10**6),F(50399,10**5)
    assert a<a_ceiling and b>b_floor
    # Upper bound on simulated waveform-pair Bures length; rational cosine lower bound.
    d=1/(1-t)+q/(16*(1-q))
    length2=F(9,16)*q*q*t*(1+F(8,27)*d*t)**2
    x2=29*length2
    cos_lo=1-x2/2+x2*x2/24-x2**3/720
    cap=roots(a_ceiling*b_floor)[1]+roots((1-a_ceiling)*(1-b_floor))[1]
    assert 0<x2<1 and cos_lo>cap
    print("20-pair binary power",float(b),"false label",float(a),
          "; 29 ordinary excluded",float(cos_lo),">",float(cap))


if __name__=="__main__":
    binary()
    triple()
    repeated()
