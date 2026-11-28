"""Equal-prior, minimax, and information bounds with a maximum sample delay."""
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"03-models"))
from check_elliptical_filter_axes import eye, permute, symmetric


def sin_interval(x):
    assert 0<=x<=F(3,2)
    high=sum((-1)**j*x**(2*j+1)/factorial(2*j+1) for j in range(5))
    return high-x**11/factorial(11),high


def sqrt_upper(x):
    den=10**10
    n=isqrt(x.numerator*den**2//x.denominator)
    return F(n+1,den)


q,s=F(3,4),F(1,16)
tmax=4*s*(1-s)
d=q/(16*(1-q))
cap=F(9,4)*q*q*s  # frequency in units of inverse maximum lag
m=F(7,12)
coherent_cap=4*q*q*s*m
assert 4*s*(1/(1-tmax)+d)<F(9,16)


def tests(x,y,n,excluded):
    eta,v=F(49,50),F(999,1000)
    a,c=eta*(1-v)*q*(1-q),eta*(1+v)*q*q/2
    def dark(z):
        return a+4*c*s*z*(1-s*z)
    # Round each endpoint outward ahead of exponentiation to keep small rational certificates.
    scale=10**12
    upper_p0=F(int(dark(sin_interval(x/2)[1]**2)*scale)+1,scale)
    lower_p1=F(int(dark(sin_interval(y/2)[0]**2)*scale),scale)
    c0=(1-upper_p0)**n
    c1=1-(1-lower_p1)**n
    def ord(n,ordinary_cap=cap):
        angle=(y-x)*sqrt_upper(n*ordinary_cap)/2
        return (1+sin_interval(angle)[1])/2
    limit=ord(n)
    if n==150:
        assert c0>F(72343,10**5) and c1>F(72553,10**5)
        assert limit<F(716491,10**6)
        assert min(c0,c1)>ord(excluded)
        assert ord(n,coherent_cap)<F(720187,10**6)
        assert min(c0,c1)>ord(154,coherent_cap)
    else:
        assert (c0+c1)/2>F(744469,10**6)
        assert limit<F(730058,10**6)
        assert (c0+c1)/2>ord(excluded)
        assert ord(n,coherent_cap)<F(733944,10**6)
    print(n,"conditional correct >=",float(c0),float(c1),"ordinary <=",float(limit),
          "excluded ordinary pairs",excluded)


def efficient_information():
    eta,v=F(9,10),F(99,100)
    a,c=eta*(1-v)*q*(1-q),eta*(1+v)*q*q/2
    z=F(1,10)
    t=4*s*z*(1-s*z)
    p=a+c*t
    derivative_sq=16*c*c*s*s*(1-2*s*z)**2*z*(1-z)
    information=derivative_sq/(p*(1-p))
    assert information/cap>F(12567,10000)
    assert information/coherent_cap>F(12118,10000)
    print("switched information / all-lag ordinary ceiling",float(information/cap))


def ordinary_long_delay():
    pi_lo,pi_hi=F(333,106),F(355,113)
    def lag(pi):
        return 18*pi/(2*pi+F(24,100))
    assert 17*lag(pi_hi)<F(14738,100)
    z=sin_interval(F(13,100)*lag(pi_lo))[0]**2
    p=F(9,16)*q*q*4*s*z*(1-s*z)
    miss_upper=(1-p)**17
    assert (2-miss_upper)/2>F(82919,10**5)
    assert 1/(1+miss_upper)>F(74537,10**5)


def frequency_risk():
    n=50000
    lo,hi=F(1,2),F(4,5)
    eta,v=F(49,50),F(999,1000)
    a,c=eta*(1-v)*q*(1-q),eta*(1+v)*q*q/2
    zlo,zhi=sin_interval(lo/2)[0]**2,sin_interval(hi/2)[1]**2
    info=4*c*s*(1-2*s*zhi)**2*(1-zhi)*(4*c*s*zlo)/(a+4*c*s*zlo)
    ph=a+4*c*s*zhi*(1-s*zhi)
    derivative=2*c*s*sin_interval(lo)[0]*(1-2*s*zhi)
    curvature=2*c*s/derivative**3
    rms=sqrt_upper(1/(n*info))+curvature/2*sqrt_upper(3*ph*ph/n**2+ph/n**3)
    prior=4*F(355,113)**2/(hi-lo)**2
    ordinary=1/(n*cap+prior)
    assert rms**2<F(20200,10**8)
    assert ordinary>F(22759,10**8)
    assert 1/(n*coherent_cap+prior)>F(22025,10**8)
    print("continuous band MSE switch <=",float(rms**2),"ordinary >=",float(ordinary))


def strength_gauge():
    trip=symmetric(2)
    pair=trip.kron(trip)
    odd=F(1,2)*pair @ (eye(16)-permute([2,3,0,1]))
    two=symmetric(4)
    sing=pair-odd-two
    hi=symmetric(3)
    lo=trip.kron(eye(2))-hi
    inverse=F(16,3)*hi+F(8,3)*lo+4*(eye(8)-hi-lo)
    u=F(9,32)*inverse.kron(eye(2)) @ odd-odd
    # Commuting real program modes give one second input block after output trace.
    # Check independent coefficients rather than a list of sampled pulse areas.
    assert (u-u.transpose()).trace_last(2)==0*eye(8)
    assert trip.kron(eye(4)-trip) @ u==u
    assert u @ pair==u
    assert (odd-2*sing-F(1,5)*two).trace_last(2)==0*eye(8)
    assert odd.trace_last(2)==F(1,4)*hi+lo
    assert sing.trace_last(2)==F(1,2)*lo
    assert two.trace_last(2)==F(5,4)*hi
    assert (u @ u.transpose()).trace_last(2)==F(1,16)*(hi+lo)
    assert (odd @ u.transpose()+u @ odd).trace_last(2)==F(1,4)*hi-F(1,2)*lo


if __name__=="__main__":
    tests(F(24,100),F(50,100),150,160)
    tests(F(22,100),F(56,100),100,114)
    efficient_information()
    ordinary_long_delay()
    frequency_risk()
    strength_gauge()
