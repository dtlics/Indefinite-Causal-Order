"""Positive-false-alarm waveform detection, finite timing and sample checks.
Run with Python 3 -B. The optional proof matrices are imported from this notebook.
"""
from fractions import Fraction as F
from math import cos, pi, sin, sqrt
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "03-models"))
from check_elliptical_filter_axes import Matrix, carry, embed, eye, permute, symmetric


def check_roc_witness(a1,a):
    q1,q = 1-a1*a1,1-a*a
    k = 2*q1*q/3
    trip = symmetric(2)
    pair = trip.kron(trip)
    odd = F(1,2)*pair @ (eye(16)-permute([2,3,0,1]))
    hi = symmetric(3)
    lo = trip.kron(eye(2))-hi
    inverse = F(16,3)*hi+F(8,3)*lo+4*(eye(8)-hi-lo)
    active = F(9,32)*inverse.kron(eye(2)) @ odd
    e2,e3,e4 = embed(2),embed(3),embed(4)
    lift = e2+Matrix(9,4,{(8,1):1/(2*a), (8,2):-1/(2*a)})
    r = e2.kron(lift) @ active @ e4.transpose()
    p1 = carry(e4, odd)
    u = r-p1
    scalar = Matrix(9,1,{(1,0):a,(3,0):-a,(8,0):1})
    ps = F(1,1)/(1+2*a*a)*(scalar@scalar.transpose())
    tr = carry(e2,trip)
    single = tr.kron(ps)
    assert single @ u == u
    eigenvalue = (1+2*a*a)*2*q1/3
    const = 3/(32*q1*(1-q))
    assert u.transpose() @ u == (eigenvalue*const)*p1
    vac = Matrix(3,3,{(2,2):1})
    rr = r @ r.transpose()
    assert rr.trace_last(3)==F(9,16)*carry(e3,hi+lo)+1/(16*a*a)*tr.kron(vac)
    assert 1/(16*a*a) <= F(9,16)
    assert tr.trace_last(3)==F(3,2)*(eye(3)-vac)
    assert k*F(27,32)==F(9,16)*q1*q
    assert k*const==q/(16*(1-q))


def check_coherent_strengths():
    """Spin irreps after tracing the second output and a full three-rail check."""
    trip=symmetric(2)
    scalar=eye(4)-trip
    odd=F(1,2)*trip.kron(trip) @ (eye(16)-permute([2,3,0,1]))
    hi=symmetric(3)
    lo=trip.kron(eye(2))-hi
    inv=F(16,3)*hi+F(8,3)*lo+4*(eye(8)-hi-lo)
    u=F(9,32)*inv.kron(eye(2)) @ odd-odd
    assert trip.kron(scalar) @ u == u
    # All three independent coefficients determine the eigenvalues for any real rail weights.
    assert odd.trace_last(2)==F(1,4)*hi+lo
    assert (u @ u.transpose()).trace_last(2)==F(1,16)*(hi+lo)
    assert (odd @ u.transpose()+u @ odd).trace_last(2)==F(1,4)*hi-F(1,2)*lo
    # Exact expansion with coherent rails. Rational unit circle, maximum angle with sin=4/5.
    # Combined Choi index = input (rail,spin) followed by output (rail,spin).
    gain=[(F(0),F(1)),(F(3,5),F(4,5)),(F(4,5),F(3,5))]
    lam=[s/F(4,5) for s,c in gain]
    mu=[c/F(3,5) for s,c in gain]
    d=2*len(gain)
    embeds=[Matrix(d*d,4,{((2*j+i)*d+2*j+o,2*i+o):1
                          for i in range(2) for o in range(2)}) for j in range(len(gain))]
    dm=sum((e @ (l*trip+m*scalar) for e,l,m in zip(embeds,lam,mu)),0*embeds[0])
    r=eye(4).kron(dm) @ (odd+u)
    actual=(r @ r.transpose()).trace_last(d)
    expected=0*eye(4*d)
    for j,(l,m) in enumerate(zip(lam,mu)):
        emb=eye(4).kron(Matrix(d,2,{(2*j+i,i):1 for i in range(2)}))
        expected+=carry(emb,(l/2+m/4)**2*hi+(l-m/4)**2*lo)
    assert actual==expected
    assert max(max((l/2+m/4)**2,(l-m/4)**2) for l,m in zip(lam,mu))==F(9,16)


def check_lag_design():
    for k in (2,4,12,32,64):
        phases = [2*pi*j/(k+1) for j in range(1,k+1)]
        w = [F(2*(k+1-j),k*(k+1)) for j in range(1,k+1)]
        assert sum(w)==1
        for j in range(1,k+1):
            assert abs(sum(cos(j*phase) for phase in phases)/k+1/k)<1e-13
            assert abs(sum(cos(2*j*phase) for phase in phases)/k+1/k)<1e-13
        for x in (.03,.21,.9,2.4):
            fejer = (sin((k+1)*x/2)/sin(x/2))**2/(k+1)
            assert abs(1+k*sum(float(v)*cos((j+1)*x) for j,v in enumerate(w))-fejer)<1e-12
    for r in (1.,1.02,1.5,2.,3.1,11.7):
        exact = 0. if r==1. else (1+cos(pi*r))/(2*(1-r*r))
        steps=10000
        num=sum(sin(pi*(j+.5)/steps)*cos(r*pi*(j+.5)/steps) for j in range(steps))*pi/(2*steps)
        assert exact<=1e-15 and abs(exact-num)<2e-8


def detector():
    q,s = F(3,4),F(1,16)
    eta,v = F(9,10),F(99,100)
    alpha=eta*(1-v)*q*(1-q)
    switch_slope=eta*(1+v)*q*q/2
    # Rational outward square-root bound for the ordinary upper bound.
    root_upper=F(316228,10**7)
    root_lower=F(316227,10**7)
    assert root_lower**2 < alpha/(9*q*(1-q)) < root_upper**2
    ordered=F(9,16)*q*q*(1+root_upper)**2
    a0=2*s-F(3,2)*s*s
    g_octave=3*s*(1-3*s/4)
    g32=a0*F(33,32)
    for name,sw,upper in (("octave",g_octave,g_octave),("32 bins",g32,g32),
                          ("32:1 continuum",a0,g32),("half-line",a0,a0)):
        lower=alpha+switch_slope*sw
        cap=alpha+ordered*upper
        assert lower>cap
        print(name,"switch >=",float(lower),"ordinary <=",float(cap),"false alarm",float(alpha))
    # A rectangular rotation pulse of total half-angle pi/3 and duration w
    # adds at most (pi/3)*sqrt(s)*omega_max*w to the two-receiver gap.
    margin=alpha+switch_slope*a0-(alpha+ordered*g32)
    assert margin>F(355,113)/3*F(1,4)*F(7,100)
    # At q=3/4 the high-spin eigenvalue is largest at an interior forward strength.
    m=1/(4*q)+1/(16*(1-q))
    m_upper=F(763763,10**6)
    nuisance_upper=F(17788,10**6)
    assert m==F(7,12) and m_upper**2>m
    assert nuisance_upper**2>alpha*q/(16*(1-q))
    coh=(q*m_upper+nuisance_upper)**2
    assert alpha+coh*g32<F(4455,100000)
    assert alpha+coh*g_octave<F(6403,100000)
    assert (switch_slope*a0-coh*g32)>F(355,113)/3*F(1,4)*F(65,1000)
    return s


def many():
    q,s=F(3,4),F(1,64)
    eta,v=F(199,200),F(9999,10000)
    alpha=eta*(1-v)*q*(1-q)
    t=3*s*(1-3*s/4)
    detection=alpha+eta*(1+v)/2*q*q*t
    n=27
    alarm=1-(1-alpha)**n
    power=1-(1-detection)**n
    a, power_min=F(504,10**6),F(508,1000)
    assert alarm<a and power>power_min
    tmax=4*s*(1-s)
    c=1/(1-tmax)+q/(16*(1-q))
    length2=F(9,16)*q*q*tmax*(1+F(8,27)*c*tmax)**2
    theta2=29*length2
    cos_lower=1-theta2/2+theta2**2/24-theta2**3/720
    affinity_cap=F(161,10000)+F(7014,10000)
    assert F(161,10000)**2>a*power_min and F(7014,10000)**2>(1-a)*(1-power_min)
    assert cos_lower>affinity_cap
    print("27 octave shots: null alarm",float(alarm),"worst power",float(power),
          "29 ordinary excluded; cos lower",float(cos_lower))


if __name__ == "__main__":
    for a1 in (F(1,3),F(1,2),F(5,6)):
        for a2 in (F(1,3),F(1,2),F(5,6)):
            check_roc_witness(a1,a2)
    check_coherent_strengths()
    check_lag_design()
    detector()
    many()

