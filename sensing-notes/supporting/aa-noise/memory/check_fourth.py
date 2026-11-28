"""Replay the nonlinear magnetic-noise example with Python 3, standard library."""
from fractions import Fraction as F
from math import cos, exp, log, pi, sin, sqrt


def close(a, b, tol=1e-9):
    assert abs(a-b) < tol, (a, b)


def t_at(k, x, y):
    p = exp(-k*y)
    return p*sin(k*x)**2 + 2*(1-p)/3


def gradient(k, x, y):
    p = exp(-k*y)
    return [k*p*sin(2*k*x), k*p*(2/3-sin(k*x)**2)]


def fourth(k, x, y):
    p = exp(-k*y)
    # Independent Maxwell(1) radii supply E[R_0^2 R_k^2] = 9.
    # At least one isotropic reset makes E[(n dot m)^2] = 1/3.
    raw = 9*(p*cos(k*x)**2+(1-p)/3)
    connected = raw-3   # Gaussian Wick contraction for covariance I.
    return connected/6


def det(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def verify():
    # Gaussian vector radius has density sqrt(2/pi) r^2 exp(-r^2/2).
    # Direct numerical quadrature checks the calibration rather than assuming it.
    step=0.001
    integral=sum(sqrt(2/pi)*((i+.5)*step)**2*exp(-((i+.5)*step)**2/2)
                 *cos((i+.5)*step)*step for i in range(12000))
    close(integral, 0, 1e-12)
    x,y = pi/24,.1
    ts=[t_at(k,x,y) for k in (1,2)]
    g=[gradient(k,x,y) for k in (1,2)]
    f=[1/(2*t*(2-t)) for t in ts]
    ordered_upper=[0.771302/(4*t) for t in ts]  # t <= 1/4
    info=[[sum(.5*f[k]*g[k][i]*g[k][j] for k in range(2))
           for j in range(2)] for i in range(2)]
    for k in (1,2):
        close(fourth(k,x,y), exp(-k*y)*(.25+.75*cos(2*k*x)))
        close(fourth(k,x,y), 1-1.5*ts[k-1])
        h=1e-6
        close(g[k-1][0],(t_at(k,x+h,y)-t_at(k,x-h,y))/(2*h))
        close(g[k-1][1],(t_at(k,x,y+h)-t_at(k,x,y-h))/(2*h))
        assert f[k-1] > 1.2965*ordered_upper[k-1]
    close(det(g), -.25129494642788)
    close(det(info), .08128259517667413)
    # Zero-precession special case: p = exp(-r L), t = 2(1-p)/3.
    p = F(5,8)
    t = F(2,3)*(1-p)
    assert t==F(1,4)
    fisher_p=F(4,9)/(2*t*(2-t))
    assert fisher_p==F(32,63) and fisher_p*p*p==F(25,126)
    # An internally calibrated design. Schur-complement lower bound on
    # the two-dimensional information, relative to the ordered upper.
    pilot_t=[t_at(k,.05,.005) for k in (1,2)]
    pilot_f=[1/(2*t*(2-t)) for t in pilot_t]
    nuisance=sum(.5*f*(4*t)**2 for f,t in zip(pilot_f,pilot_t))
    fraction=.93
    factor=8*fraction*(1-fraction)/(8*(1-fraction)+fraction*nuisance)
    ratio=min(f/(.771302/(4*t)) for f,t in zip(pilot_f,pilot_t))
    assert factor>.865 and ratio>1.30028 and factor*ratio>1.124
    assert abs(det([gradient(k,.05,.005) for k in (1,2)]))>.10
    # For the non-precessing reset clock, the two analytic inequalities
    # in lag_rate.md bound the optimized fixed-order rate at every lag.
    u=F(385651,500000)
    assert u==F(771302,1000000)
    lo,hi=F(212,1000),F(214,1000)
    assert lo*(lo+F(1,10)) < F(1,15) < hi*(hi+F(1,10))
    z=F(3,2)*lo
    assert hi/(hi+F(1,10))/(1+z+z*z/2)<F(1,2)
    for v in [F(3,10),F(3,4),F(11,10),F(2)]:
        assert 3-7*v+3*v*v+F(5,3)*v**3 == (v-F(3,4))**2*(F(5,3)*v+F(11,2))+F(5,16)*v-F(3,32)
    y0=log(5/4)
    sw_rate=4*y0*y0/(7*(y0+.1))
    assert sw_rate/(float(u)/12)>1.3698
    print("Charged-lag switch rate times r",sw_rate,
          "ordered upper",float(u)/12,"ratio",sw_rate/(float(u)/12))
    return ts,g,info


if __name__=="__main__":
    ts,g,info=verify()
    print("Effective t for two lag settings",ts)
    print("Jacobian",g,"determinant",det(g))
    print("Switch information per pair",info,"determinant",det(info))
    print("Fourth-moment, Maxwell integral, and finite-difference checks passed.")
