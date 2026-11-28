"""Readout, calibration and temperature checks for dephased thermal contacts.

Python 3 standard library. The two exact per-pair upper bounds used below
are certified by verify_dephased.py in the same directory.
"""
from fractions import Fraction as F
from math import atanh, log, sqrt
from verify_dephased import add, model, pos, scale

def readout(g, b, r, visibility):
    d = g * g / 8
    p = g * (1 - b) / 2 - d * (1 + r)
    s = (3 - 2 * b * b - (1 - g)**2) / 4
    vector_minus = visibility * p + (1 - visibility) * s / 2
    control_minus = visibility * p + (1 - visibility) / 2
    slope = visibility * d
    vector_variance = vector_minus * (1 - vector_minus / s)
    control_variance = control_minus * (1 - control_minus)
    # The empirical sufficient statistics are the minus-vector and total-vector
    # fractions. Their covariance per specimen is p_minus * (1 - s).
    k = visibility * g / (2 * b) + (1 - visibility) / 2
    nuisance_variance = (vector_minus * (1 - vector_minus)
                         - 2 * k * vector_minus * (1 - s)
                         + k * k * s * (1 - s))
    return (slope**2 / vector_variance, slope**2 / control_variance,
            slope**2 / nuisance_variance)

def check(g, b, r, ordered, delta):
    # With V<=1, the denominator for unknown b is a concave quadratic
    # in minus-vector probability. Its derivative is 1-2p_minus-2k(1-s);
    # verify at r=0, where p_minus is largest.
    vis = F(999, 1000)
    s = (3 - 2*b*b - (1-g)**2)/4
    p0 = vis*(g*(1-b)/2 - g*g/8) + (1-vis)*s/2
    k = vis*g/(2*b) + (1-vis)/2
    assert 1-2*p0-2*k*(1-s)>0
    for other_r in (0, r, 1):
        for v in (1, vis):
            full, control, nuisance = readout(g, b, other_r, v)
            assert full >= nuisance > ordered/delta
            assert full >= control > 0
    full, control, nuisance = readout(g, b, r, 1)
    th = 4 * r * (1-r)**2 * atanh(sqrt(float(r)))**2
    logt_info = float(full) * th
    print(f"g={g}, B={b}, r={r}, coherent ordinary upper {float(ordered):.10g}")
    print(f" perfect control-only FI {float(control):.10g}; B-unknown FI {float(nuisance):.10g}")
    print(f" perfect B-unknown gain {float(nuisance / ordered):.8f}")
    print(f" all r, B unknown, V=.999 gain >= {float(readout(g,b,F(0),vis)[2]*delta/ordered):.8f}")
    # With probability 1-eta the two axes are independently uniform and the
    # pair has no r dependence. Even flagging that event to the ordinary
    # receiver cannot give it more than eta times its common-axis upper bound.
    eta = F(99,100)
    contraction = (2*b + 1-g)/3
    reset_p = 3*(1-contraction)**2/8
    reset_s = 3*(1-contraction**2)/4
    mixed_s = eta*s + (1-eta)*reset_s
    mixed_p = eta*(g*(1-b)/2 - g*g/8) + (1-eta)*reset_p
    mixed_p = vis*mixed_p + (1-vis)*mixed_s/2
    assert 0 < mixed_p < mixed_s/2
    reset_fi = (eta*vis*g*g/8)**2/(mixed_p*(1-mixed_p/mixed_s))
    reset_gain = delta*reset_fi/(eta*ordered)
    assert reset_gain>1
    print(f" all r, eta=.99, V=.999, B calibrated gain >= {float(reset_gain):.8f}")
    # Isotropic diffusion of the two module axes between encounters,
    # with each orientation approximately fixed over its individual exposure.
    c = F(199,200) if g==F(1,50) else F(399,400)
    w = c**3
    j, derivative = model(g,b,r)
    aligned, _ = model(g,b,F(0))
    independent, _ = model(1-contraction,contraction,F(0))
    close = F(99,100)
    for endpoint in (0,1):
        mixed = add(scale(aligned,w),scale(independent,1-w),
                    scale(derivative,c*endpoint))
        pos(add(mixed,scale(j,-close)))
    # Compared with J(r) used in the certificate, the new derivative is cJ'.
    # The choice cQ bounds coherent ordinary FI per pair by c² U / close.
    extra = (1-g-b)**2*(1-w)/6
    s_brown = s + extra
    p_brown = g*(1-b)/2 - g*g/8 + extra
    p_brown = vis*p_brown + (1-vis)*s_brown/2
    assert 0 < p_brown < s_brown/2
    brown_gain = close*(vis*g*g/8)**2/(p_brown*(1-p_brown/s_brown)*ordered)
    assert brown_gain>1
    print(f" all r, Brownian axis correlation {c}, V=.999 gain >= {float(brown_gain):.8f}")
    print(f" local F_logT {logt_info:.10g}, ideal pairs for 10% s.e. {100/logt_info:.0f}")
    print(f" exponential T1/T2 {log(float(b))/log(float(1-g)):.6g}")

if __name__ == "__main__":
    check(F(1,50),F(1,4),F(1,2),F(2627079,10**13),F(249,250))
    check(F(4,125),F(11,20),F(3,5),F(21636781,10**13),F(99,100))
