"""Outward-rounded check for rectangular pulses in a rotating spin director."""

from dataclasses import dataclass
from fractions import Fraction
from math import cos, factorial, isqrt, pi, sin, sqrt


SCALE = 10**15


@dataclass(frozen=True)
class Interval:
    lo: int
    hi: int

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        candidates = [a*b for a in (self.lo, self.hi) for b in (other.lo, other.hi)]
        return Interval(min(candidates)//SCALE, -(-max(candidates)//SCALE))

    def divided(self, n):
        assert n > 0
        return Interval(self.lo//n, -(-self.hi//n))


def rational(p, q=1):
    return Interval(p*SCALE//q, -(-p*SCALE//q))


def arctan_bounds(d):
    partial = sum(Fraction((-1)**j, (2*j+1)*d**(2*j+1)) for j in range(16))
    return partial, partial + Fraction(1, 33*d**33)


def checked_constants():
    a, b = arctan_bounds(5)
    c, d = arctan_bounds(239)
    pi = Interval(3141592653589793, 3141592653589794)
    assert Fraction(pi.lo, SCALE) < 16*a-4*d < 16*b-4*c < Fraction(pi.hi, SCALE)
    zlo = isqrt(15*SCALE**2)
    z = Interval(zlo, zlo+1).divided(4)
    return pi.divided(3), z


def cosine_and_sinc(y):
    """cos(sqrt(y)) and sinc(sqrt(y)); valid also for y=0."""
    assert 0 <= y.lo <= y.hi < 2*SCALE
    power = rational(1)
    cosine = sinc = rational(1)
    for j in range(1, 13):
        power = power*(-y)
        cosine = cosine + power.divided(factorial(2*j))
        sinc = sinc + power.divided(factorial(2*j+1))
    assert 2**13*SCALE < factorial(26)
    remainder = Interval(-1, 1)
    return cosine + remainder, sinc + remainder


def pulse(k, sign, area, z_axis):
    half = k.divided(2)
    u = (rational(sign) * area).divided(4)
    v = rational(sign) * area * z_axis - half
    c, t = cosine_and_sinc(u*u + v*v)
    c_frame, t_frame = cosine_and_sinc(half*half)
    s_frame = half*t_frame
    return c*c_frame-v*t*s_frame, u*t, c*s_frame+v*t*c_frame


def mean(products):
    left, right = products
    return (left + right).divided(2)


def time_ordered_check():
    # Multiply small rectangular pieces of the laboratory-frame Hamiltonian.
    steps = 2400
    s, z = 0.25, sqrt(15)/4
    area, z_interval = checked_constants()
    for index, sign in ((13, 1), (71, -1), (160, 1), (160, -1)):
        k = index/400
        a = pi/(3*steps)
        c, u = cos(a), sign*sin(a)
        A, x, y, v = 1., 0., 0., 0.
        for n in range(steps):
            phase = k*((n+0.5)/steps-0.5)
            bx, by, bz = u*s*cos(phase), u*s*sin(phase), u*z
            A, x, y, v = (c*A-bx*x-by*y-bz*v,
                          c*x+A*bx+by*v-bz*y,
                          c*y+A*by+bz*x-bx*v,
                          c*v+A*bz+bx*y-by*x)
        exact = pulse(rational(index, 400), sign, area, z_interval)
        assert abs(y) < 1e-10
        for coeff, bounds in zip((A, x, v), exact):
            assert bounds.lo/SCALE-1e-8 < coeff < bounds.hi/SCALE+1e-8


def verify():
    time_ordered_check()
    area, z_axis = checked_constants()
    zero = [pulse(rational(0), sign, area, z_axis) for sign in (1, -1)]
    # Grid spacing 1/400; any point is at most 1/800 from a grid center.
    # Each SU(2) coefficient has derivative norm <= area*sin(beta)/4 < .066.
    deviation = rational(66, 1000).divided(800)
    moment_error = deviation + deviation
    max_gate = rational(1755, 100000)
    lower_x, lower_z = rational(464, 10000), rational(7028, 10000)
    lower_a, upper_ax = rational(2498, 10000), rational(81, 10000)
    for i in range(161):
        waves = [pulse(rational(i, 400), sign, area, z_axis) for sign in (1, -1)]
        for wave, ideal in zip(waves, zero):
            distance2 = rational(0)
            for x, y in zip(wave, ideal):
                diff = x-y
                distance2 = distance2 + diff*diff
            assert distance2.hi < ((max_gate-deviation)*(max_gate-deviation)).lo
        A = mean([a*a for a, x, z in waves])
        X = mean([x*x for a, x, z in waves])
        Z = mean([z*z for a, x, z in waves])
        AX = mean([a*x for a, x, z in waves])
        for val, bound in ((A, lower_a), (X, lower_x), (Z, lower_z)):
            assert val.lo - moment_error.hi > bound.hi
        assert max(abs(AX.lo), abs(AX.hi)) + moment_error.hi < upper_ax.lo
    dark = lower_x*lower_z*rational(2) + (lower_x*lower_x).divided(2)
    bright = rational(2)*(lower_a*(lower_x+lower_z)-upper_ax*upper_ax)
    power = rational(8955, 10000)*dark + rational(45, 10000)*bright
    assert power.lo > rational(61052, 10**6).hi
    # Independent enclosure of the ideal ordinary upper for 32 harmonics.
    q, alpha = Fraction(3, 4), Fraction(27, 16000)
    A0 = Fraction(61, 512)
    root = Fraction(31623, 10**6)
    assert root**2 > alpha/(9*q*(1-q))
    ideal = alpha + 9*q*q/16*(1+root)**2*A0*Fraction(33, 32)
    p_root = rational(207512, 10**6)
    assert Fraction(p_root.lo, SCALE)**2 > ideal
    ordinary = p_root + max_gate*rational(2)
    ordinary = ordinary*ordinary
    assert ordinary.hi < rational(58862, 10**6).lo
    print(f"All k in [0, .40]: switched power > {power.lo/SCALE:.9f}, "
          f"ordinary power < {ordinary.hi/SCALE:.9f}, null {float(alpha):.7f}")
    # For adjustable areas <= pi/3 and k<=.25, use uniform Duhamel bound.
    adaptive = p_root + area.divided(32)
    adaptive = adaptive*adaptive
    assert adaptive.hi < rational(57716, 10**6).lo
    print(f"All k in [0, .25], adjustable pulse area: ordinary < {adaptive.hi/SCALE:.9f}")
    # Coherent positive-gain register: compare with the stronger ideal ordinary tester.
    sqrt_m, sqrt_noise = Fraction(763763, 10**6), Fraction(17788, 10**6)
    assert sqrt_m**2 > Fraction(7, 12) and sqrt_noise**2 > alpha*q/(16*(1-q))
    coherent_base = alpha + (q*sqrt_m+sqrt_noise)**2*A0*Fraction(33, 32)
    coherent_root = rational(211058, 10**6)
    assert Fraction(coherent_root.lo, SCALE)**2 > coherent_base
    coherent = coherent_root + area.divided(32)
    coherent = coherent*coherent
    assert coherent.hi < rational(59431, 10**6).lo
    print(f"All k in [0, .25], coherent positive gains: ordinary < {coherent.hi/SCALE:.9f}")


if __name__ == "__main__":
    verify()
