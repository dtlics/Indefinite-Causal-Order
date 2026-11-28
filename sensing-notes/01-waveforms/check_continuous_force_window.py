"""A random-phase continuous force, an endpoint kick, and an exact energy-one benchmark."""
import cmath
import math
from fractions import Fraction as Q


def laguerre(n, x):
    return sum(Q((-1)**k * math.comb(n, k), math.factorial(k)) * x**k for k in range(n+1))


def energy_one_certificate(x):
    # L_n(x) >= 1-n*x for n=0,1 and explicitly up to the global -exp(x/2) bound.
    # exp(x/2) <= 1/(1-x/2) for the rational inputs used below.
    cutoff = math.ceil((1 + 1 / (1-x/2)) / x)
    assert all(laguerre(n, x) >= 1-n*x for n in range(cutoff+1))
    assert 1-cutoff*x <= -1/(1-x/2)


def angular_average(function, count=8192):
    return sum(function(2*math.pi*j/count) for j in range(count)) / count


def displacement_path(steps):
    z, phase = 0j, 0.
    for w in steps:
        phase += (w*z.conjugate()).imag
        z += w
    return z, phase


def half_integral(delta, start, end):
    return (end-start if delta == 0 else
            (cmath.exp(1j*delta*end)-cmath.exp(1j*delta*start))/(1j*delta))


if __name__ == "__main__":
    for x in (Q(1,25), Q(1,4), Q(1)):
        energy_one_certificate(x)
        xf, radius = float(x), math.sqrt(float(x))
        bessel = angular_average(lambda t: math.cos(4*radius*math.sin(t)))
        miss_cat = math.exp(-xf)*(1+bessel)/2
        # Strip known endpoint pulses by comparing each branch to its no-force evolution.
        def null_overlap(phi):
            alpha = radius*cmath.exp(1j*phi)
            early = displacement_path([1., alpha, -1.])
            late = displacement_path([-1., alpha, 1.])
            assert abs(early[0]-alpha) < 1e-12 and abs(late[0]-alpha) < 1e-12
            return math.exp(-xf)*abs((cmath.exp(1j*early[1])+cmath.exp(1j*late[1]))/2)**2
        assert abs(angular_average(null_overlap)-miss_cat) < 2e-12
        miss_fock = math.exp(-xf)*(1-xf)**2
        print(f"x={xf:4.2f}: single-shot hits vacuum={-math.expm1(-xf):.8f}, "
              f"centered switch={1-miss_cat:.8f}, optimum Fock={1-miss_fock:.8f}")
    for detuning in (-math.pi, math.pi):
        first = half_integral(detuning, 0, .5)
        last = half_integral(detuning, .5, 1)
        ordinary = abs(first + last)
        shaped = abs(1j*first + last)
        assert abs(ordinary - 2/math.pi) < 1e-13
        expected = 0 if detuning < 0 else 2*math.sqrt(2)/math.pi
        assert abs(shaped-expected) < 1e-13
        print(f"detuning*T/pi={detuning/math.pi:+.0f}: plain={ordinary:.8f}, midpoint rotation={shaped:.8f}")
    print("Exact rational energy certificates, Weyl paths, and frequency-filter tests passed.")
