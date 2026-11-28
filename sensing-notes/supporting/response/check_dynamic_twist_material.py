"""Check trajectory identities and illustrative Gaussian errors for dynamic twist."""

from cmath import exp as phasor
from math import exp, log, pi, radians
from random import Random


def half_turn(phi, spin, harmonic):
    """Return the flipped extremal spin and amplitude, dropping one common phase."""
    return -spin, phasor(1j * spin * harmonic * phi)


def route(angles, spin, harmonic, invert_after_first=False):
    weight = 1
    for index, phi in enumerate(angles):
        spin, phase = half_turn(phi, spin, harmonic)
        weight *= phase
        if invert_after_first and index == 0:
            spin = -spin
    return spin, weight


def relative(left, right):
    return left * right.conjugate()


def main():
    rng = Random(471)
    for _ in range(250):
        ae, be, al, bl = [rng.uniform(-pi, pi) for _ in range(4)]
        for m in (2, 4, 6):
            for sign in (-1, 1):
                target = phasor(1j * m * (ae-be + sign*(al-bl)))
                early, late = 1, -sign
                # A single particle through opposite routes, one per bin.
                spin_left, left = route([ae, bl], early, m, sign == -1)
                spin_right, right = route([be, al], early, m, sign == -1)
                assert spin_left == spin_right
                assert abs(relative(left, right)-target) < 1e-13
                # One particle, fixed A then B, coherent early/late passage.
                _, left = route([ae, be], early, m)
                _, right = route([al, bl], late, m)
                assert abs(relative(left, right)-target) < 1e-13
                # Independent A and B analyzers on two time-bin-entangled probes.
                left = half_turn(ae, early, m)[1] * half_turn(bl, late, m)[1]
                right = half_turn(al, late, m)[1] * half_turn(be, early, m)[1]
                assert abs(relative(left, right)-target) < 1e-13
                # Verify the bound before taking the ensemble expectation.
                drift_e, drift_l = [rng.uniform(-0.2, 0.2) for _ in range(2)]
                _, left = route([ae, be+drift_e], early, m)
                _, right = route([al, bl+drift_l], late, m)
                assert abs(relative(left, right)-target) <= m*(abs(drift_e)+abs(drift_l)) + 1e-12
    for m in (2, 4):
        visibility = exp(-2*m*m*radians(1)**2)
        print(f"m={m}, four independent one-degree RMS errors: visibility={visibility:.8f}")
    m, variance, covariance = 2, radians(12)**2, radians(12)**2/2
    plus = exp(-m*m*(variance+covariance))
    minus = exp(-m*m*(variance-covariance))
    assert abs(log(minus/plus)/(2*m*m)-covariance) < 1e-14
    print(f"12-degree Gaussian relative twist, correlation 1/2: |F+|={plus:.8f}, |F-|={minus:.8f}")
    print("Both signs checked on 250 sample four-angle histories for all three receiver geometries.")


if __name__ == "__main__":
    main()
