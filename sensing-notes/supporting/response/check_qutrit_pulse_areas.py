"""Finite pulse areas for a shared-basis three-mode switch."""

from fractions import Fraction as F
from itertools import product
from math import cos, factorial, pi

import numpy as np


PI_LO = F(3141592653589793,10**15)
PI_HI = PI_LO + F(1,10**15)
ROOT3_LO = F(1732050807568877,10**15)
assert ROOT3_LO**2 < 3 < (ROOT3_LO+F(1,10**15))**2


def directed_weight_lower(degrees):
    lo,hi = [value*degrees/180 for value in (PI_LO,PI_HI)]
    # The waveform ranges are all in [pi/2,pi], where sine and cosine decrease.
    sin_lo = sum((-1)**k*hi**(2*k+1)/factorial(2*k+1) for k in range(12))
    cos_hi = sum((-1)**k*lo**(2*k)/factorial(2*k) for k in range(13))
    return 4*ROOT3_LO*sin_lo*(1-cos_hi)/9


def matrix_test():
    omega = np.exp(2j*pi/3)
    z = np.diag([1,omega,omega**2])
    x = np.roll(np.eye(3,dtype=complex),1,axis=0)
    angles = [pi/2, 1.82, 2*pi/3, 2.27, 5*pi/6]
    def amplitudes(phi):
        return [(1+2*cos(phi-2*pi*k/3))/3 for k in range(3)]
    for alpha in angles:
        a = sum(t*np.linalg.matrix_power(z,k) for k,t in enumerate(amplitudes(alpha)))
        for beta in angles:
            for sign in (-1,1):
                amps = amplitudes(beta)
                b = sum(t*np.linalg.matrix_power(x,sign*k) for k,t in enumerate(amps))
                assert np.allclose(a.conj().T@a,np.eye(3))
                assert np.allclose(b.conj().T@b,np.eye(3))
                measured = np.trace((b@a).conj().T@(a@b))/3
                theory = sum(t*t*u*u*omega**(sign*k*m) for k,t in enumerate(amplitudes(alpha))
                             for m,u in enumerate(amps))
                assert abs(theory-measured)<1e-12

    # One independent kick versus a block of two independent kicks, all from
    # the same noisy device and with the same hidden external mode frame.
    p = (1+1/np.sqrt(3))/2
    for sign in (-1,1):
        kicks = [z, np.linalg.matrix_power(x,sign)]
        probs = [p,1-p]
        fringe = 0j
        for i,j,k in product(range(2),repeat=3):
            first = kicks[i]
            block = kicks[j]@kicks[k]
            fringe += probs[i]*probs[j]*probs[k]*np.trace((block@first).conj().T@(first@block))/3
        assert abs(sign*fringe.imag-.25)<1e-12


def test():
    matrix_test()
    for width, contrast, threshold in [(20,F(1),F(83066,100000)),
                                       (10,F(72,100),F(79258,100000)),
                                       (24,F(1),F(79011,100000))]:
        weight = min(directed_weight_lower(120-width),directed_weight_lower(120+width))
        p = (1+contrast*ROOT3_LO*weight**2/2)/2
        ordinary_upper = (1+1/ROOT3_LO)/2
        assert p > threshold > ordinary_upper
        print(f"both pulses +/-{width} deg, visibility*survival={float(contrast):.2f}, "
              f"worst switch success >= {float(p):.9f}, definite-order minimax <= {float(ordinary_upper):.9f}")


if __name__ == "__main__":
    test()
