"""Chronological phase readout of a product of quadratures."""

from cmath import exp
from itertools import product
from math import cos, pi, prod, sin

from check_wilson_bispectrum import first_passing, parity_error, triplet_mean


def cycled_mean(angles):
    r = len(angles)
    return sum(prod(s)*exp(1j*sum(a*v for a,v in zip(angles,s)))*(-1j)**r
               for s in product((-1,1),repeat=r)).real/2**r


def check_locked_wave(psi):
    n = 72
    grid = [2*pi*j/n for j in range(n)]
    single = parity = 0.0
    for u,v in product(grid,repeat=2):
        phases = [0.43*cos(u), 1.4*cos(v), 0.77*cos(u+v+psi)]
        single += sin(sum(phases))
        parity -= prod(sin(t) for t in phases)
    assert abs(single-parity) < n*n*2e-14
    assert abs(single/n**2-triplet_mean((.43,1.4,.77),psi)) < 2e-14


if __name__ == "__main__":
    angles = [.3, -.7, 1.8, 2.14, -1.71, .97]
    for r in range(1,7):
        assert abs(cycled_mean(angles[:r])-prod(sin(t) for t in angles[:r])) < 2e-15
    for phi in [0,.49,pi]:
        check_locked_wave(phi)
    for x in angles:
        assert abs(2*cos(pi/4+x)**2-1+sin(2*x)) < 2e-15
    for gain,expected in [(1,2215),(2,110)]:
        bias = .9**3*abs(triplet_mean([gain*.7]*3,phase_sd=.35))
        n = first_passing(.8**3,bias)
        assert n == expected
        assert parity_error(n-1,.8**3,bias)>.05>parity_error(n,.8**3,bias)
        print(f"gain {gain}, 95% sign decision: {n} source triplets, "
              f"error {parity_error(n,.8**3,bias):.9f}")
