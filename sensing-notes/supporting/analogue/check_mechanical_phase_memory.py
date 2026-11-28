"""Verify phase drift between packets, chronological doublet and finite decisions."""

from math import comb, cos, exp, pi, sin, sqrt

import numpy as np


def success_error(shots,bias):
    p = (1+bias)/2
    # Fair ties allow removal of the last measurement for even sample counts.
    if shots == 0:
        return .5
    if shots % 2 == 0:
        return success_error(shots-1,bias)
    return sum(comb(shots,k)*p**k*(1-p)**(shots-k) for k in range(shots//2+1))


def finite_budget(bias,kept=1):
    def error(n):
        if kept == 1:
            return success_error(n,bias)
        return sum(comb(n,k)*kept**k*(1-kept)**(n-k)*success_error(k,bias)
                   for k in range(n+1))
    return next((n,error(n)) for n in range(1,200) if error(n) <= .05)


def physical_doublet():
    rng = np.random.default_rng(104)
    chi = pi/4
    attenuation = exp(-chi/4)
    for _ in range(20):
        q1,q2 = rng.uniform(-pi,pi,2)
        sign = rng.choice([-1,1])
        z1,z2 = attenuation*np.exp(1j*(q1+sign*chi)), attenuation*np.exp(1j*q2)
        def output(z):
            return np.array([[1,z.conjugate()],[z,1]])/2
        rho = np.kron(output(z1),output(z2))
        sector = rho[np.ix_([1,2],[1,2])]
        expected = attenuation**2*np.exp(1j*(q1-q2+sign*chi))
        assert np.isclose(sector.trace(),.5)
        np.testing.assert_allclose(sector*2,output(expected),atol=1e-13)
        bell = np.array([0,1,1,0])/sqrt(2)
        schur = np.kron(output(z1)*2,output(z2)*2)
        state = schur*np.outer(bell,bell)
        np.testing.assert_allclose(state[np.ix_([1,2],[1,2])],output(expected),atol=1e-13)


def matched_local_visibility(lam,retention):
    # Independent biased Bernoulli signs suffice for the claimed phase laws.
    # Each calibrated local marginal and the differential harmonic are checked.
    assert lam <= sqrt(retention)
    mean = np.zeros(3)
    for shared in (-1,1):
        for first in (-1,1):
            for second in (-1,1):
                prob = ((1+shared*lam/sqrt(retention))*(1+first*sqrt(retention))
                        *(1+second*sqrt(retention))/8)
                mean += prob*np.array([shared*first,shared*second,first*second])
    np.testing.assert_allclose(mean,[lam,lam,retention],atol=1e-14)


if __name__ == "__main__":
    physical_doublet()
    base = exp(-pi/8)*sin(pi/4)
    for g in (1.,.98,.9,.8,.5,.05**2):
        matched_local_visibility(.05,g)
    for g,need in [(1.,11),(.98,11),(.9,13),(.8,17),(.5,47)]:
        n,er = finite_budget(g*base)
        assert n == need
        print(f"differential visibility {g:.2f}: {2*n} packets, error={er:.8f}")
    threshold = .5
    hi = 1.
    for _ in range(58):
        mid = (threshold+hi)/2
        if success_error(11,mid*base)>.05:
            threshold = mid
        else:
            hi = mid
    print(f"22-packet contrast threshold {hi:.9f}")
    for efficiency,bias in [(1.,base),(.5,base),(1.,base/2)]:
        n,er = finite_budget(bias,efficiency)
        print(f"kept={efficiency:.1f}, signed contrast={bias:.7f}: {2*n} packets, error={er:.7f}")
