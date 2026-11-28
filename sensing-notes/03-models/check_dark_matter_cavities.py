"""Check the vacuum displacement certificate, acquisition-time controls, and blind counts."""

from decimal import Decimal, localcontext
from fractions import Fraction as F
from math import ceil, factorial, log, log1p, sqrt

import numpy as np


def bounds(s, r):
    c = r*s
    det = (1+s)**2-c*c
    corr, var = c/det, (s+s*s-c*c)/det
    pivot = corr*(1-corr)
    end = int(pivot // (var*var))
    tail = corr**end * (((end+1)*var*var-pivot)/(1-corr)
                        + var*var*corr/(1-corr)**2)
    absolute_sum = corr - var*var/(1-corr)**2 + 2*tail
    ordinary_miss = (1-var*var-corr*corr-2*absolute_sum)/det
    power = 2*(s+c)
    area = s*s-c*c
    switched_miss = (1/(1+power) + 1/(1+power+area))/2
    seed = area*(1+power)**2 / (4*power*(1+power+area))
    return ordinary_miss, switched_miss, seed


def verify_displacements():
    lower, switched_certificate, _ = bounds(F(9,40), F(23,100))
    assert F(642780,10**6) < lower < F(642781,10**6)
    assert F(634071,10**6) < switched_certificate < F(634072,10**6)
    s, r = F(9,25), F(3,10)
    _, switched, seed = bounds(s,r)
    c = s*r
    determinant = s*s-c*c
    q = c/determinant
    assert 0 < q <= 1
    constant = 1+2*s+determinant
    ordinary = 1/(constant+c*q)
    for value in (F(-1),F(0),F(2,5),F(1)):
        assert 1/(constant+c*(value+q)-determinant*value*q) == ordinary
    assert F(516305,10**6) < ordinary < F(516306,10**6)
    assert F(501699,10**6) < switched < F(501700,10**6)
    assert 1/(1+4*s) < switched < ordinary
    # Any circular-Gaussian signal can be generated from four independent real normals.
    nodes, weights = np.polynomial.hermite.hermgauss(24)
    x,y,z,w = np.meshgrid(nodes,nodes,nodes,nodes,indexing="ij")
    weights4 = np.einsum("i,j,k,l->ijkl",weights,weights,weights,weights)/np.pi**2
    fs, fr = float(s),float(r)
    alpha = sqrt(fs)*(x+1j*y)
    beta = fr*alpha + sqrt(fs*(1-fr**2))*(z+1j*w)
    survival = np.exp(-abs(alpha+beta)**2) * np.cos((beta*alpha.conj()).imag)**2
    np.testing.assert_allclose(np.sum(weights4*survival),float(switched),atol=3e-11)
    ordered = np.exp(-abs(float(q)*alpha+beta)**2 - (1-float(q)**2)*abs(alpha)**2)
    np.testing.assert_allclose(np.sum(weights4*ordered),float(ordinary),atol=3e-10)
    # Independently check the vector witness on a known null-vacuum unitary that
    # mixes the one- and two-photon states, so it does not preserve photon number.
    weight = np.exp(-(abs(alpha)**2+abs(beta)**2)/2 - float(q)*alpha.conj()*beta)
    np.testing.assert_allclose(np.sum(weights4*abs(weight)**2),float(ordinary),atol=1e-9)
    cosine, sine = np.cos(.38), np.sin(.38)
    incoming = [1, cosine*alpha-sine*alpha**2/sqrt(2), sine*alpha+cosine*alpha**2/sqrt(2)]
    weighted = weights4*weight*np.exp(-(abs(alpha)**2+abs(beta)**2)/2)
    for number in range(4):
        total = 0j
        for initial, amplitude in enumerate(incoming):
            element = sum(beta**(number-k)*(-beta.conj())**(initial-k)
                          / (factorial(number-k)*factorial(initial-k)*factorial(k))
                          for k in range(min(number,initial)+1))
            total += np.sum(weighted*amplitude*element)*sqrt(factorial(number)*factorial(initial))
        np.testing.assert_allclose(total, float(ordinary) if number==0 else 0.,atol=5e-9)
    # The one-photon receiver projects onto the original Fock number after both kicks.
    p1 = np.exp(-abs(alpha+beta)**2) * (1-abs(alpha+beta)**2)**2
    p0 = np.exp(-abs(alpha+beta)**2)
    seeded = (1-float(seed))*p0 + float(seed)*p1
    np.testing.assert_allclose(np.sum(weights4*seeded),float(switched),atol=3e-10)
    for u in np.linspace(0,2,101):
        v = 2-u
        power = fs*(u*u+v*v+2*fr*u*v)
        area = fs*fs*(1-fr*fr)*(u*v)**2
        miss = (1/(1+power) + 1/(1+power+area))/2
        assert miss >= float(1/(1+4*s))-1e-14
    print(f"Fixed windows: switch hit {float(1-switched):.9f}; optimal ordinary hit "
          f"{float(1-ordinary):.9f}; relative gain {float((1-switched)/(1-ordinary)-1):.6%}.")
    print(f"Two-time single hold: hit {float(1-1/(1+4*s)):.9f}. "
          f"Seed fraction matching switch {float(seed):.9f}.")
    print(f"Independent-pair saving at small miss rate: {1-log(float(ordinary))/log(float(switched)):.6%}.")
    print(f"Separate Gaussian certificate, s=0.225, r=0.23: ordinary miss >= {float(lower):.9f}; "
          f"switched miss {float(switched_certificate):.9f}.")


def thermal_cdf(limit, repeats, mean):
    probability = (1+mean)**(-repeats)
    total = probability
    for count in range(1,limit+1):
        probability *= Decimal(repeats+count-1)/count * mean/(1+mean)
        total += probability
    return total


def verify_blind_counting():
    with localcontext() as ctx:
        ctx.prec = 60
        bins, trials, threshold = 64, 262, 8
        baseline, excess = Decimal(".01"), Decimal(".02")
        quiet = thermal_cdf(threshold-1,trials,baseline)
        active = thermal_cdf(threshold-1,trials,baseline+excess)
        false_alarm, miss = 1-quiet**bins, active*quiet**(bins-1)
        assert max(false_alarm, miss) < Decimal(1)/3
        ratio = float(excess**2/(baseline*(1+baseline)))
        lower = ceil(log1p(4*bins/9)/(-log1p(-ratio)))
        assert lower == 84
        print(f"Blind 64-bin thermal test: {trials} blocks, false alarm {false_alarm:.7f}, "
              f"miss {miss:.7f}; all output measurements need at least {lower} blocks.")


if __name__ == "__main__":
    verify_displacements()
    verify_blind_counting()
