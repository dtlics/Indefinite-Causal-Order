"""Check marked/idle/loss instruments, their filtered dilation, and the example."""

from fractions import Fraction
from math import ceil, factorial, sqrt

import numpy as np


def dilation(modes, mark, g, ell, lam, keep):
    # Column 0 is a bypass. The address is a protected register on failure.
    # Distinct rows carry orthogonal received flags and environmental tag modes.
    out = np.zeros((1 + 4*modes, 1 + modes))
    out[0, 0] = 1
    for j in range(modes):
        sign = -1 if j == mark else 1
        unique_filter = keep if j == mark else 1
        out[1+j, 1+j] = sign*sqrt(g)
        out[1+modes+j, 1+j] = sqrt(1-g-ell)
        out[1+2*modes+j, 1+j] = sqrt(ell*(1-lam))
        out[1+3*modes+j, 1+j] = unique_filter*sqrt(ell*lam)
    return out


def check_interpolation(g, ell, lam):
    p = ell*lam
    b = p/(p+2*g)
    z = 1-2*g-p*(1-b)
    v = 1-p*(1-b*b)
    assert (1-z)**2/(1-v) == 4*g*(g+p)/p

    modes, mark = 5, 2
    null = dilation(modes, None, float(g), float(ell), float(lam), 1)
    assert np.allclose(null.T @ null, np.eye(modes+1))
    for keep in (1, b):
        marked = dilation(modes, mark, float(g), float(ell), float(lam), float(keep))
        overlap = np.eye(modes+1)
        overlap[1+mark, 1+mark] = float(1-2*g-p*(1-keep))
        norm = np.eye(modes+1)
        norm[1+mark, 1+mark] = float(1-p*(1-keep*keep))
        assert np.allclose(null.T @ marked, overlap)
        assert np.allclose(marked.T @ marked, norm)

    # On a protected bus the unique tag is unobserved. Its trace gives the
    # advertised Schur action on general input density matrices.
    eye = np.eye(modes)
    tag = np.vstack((sqrt(1-float(lam))*np.ones((1, modes)), sqrt(float(lam))*eye))
    gram = tag.T @ tag
    psi = np.arange(1, modes+1) + 1j*np.arange(modes)
    rho = np.outer(psi, psi.conj())/np.vdot(psi, psi)
    reduced = sum(row[:, None]*rho*row.conj()[None, :] for row in tag)
    assert np.allclose(gram*rho, reduced)
    assert np.allclose(reduced, (1-float(lam))*rho + float(lam)*np.diag(rho.diagonal()))


def check_example():
    modes, delta, ell = 2**20, .05, .01
    # Alternating Bessel series with |next term| < 1e-55.
    j0 = sum((-1)**k*.7**(2*k)/factorial(k)**2 for k in range(24))
    g = (1-ell)*(1-j0)/2
    endpoint = sqrt(1-1/modes)-sqrt(delta)
    a = sqrt(delta)*endpoint/(1-delta)
    assert abs((sqrt(1-1/modes)-(1-a)*sqrt(delta))**2-a*a-endpoint**2/(1-delta)) < 1e-14
    clean = ceil(sqrt(modes)*(1-1/sqrt(modes)-sqrt(delta))/(2*g))
    leakage = ceil(modes*ell*endpoint**2/(4*g*(g+ell)*(1-delta)))
    assert (clean, leakage) == (1852, 34571)
    print(f"M={modes}, g={g:.9f}, absorption={ell:.2%}, 95% success: {clean}, {leakage}")


if __name__ == "__main__":
    for g, ell in [(Fraction(1, 5), Fraction(1, 10)), (Fraction(1, 20), Fraction(4, 5))]:
        for lam in (Fraction(1, 100), Fraction(2, 3), Fraction(1)):
            check_interpolation(g, ell, lam)
    check_example()
    print("Verified filtered overlaps, tag dephasing, rational bound, optimized endpoint.")
