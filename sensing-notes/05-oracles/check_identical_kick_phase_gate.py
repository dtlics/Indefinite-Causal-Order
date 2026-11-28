"""Check number-resolved gate instruments for two identical random kicks."""

from itertools import product
from math import ceil, exp, log, sqrt

import numpy as np


def permutation_gate(truth):
    return np.array([(-1)**(b*h) for h in truth for b in range(2)])


def amplitudes(h, early, late, eta):
    # Circular direction e_x - i epsilon*early*late e_y, known scalar phase i*late.
    handedness = (-1)**h
    return eta*np.array([1j*late,handedness*early])


def physical_modes():
    eta = .5
    for h,s,t,N in product((0,1),(-1,1),(-1,1),range(8)):
        # Full dwell before each kick. At the revival harmonic rotation is -i,
        # spatial rotation is ±pi/2, and the initial vacuum has zero amplitude.
        rot = np.array([[0,-(-1)**h],[(-1)**h,0]])
        first = -1j*(rot @ np.zeros(2)) + np.array([1j*eta*s,0])
        second = -1j*(rot @ first) + np.array([1j*eta*t,0])
        a,b = amplitudes(h,s,t,eta),amplitudes(h,t,s,eta)
        np.testing.assert_allclose(second,a,atol=1e-14)
        e = int(s != t)
        circle = np.array([1,-1j*(-1)**(h^e)])/sqrt(2)
        other = circle.conj()
        np.testing.assert_allclose(np.vdot(circle,a),1j*sqrt(2)*eta*t)
        np.testing.assert_allclose(np.vdot(other,a),0)
        assert np.isclose(np.vdot(a,a),2*eta**2)
        np.testing.assert_allclose(b,(-1)**e*a)
        assert np.isclose(np.vdot(circle,b)**N,(-1)**(e*N)*np.vdot(circle,a)**N)
        # In the single-contact early/late clock, the circular amplitudes agree
        # up to known signs whose ratio flips on odd total count across hypotheses.
        plus = np.array([1,-1j])/sqrt(2)
        minus = plus.conj()
        direct = eta*np.array([1j*s,0])
        delayed = eta*np.array([0,(-1)**h*s])
        for n_plus in range(N+1):
            n_minus = N-n_plus
            ratios = [np.vdot(v,delayed)/np.vdot(v,direct) for v in (plus,minus)]
            np.testing.assert_allclose(ratios[0]**n_plus*ratios[1]**n_minus,
                                       (-1)**(h*N+n_minus))
    # Moving half of a dwell to the OUTPUT creates a distinguishable orientation.
    tilted = [np.array([1,sign])/sqrt(2) for sign in (-1,1)]
    assert abs(np.vdot(*tilted)) < 1e-14


def scalar_and_array():
    rng = np.random.default_rng(502)
    for truth in product(range(2),repeat=3):
        target = permutation_gate(truth)
        z_table = np.repeat((-1.)**np.array(truth),2)
        for e,N,outcome in product(range(2),range(1,5),range(2)):
            # The measured sector (N>0) is Fourier analyzed to avoid leaking h.
            diagonal = []
            for h,b in product(truth,range(2)):
                r = h^e
                raw = (-1)**(b*e*N)
                correction = (-1)**(b*r*(N%2))
                erasure = (-1)**(r*outcome)
                diagonal.append(raw*correction*erasure)
            expected = target**(N%2)*z_table**outcome
            np.testing.assert_equal(diagonal,expected*((-1)**(e*outcome)))
        # Corrected chronological unary oracle after calibration of one address.
        for ref,s,N in product(range(3),(-1,1),range(4)):
            factors = []
            for h,b in product(truth,range(2)):
                selected = h if b else truth[ref]
                factors.append((s*(-1)**selected)**N * (-1)**(truth[ref]*b*N))
            np.testing.assert_equal(factors,target**N*(s*(-1)**truth[ref])**N)
        # The ordinary retained target cannot tell a complement even on superposed x.
        # Mode q is a global cutoff only for this independent numerical equality check.
        psi = rng.normal(size=len(truth))+1j*rng.normal(size=len(truth))
        psi /= np.linalg.norm(psi)
        def ensemble(values):
            density = None
            for s,t in product((-1,1),repeat=2):
                branches = []
                for h,amp in zip(values,psi):
                    x,y = amplitudes(h,s,t,.5)
                    branches.extend(amp*np.array([1,x,y,x*y,x*x/sqrt(2),y*y/sqrt(2)]))
                z = np.array(branches)
                sample = np.outer(z,z.conj())/4
                density = sample if density is None else density+sample
            return density
        np.testing.assert_allclose(ensemble(truth),ensemble([1-h for h in truth]),atol=1e-14)


def budgets(q=.5):
    p_odd = (1-exp(-2*q))/2
    p_unary = (1-exp(-q))/2
    for delta in (.05,.01):
        n = ceil(log(2*delta)/log(1-p_odd))
        assert .5*(1-p_odd)**n <= delta < .5*(1-p_odd)**(n-1)
        print(f"q={q}, target error={delta}, scalar packets={n}, fallback error={.5*(1-p_odd)**n:.8f}")
    scalar,unary = 1/p_odd,1/p_unary
    print(f"scalar acceptance={p_odd:.9f}, expected {scalar:.6f}; unary expected {unary:.6f}")
    print(f"expected complete addressed gate, online {scalar+unary/2:.6f}; "
          f"one-time scalar calibration {scalar:.6f} then {unary:.6f} per gate")


if __name__ == "__main__":
    physical_modes()
    scalar_and_array()
    budgets()
