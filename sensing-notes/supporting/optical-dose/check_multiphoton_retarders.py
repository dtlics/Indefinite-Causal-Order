"""Compare switched and ordinary collective polarization readouts on an n-photon pulse."""

from math import acos, pi, sqrt

import numpy as np


def axial_tensors(n):
    """Diagonal entries of the normalized rank-l, m=0 spin tensors."""
    m = np.arange(n+1, dtype=float)-n/2
    basis = [np.ones(n+1)/sqrt(n+1)]
    for _ in range(n):
        candidate = m*basis[-1]
        for preceding in basis:
            candidate -= (preceding@candidate)*preceding
        basis.append(candidate/np.linalg.norm(candidate))
    return m, np.array(basis)


def legendre_with_derivative(n, c):
    values, derivatives = [1.0], [0.0]
    if n:
        values.append(c)
        derivatives.append(1.0)
    for l in range(1,n):
        values.append(((2*l+1)*c*values[l]-l*values[l-1])/(l+1))
        derivatives.append(((2*l+1)*(values[l]+c*derivatives[l])-l*derivatives[l-1])/(l+1))
    return np.array(values), np.array(derivatives)


def rank_amplitudes(n,x):
    m, tensors = axial_tensors(n)
    phi = acos((1-x)/2)
    field = np.exp(-2j*m*phi)/sqrt(n+1)
    amplitudes = tensors@field
    slope = tensors@(-1j*m*field/np.sin(phi))
    return amplitudes,slope


def probabilities(n,x):
    amplitudes,slope = rank_amplitudes(n,x)
    ranks = np.abs(amplitudes)**2
    ranks_dot = 2*(amplitudes.conj()*slope).real
    c = (1+x)/(3-x)
    correlation, derivative = legendre_with_derivative(n,c)
    derivative *= 4/(3-x)**2
    signs = np.array([1.0,-1.0])
    conditional = (1+correlation[:,None]*signs)/2
    joint = ranks[:,None]*conditional
    joint_dot = ranks_dot[:,None]*conditional+ranks[:,None]*derivative[:,None]*signs/2
    return joint, joint_dot


def fisher(prob, slope):
    nonzero = prob > 1e-18
    assert np.max(np.abs(slope[~nonzero]),initial=0) < 1e-8
    return np.sum(slope[nonzero]**2/prob[nonzero])


def spin_operators(n):
    m = np.arange(n+1)-n/2
    raising = np.diag(np.sqrt((n/2-m[:-1])*(n/2+m[:-1]+1)),k=-1)
    return (raising+raising.T)/2,(raising-raising.T)/(2j),np.diag(m)


def turn(axis):
    values, vectors = np.linalg.eigh(axis)
    return (vectors*np.exp(-.5j*pi*values))@vectors.conj().T


def test_direct_projection(n,x):
    """Construct actual rotated pulses and project the two order outputs onto spin ranks."""
    jx,jy,jz = spin_operators(n)
    dim = n+1
    generators = [np.kron(j,np.eye(dim))-np.kron(np.eye(dim),j.T) for j in (jx,jy,jz)]
    eigenvalues, basis = np.linalg.eigh(sum(g@g for g in generators))
    a,b = turn(jz),turn(x*jz+sqrt(1-x*x)*jx)
    packets = np.array([((b@a+sign*a@b)/(2*sqrt(dim))).flatten() for sign in (1,-1)])
    outputs = abs(basis.conj().T@packets.T)**2
    direct = np.array([outputs[np.isclose(eigenvalues,l*(l+1))].sum(axis=0)
                       for l in range(n+1)])
    np.testing.assert_allclose(direct,probabilities(n,x)[0],atol=2e-12,rtol=1e-10)


def finite_decision(n,h):
    positive,negative = (probabilities(n,x)[0] for x in (h,-h))
    return [fisher((a+b)/2,(a-b)/(2*h)) for a,b in
            ((positive.sum(axis=1),negative.sum(axis=1)),(positive,negative))]


def mixed_ranks(n, gap, x, tau):
    # With gap=2 the last two photons form a co-propagating singlet in
    # the lower-spin branch. With gap=1 a single protected photon bypasses.
    lower = n-gap
    amp,der = rank_amplitudes(n,x)
    amp_low,der_low = rank_amplitudes(lower,x)
    low_active = n if gap==2 else lower
    phase = (1j)**np.arange(n+1)
    v = np.column_stack((tau**n*amp,tau**low_active*np.pad(amp_low,(0,gap))))/sqrt(2)
    vd = np.column_stack((tau**n*der,tau**low_active*np.pad(der_low,(0,gap))))/sqrt(2)
    v,vd = phase[:,None]*v,phase[:,None]*vd
    assert max(abs(v.imag).max(),abs(vd.imag).max()) < 1e-12
    assert np.min(np.sum(v.real**2,axis=1)) > 1e-24
    angle = .53891
    rot = np.array([[np.cos(angle),np.sin(angle)],[-np.sin(angle),np.cos(angle)]])
    fields,slopes = v.real@rot,vd.real@rot
    score = fisher(fields**2,2*fields*slopes)
    phi = acos((1-x)/2)
    formula = (tau**(2*n)*n*(n+2)+tau**(2*low_active)*lower*(lower+2))/(6*np.sin(phi)**2)
    assert np.isclose(score,formula)
    return score/((n+low_active)*(1-tau*tau)/2)


def main():
    tau = .95
    for n in range(1,7):
        for x in (-.47,0,.33):
            test_direct_projection(n,x)
            distribution, slope = probabilities(n,x)
            numerator = probabilities(n,x+1e-6)[0]-probabilities(n,x-1e-6)[0]
            np.testing.assert_allclose(slope,numerator/(2e-6),atol=1e-8)
            assert abs(distribution.sum()-1)<1e-12
    print("tau=.95. n | ordinary, switched local FI/dose | ordinary, switched two-angle I/dose")
    for n in range(1,13):
        joint,slope = probabilities(n,0)
        fo = fisher(joint.sum(axis=1),slope.sum(axis=1))
        fs = fisher(joint,slope)
        rate = tau**(2*n)/(n*(1-tau*tau))
        bo,bs = finite_decision(n,.1)
        print(f"{n:2d}  {fo*rate:11.6f} {fs*rate:11.6f}    {bo*rate:11.6f} {bs*rate:11.6f}")
        if n in (1,3,4,7):
            assert np.isclose(fo,4*n*(n+2)/9)
        assert fs >= fo-1e-10 and bs >= bo-1e-10
        reg,reg_dot = probabilities(n,.037)
        phi = acos((1-.037)/2)
        assert np.isclose(fisher(reg.sum(axis=1),reg_dot.sum(axis=1)),
                          n*(n+2)/(3*np.sin(phi)**2))
    first,slope = probabilities(1,0)
    assert np.isclose(fisher(first,slope),1.5)
    for n in range(1,9):
        io,isw = finite_decision(n,.1)
        assert 0 <= io <= isw+1e-10 <= 100+1e-10
    for n in range(2,12):
        for x in (-.4,0,.25,.6):
            for gap in (1,2):
                mixed_ranks(n,gap,x,tau)
    print("Ten photons, fixed energy with a protected spin singlet, FI/dose:",
          f"{mixed_ranks(10,2,0,tau):.8f}")
    print("Independently verified direct Casimir projections, derivatives and finite decisions.")


if __name__ == "__main__":
    main()
