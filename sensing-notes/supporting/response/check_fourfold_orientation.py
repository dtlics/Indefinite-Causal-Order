"""Fourfold order, joint charge storage and full pair moment equivalence."""

from math import degrees, log, pi, sqrt
import numpy as np


def outer(v):
    return np.outer(v,v.conj())


def rotation(phi,j=1):
    m=np.arange(j,-j-1,-1)
    # exp(-i pi S_x) sends |m> to (-1)^j|-m> for integer spin.
    return (-1.)**j*np.fliplr(np.eye(len(m)))@np.diag(np.exp(2j*m*phi))


def unitary(rng,d):
    return np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]


def check_receivers():
    for j in (1,2,3):
        d=2*j+1
        m=np.arange(j,-j-1,-1)
        plus,minus=np.eye(d)[[0,-1]]
        rel=(np.kron(plus,[1,0])+np.kron(minus,[0,1]))/sqrt(2)
        memory_charge=np.diag([0,2*j])
        total=np.kron(np.diag(m),np.eye(2))+np.kron(np.eye(d),memory_charge)
        np.testing.assert_allclose(total@rel,j*rel)
        for a,b in ((.12,.43),(1.11,.25),(.93,-.58)):
            first,second=rotation(a,j),rotation(b,j)
            w,rev=second@first,first@second
            measured=np.vdot(rev@plus,w@plus)
            assert np.isclose(measured,np.exp(4j*j*(a-b)))
            result=np.kron(w,np.eye(2))@rel
            assert np.isclose(2*result[0]*result[-1].conj(),measured)
            p=rotation(0,j)
            np.testing.assert_allclose(p.conj().T@w@p,rev,atol=1e-12)
            e=np.diag(np.exp(-.32j*m))
            np.testing.assert_allclose(e.conj().T@e.conj().T@p.conj().T@second@e@first@p,
                                       first@e@second,atol=1e-12)


def check_covariant_contact(rng):
    # An arbitrary spin+meter coupling whose orientation acts only on the spin.
    j,d,mem=1,3,3
    m=np.arange(j,-j-1,-1)
    phi=np.arange(44)*2*pi/44
    x=unitary(rng,d*mem)[:,0]
    rho=outer(x)
    groups=np.repeat(m,mem)
    rho*=groups[:,None]==groups[None,:]
    assert np.isclose(np.trace(rho),1)
    us=[unitary(rng,d*mem) for _ in range(3)]
    ideal=rho
    for step,u0 in enumerate(us):
        out=u0@ideal@u0.conj().T
        ideal=out*(groups[:,None]==groups[None,:])
        dens=(1+.8*np.cos(4*(phi-.37*step)))/len(phi)
        acc=np.zeros_like(rho)
        for angle,weight in zip(phi,dens):
            phase=np.exp(-1j*angle*groups)
            u=phase[:,None]*u0*phase.conj()[None,:]
            acc+=weight*(u@rho@u.conj().T)
        np.testing.assert_allclose(acc,ideal,atol=2e-12)
        rho=acc


def check_narrow_storage(rng):
    j,d=1,3
    charges=np.array([0,1])
    total=(np.arange(j,-j-1,-1)[:,None]+charges[None,:]).ravel()
    x=unitary(rng,2*d)[:,0]
    rho=outer(x)*(total[:,None]==total[None,:])
    # This joint input includes nearest-level coherences, but no outer coherence.
    assert abs(rho[0,3])>1e-6 and np.allclose(rho[:2,-2:],0)
    for offset in (.13,.61):
        uniform=np.zeros_like(rho)
        ordered=np.zeros_like(rho)
        for angle in np.arange(40)*2*pi/40:
            u=np.kron(rotation(angle),np.eye(2))
            out=u@rho@u.conj().T
            uniform+=out/40
            ordered+=out*(1+.93*np.cos(4*(angle-offset)))/40
        np.testing.assert_allclose(ordered,uniform,atol=2e-12)
        assert np.allclose(uniform[total[:,None]!=total[None,:]],0)


def pair_moment(j,angles,delta_weights):
    # These are all nonzero Choi amplitudes of R_phi plus a coherent bypass.
    m=np.arange(j,-j-1,-1)
    modes=np.append(2*m,0)
    coefficients=np.append(np.full(len(m),(-1.)**j),1)
    difference=np.repeat(modes,len(modes))
    total=difference+np.tile(modes,len(modes))
    coeff=np.kron(coefficients,coefficients)
    amplitudes=coeff[None,:]*np.exp(1j*np.outer(angles,difference))
    # The shared uniform azimuth kills unequal total frequencies.
    return ((amplitudes.T*delta_weights)@amplitudes.conj())*(total[:,None]==total[None,:])


def check_full_moments():
    for j in (1,2,3):
        k=4*j
        plus=np.arange(k)*2*pi/k
        minus=plus+pi/k
        plus_moment=pair_moment(j,plus,np.full(k,1/k))
        minus_moment=pair_moment(j,minus,np.full(k,1/k))
        grid=np.arange(8*k)*2*pi/(8*k)
        for rho in (-.25,-.08,0,.19,.25):
            weights=(1+2*rho*np.cos(k*grid))/len(grid)
            actual=pair_moment(j,grid,weights)
            proxy=(1+rho)*plus_moment/2+(1-rho)*minus_moment/2
            np.testing.assert_allclose(actual,proxy,atol=5e-12)
            assert np.isclose(weights@np.exp(1j*k*grid),rho)


def check_camera():
    h,eta,v=.25,.8,.9
    grid=np.arange(131072)*2*pi/131072
    for sigma in (0,.1,.3):
        a=np.exp(-16*sigma**2)
        # Verify camera likelihood and FI by numerical quadrature.
        direct_tv=np.mean(abs(2*h*a*np.cos(4*grid)))
        assert np.isclose(direct_tv,4*h*a/pi,atol=3e-9)
        assert np.isclose(np.mean((2*a*np.cos(4*grid))**2),2*a*a)
    critical=degrees(sqrt(-log(pi*eta*v/4))/4)
    print(f"Camera cutoff {critical:.5f} degrees, switch {(1+eta*v*h)/2:.5f}, "
          f"ideal camera {(1+4*h/pi)/2:.5f}.")
    assert round(critical,1)==10.8


if __name__=="__main__":
    rng=np.random.default_rng(794)
    check_receivers()
    check_covariant_contact(rng)
    check_narrow_storage(rng)
    check_full_moments()
    check_camera()
    print("Verified harmonic readout, charge threshold, controlled inverse and joint process moments.")
