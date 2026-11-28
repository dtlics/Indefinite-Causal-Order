"""Check the thermal two-contact sensing theorem. Requires Python and NumPy."""
from math import asin, ceil, exp, pi, sin, sqrt
import numpy as np

NODES, WEIGHTS = np.polynomial.hermite.hermgauss(100)
WEIGHTS /= np.sqrt(np.pi)


def simulator(u, up, v, vp, gamma, eta, sign):
    xi = np.sqrt(2*gamma)*NODES
    dephase = np.exp(-(gamma-eta**2/gamma)*(u-up)**2/2)
    instrument_ratio = np.exp((eta*sign*(u+up)*xi-eta**2*(u*u+up*up))/gamma)
    return dephase * (WEIGHTS @ (instrument_ratio*np.exp(1j*xi*(v-vp))))


def kernel(u, up, v, vp, gamma, eta, sign):
    return np.exp(-gamma*((u-up)**2+(v-vp)**2)/2+1j*eta*sign*(u+up)*(v-vp))


def weyl_overlap(z, zp, p, pp, gamma):
    """Complex Tr[W rho W'†] for Gaussian initial modes and W=e^ip D(z)."""
    return np.exp(1j*(p-pp+np.imag(np.vdot(zp,z)))-gamma*np.linalg.norm(z-zp)**2/2)


def arms(first, second, eta):
    # Rotate two identically thermal modes through a physical beam splitter.
    return np.array([eta*first+second,-np.sqrt(1-eta**2)*first]), np.imag(second*np.conj(eta*first))


def check_kernels(rng):
    errs = np.zeros(3)
    for gamma in (1, 2.3, 8):
        for eta in (0, .43, .97, 1):
            for sign in (-1, 1):
                for _ in range(12):
                    u,up,v,vp = rng.uniform(-.8,.8,4)
                    z,p = arms(u,1j*sign*v,eta)
                    zp,pp = arms(up,1j*sign*vp,eta)
                    actual = weyl_overlap(z,zp,p,pp,gamma)
                    expected = kernel(u,up,v,vp,gamma,eta,sign)
                    errs[0] = max(errs[0],abs(actual-expected))
                    errs[1] = max(errs[1],abs(simulator(u,up,v,vp,gamma,eta,sign)-actual))
                    zp,pp = arms(1j*sign*v,u,eta)
                    sw = np.exp(2j*eta*sign*u*v-gamma*(1-eta)*(u*u+v*v))
                    errs[2] = max(errs[2],abs(weyl_overlap(z,zp,p,pp,gamma)-sw))
    np.testing.assert_array_less(errs, 3e-14)
    print("Max errors: Gaussian kernel, simulator, lossy switch", errs)


def check_three_contact(rng):
    err = 0.
    for _ in range(100):
        a,b,t1,t2 = rng.uniform(size=4)
        c = rng.choice([-1,1])
        gamma = rng.uniform(1,10)
        def path(s):
            z,p = arms(s*a/2,1j*c*b,t1)
            final,p2 = arms(z[0],-s*a/2,t2)
            return np.array([*final,z[1]]),p+p2
        z,p = path(1)
        zp,pp = path(-1)
        expect = np.exp(2j*t2*c*a*b-gamma*(1-t1*t2)*a*a)
        err = max(err,abs(weyl_overlap(z,zp,p,pp,gamma)-expect))
    assert err < 2e-14
    print("Max three-contact echo error under arbitrary thermal-loss timing",err)


def check_rotatable_reference(rng):
    err=0.
    for _ in range(100):
        theta,eta,d,gamma = rng.uniform(-np.pi,np.pi),rng.uniform(),rng.uniform(),rng.uniform(1,10)
        for c in (-1,1):
            z,p=arms(d*np.exp(1j*theta),1j*c*d,eta)
            zp,pp=arms(-d*np.exp(1j*theta),-1j*c*d,eta)
            expected=exp(-4*gamma*d*d*(1+c*eta*sin(theta)))
            err=max(err,abs(weyl_overlap(z,zp,p,pp,gamma)-expected))
    assert err<2e-14
    print("Max rotatable-reference one-pass counterexperiment error",err)


def displacement(z, dimension):
    lowering = np.diag(np.sqrt(np.arange(1,dimension)),1)
    vals, vecs = np.linalg.eigh(-1j*(z*lowering.T-z.conjugate()*lowering))
    return (vecs*np.exp(1j*vals)) @ vecs.conj().T


def random_unitary(d,rng):
    q,r = np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))
    return q*(np.diag(r)/np.abs(np.diag(r)))


def check_fock(rng):
    """Evolve finite oscillator and a noncommuting controlled qutrit in both orders."""
    d, n, nbar = 3, 48, .65
    gamma = 1+2*nbar
    thermal = (nbar/(1+nbar))**np.arange(n)
    thermal /= thermal.sum()
    s,t = np.array([-.6,.16,.51]),np.array([-.39,.11,.47])
    sv,tv,middle = [random_unitary(d,rng) for _ in range(3)]
    projector = lambda col: np.outer(col,col.conj())
    rho = projector(random_unitary(d,rng)[:,0])
    err=0.
    for order in (0,1):
        u,first,v,second = (s,sv,t,tv) if order==0 else (t,tv,s,sv)
        for c in (-1,1):
            f,g = (1,1j*c) if order==0 else (1j*c,1)
            U = sum(np.kron(projector(k),displacement(f*x,n)) for x,k in zip(u,first.T))
            V = sum(np.kron(projector(k),displacement(g*y,n)) for y,k in zip(v,second.T))
            W = V @ np.kron(middle,np.eye(n)) @ U
            final = W @ np.kron(rho,np.diag(thermal)) @ W.conj().T
            actual = np.trace(final.reshape(d,n,d,n),axis1=1,axis2=3)
            terms = [projector(jj)@middle@projector(ii)
                     for ii in first.T for jj in second.T]
            coords = [(x,y) for x in u for y in v]
            expected = np.zeros_like(actual)
            for (x,y),branch in zip(coords,terms):
                for (xp,yp),other in zip(coords,terms):
                    expected += kernel(x,xp,y,yp,gamma,1,c*(-1)**order)*branch@rho@other.conj().T
            err = max(err,np.max(abs(actual-expected)))
    assert err < 2e-12
    print("Max finite-Fock qutrit error in both causal orders",err)


def check_tangent(rng):
    err=0.
    for gamma in (1,2.3,8):
        for _ in range(40):
            u,lam,eta = rng.uniform(-.8,.8),rng.uniform(-1,1),rng.uniform()
            xi = np.sqrt(2*gamma)*NODES
            ratio = np.exp((2*lam*eta*u*xi-2*(lam*eta*u)**2)/gamma)
            score = eta*u*(xi-2*lam*eta*u)/gamma
            err = max(err,abs(WEIGHTS@(ratio*score)),
                      abs(WEIGHTS@(ratio*score**2)-(eta*u)**2/gamma))
    assert err < 1e-14
    print("Max isometry derivative identity error",err)


def examples():
    a,b,gamma = .2,.2,201
    k = 2*sqrt(2)*b
    prior = gamma/2
    for noise in (0.,1.,2.):
        post = prior*noise**2/(prior+noise**2)
        anglesq = k*k*(prior-post)
        distance = exp(-k*k*post/2)*(2/pi-4/pi*sum(exp(-2*n*n*anglesq)/(4*n*n-1)
                                                    for n in range(1,101)))
        x = np.linspace(-10,10,160_001)
        integral = np.trapezoid(np.abs(np.sin(sqrt(anglesq)*x))*np.exp(-x**2/2),x)/sqrt(2*pi)
        assert abs(distance-exp(-k*k*post/2)*integral) < 5e-8
        print(f"Final position readout, imprecision SD={noise}, one-contact success={(1+distance)/2:.8f}")
    for ktau in (0.,.001,.01):
        eta=exp(-ktau/2)
        vis=exp(-gamma*(1-eta)*(a*a+b*b))
        nmin=ceil(gamma*asin(1/3)**2/(4*(eta*max(a,b))**2))
        for T in (5,20):
            sw=(1+vis**T*abs(sin(2*T*eta*a*b)))/2
            co=(1+sin(min(pi/2,2*eta*max(a,b)*sqrt(T/gamma))))/2
            print(f"kappa*tau={ktau:.3f}, T={T:2}, v={vis:.6f}, Psw={sw:.8f}, Pord<={co:.8f}, Tord(2/3)>={nmin}")
    for M in (4,16,64):
        m=M.bit_length()-1
        bits=lambda n: n.bit_count()%2
        bent=lambda x: sum(((x>>j)&3)==3 for j in range(0,m,2))%2
        r=int(sqrt(M))/2
        filterbank=np.array([[1-bent(x^t) for t in range(M)] for x in range(M)])
        W=np.array([[(-1)**bits(k&t) for t in range(M)] for k in range(M)])/sqrt(M)
        for label in range(M):
            amplitudes=np.exp(2j*pi*r/M*(filterbank@(sqrt(M)*W[label])))/sqrt(M)
            np.testing.assert_allclose(abs(W@amplitudes)**2,np.eye(M)[label],atol=1e-12)
    eta=exp(-.0002/2)
    M,gamma=16,401
    N=int(M*sqrt(M)/2)
    amp2=pi/(M*eta)
    vs=exp(-gamma*(1-eta)*2*amp2)
    print(f"Walsh M={M}, N={N}, gamma={gamma}, squared strength={amp2:.8f}, Psw={(1/M+(1-1/M)*vs**(N/2)):.8f}, Tord(2/3)>={ceil(gamma*asin(1/3)**2/(4*eta**2*amp2))}")


if __name__ == "__main__":
    rng = np.random.default_rng(20261128)
    check_kernels(rng)
    check_three_contact(rng)
    check_rotatable_reference(rng)
    check_fock(rng)
    check_tangent(rng)
    examples()
