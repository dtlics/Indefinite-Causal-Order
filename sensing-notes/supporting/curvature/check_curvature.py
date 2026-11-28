"""Verify fixed-order readout for two SU(2) holonomy experiments."""
import numpy as np

I=np.eye(2)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1,-1])
BASIS=np.array([I,1j*X,1j*Y,1j*Z])
rng=np.random.default_rng(15943)


def rotate(t,h):
    return np.cos(t)*I + 1j*np.sin(t)*h


def control(a,b):
    z=np.zeros_like(a)
    return np.block([[a,z],[z,b]])


def gaussian(d):
    return rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))


def check_family(u,v,reflection):
    # u,v are the two physical arm operators. Both are special-unitary here.
    x=np.einsum('kij,ij->k',BASIS.conj(),u)/2
    assert max(abs(x.imag))<1e-13
    x=x.real
    np.testing.assert_allclose(reflection@x,
                               np.einsum('kij,ij->k',BASIS.conj(),v)/2,atol=1e-13)
    # Simulate an arbitrary initial order-target-memory state and a full POVM.
    test=gaussian(8)
    rho=test@test.conj().T
    rho/=rho.trace()
    effect_mats=[gaussian(8) for _ in range(5)]
    effects=[m.conj().T @ m for m in effect_mats]
    vals,vecs=np.linalg.eigh(sum(effects))
    norm=(vecs/np.sqrt(vals))@vecs.conj().T
    effects=[norm@m@norm for m in effects]
    joint=np.kron(control(u,v),I)
    vs=[np.kron(control(e,np.einsum('k,kab->ab',reflection[:,j],BASIS)),I)
        for j,e in enumerate(BASIS)]
    ordinary=[]
    err=0.
    for effect in effects:
        h=np.array([[np.trace(effect@vi@rho@vj.conj().T).real for vj in vs] for vi in vs])
        np.testing.assert_allclose(h,h.T,atol=1e-12)
        assert min(np.linalg.eigvalsh(h))>-1e-12
        ordinary.append(h)
        actual=np.trace(effect@joint@rho@joint.conj().T).real
        err=max(err,abs(actual-x@h@x))
    np.testing.assert_allclose(sum(ordinary),np.eye(4),atol=1e-12)
    return err


def main():
    errs=np.zeros(3)
    for _ in range(60):
        alpha,beta,pa,pb=rng.uniform(-np.pi,np.pi,4)
        n=np.cos(pa)*X+np.sin(pa)*Y
        m=np.cos(pb)*X+np.sin(pb)*Y
        a,b=rotate(alpha,n),rotate(beta,m)
        u,v=b@a,a@b
        # Same finite dark-port probability, with a single forward Bell pair.
        p=(1-(np.trace(v.conj().T@u)/2).real)/2
        q=abs(np.trace(Z@u)/2)**2
        errs[0]=max(errs[0],abs(p-q),abs(q-(np.sin(alpha)*np.sin(beta)*np.sin(pb-pa))**2))
        errs[1]=max(errs[1],check_family(u,v,np.diag([1,1,1,-1])))
        # Exact Jones arms in Yang et al.; multiply by i to express in SU(2).
        forward=Z@rotate(alpha,Y)@rotate(beta,Z)
        reverse=rotate(-beta,Z)@rotate(-alpha,Y)@Z
        np.testing.assert_allclose(reverse,forward.conj().T,atol=1e-13)
        errs[2]=max(errs[2],check_family(1j*forward,-1j*reverse,np.diag([1,-1,-1,-1])))
    assert max(errs)<1e-12
    for name,error in zip(["Wilson fringe","all planar outcomes","all Sagnac outcomes"],errs):
        print(f"{name}: max error {error:.2e}")


if __name__=="__main__":
    main()
