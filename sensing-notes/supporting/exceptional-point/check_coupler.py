"""Unconditional exceptional-point counts and fixed-order equivalence; only NumPy."""
from math import exp
import numpy as np

I=np.eye(2)
X=np.array([[0,1],[1,0]],complex)
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1,-1])
rng=np.random.default_rng(55017)


def exponential(matrix):
    term=np.eye(len(matrix),dtype=complex)
    out=term.copy()
    for j in range(1,150):
        term=term@matrix/j
        out+=term
        if np.linalg.norm(term)<1e-17:
            break
    return out


def coeffs(q,x):
    s=np.sqrt(1-q*q+0j)
    return np.cosh(x*s), (x if abs(s)<1e-12 else np.sinh(x*s)/s)


def probs(q,x):
    a,f=coeffs(q,x)
    bright=abs(exp(-2*x)*((a+f)**2+q*q*f*f))**2
    dark=abs(2*q*f*f*exp(-2*x))**2
    return np.array([bright,dark,1-bright-dark])


def control(a,b):
    zeros=np.zeros_like(a)
    return np.block([[a,zeros],[zeros,b]])


def attenuator(rho,w):
    """Joint outgoing optical state for one input particle entangled with a qubit."""
    d=len(w)
    op=np.kron(w,I)
    signal=op@rho@op.conj().T
    joint_loss=np.kron(np.eye(d)-w.conj().T@w,I)@rho
    lost=np.trace(joint_loss.reshape(d,2,d,2),axis1=0,axis2=2)
    return signal,lost


def main():
    err=0.
    for q in (*rng.uniform(.1,2.5,100),.999999999,1.,1.000000001):
        x=rng.uniform(.05,1.8)
        a,f=coeffs(q,x)
        analytic=exp(-x)*(a*I+f*(Z-1j*q*X))
        k=exponential(x*(-I+Z-1j*q*X))
        b=Z@k@Z
        w=control(b@k,k@b)
        v=control(I,Z)@control(b@k,b@k)@control(I,Z)
        var=rng.normal(size=(8,8))+1j*rng.normal(size=(8,8))
        rho=var@var.conj().T
        rho/=rho.trace()
        ideal,loss=attenuator(rho,w)
        standard,ordinary_loss=attenuator(rho,v)
        counts=abs((b@k)[:,0])**2
        err=max(err,np.max(abs(ideal-standard)),np.max(abs(loss-ordinary_loss)),
                np.max(abs(k-analytic)),np.max(abs(counts-probs(q,x)[:2])),
                abs(ideal.trace()+loss.trace()-1))
    assert err<2e-12
    print(f"Matrix propagation, fixed-order arm, loss, and count checks: {err:.2e}")
    # Replace the twin cells by two independent symmetric contractions.
    perr=0.
    for d in (2,3,6):
        for _ in range(30):
            a,b=[rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)) for j in range(2)]
            a,b=a+a.T,b+b.T
            a/=np.linalg.norm(a,2)
            b/=np.linalg.norm(b,2)
            u=b@a
            ch=u.reshape(-1)/np.sqrt(d)
            flip=ch.reshape(d,d).T.flatten()
            switch=(np.linalg.norm(u-a@b,'fro')**2)/(4*d)
            ordinary=np.linalg.norm((ch-flip)/2)**2
            perr=max(perr,abs(switch-ordinary))
    assert perr<1e-13
    print(f"Independent reciprocal couplers, antisymmetric Bell outcome: {perr:.2e}")
    for x in (.546,1):
        for q in (.9,1,1.1):
            step=1e-5
            p=probs(q,x)
            dp=(probs(q+step,x)-probs(q-step,x))/(2*step)
            fi=np.sum(dp**2/p)
            print(f"x={x:.3f} q={q:.2f} bright={p[0]:.8f} dark={p[1]:.8f} loss={p[2]:.8f} FI={fi:.8f}")
            if x==q==1:
                exact=exp(-4)*np.array([-40,8/3,112/3])
                np.testing.assert_allclose(dp,exact,atol=3e-10)
                np.testing.assert_allclose(p[:2],exp(-4)*np.array([25,4]),atol=1e-14)


if __name__=="__main__":
    main()
