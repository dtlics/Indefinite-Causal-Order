"""Independent finite checks of the hidden-bin transducer and adaptive overlap bound."""
import numpy as np
from itertools import product

def squeezeblock(t, size, r):
    # |t+l,l>, where t is the signal-idler number difference.
    l=np.arange(1,size)
    a=np.sqrt(l*(t+l))
    generator=np.diag(a,-1)-np.diag(a,1)
    w,U=np.linalg.eigh(1j*generator)
    return (U*np.exp(-1j*r*w))@U.conj().T

def check_transducer():
    r=np.arcsinh(1.); delta=np.pi/2
    size=58
    S=[squeezeblock(t,size,r) for t in (0,1)]
    l=np.arange(size)
    def output(t,x):
        T=S[t]@np.diag(np.exp(1j*x*delta*(l+t)))
        return T,T[:,0]
    T0,xstate=output(0,1)
    T1,ystate=output(0,-1)
    fringe=np.vdot(T1@xstate,T0@ystate)
    assert abs(fringe-1/3)<1e-12
    # Input qubit superposition, sign x=+1, Y readout, conditional idler outcomes.
    cond=[]
    for out in (1,0):
        amplitudes=np.array([output(t,1)[1][out] for t in (0,1)])/np.sqrt(2)
        p=np.vdot(amplitudes,amplitudes).real
        contrast=2*(amplitudes[0].conj()*amplitudes[1]).imag/p
        cond.append((p,contrast))
    (p1,g1),(p0,g0)=cond
    d=13
    F=p1*p0*(g0*g1)**2/d
    assert abs(F-1/(12*d))<1e-13
    print(f"Opposite-sign switch fringe {fringe.real:.12f}. For d={d}, ordinary FI {F:.12f} = 1/(12d).")
    print(f"First herald {p1:.8f}/d, first contrast {g1:.8f}; second herald {p0:.8f}, contrast {g0:.8f}.")

def check_adaptive():
    # Test two genie-assisted fresh specimens with coherent memory, conditional
    # arbitrary unitaries, inaccessible Kraus labels, and a vacuum+one-photon target.
    d=3;mem=2;D=(d+1)*mem;delta=.81
    th0,th1=-.35,.72
    rng=np.random.default_rng(37217)
    def randunit():
        z=rng.normal(size=(D,D))+1j*rng.normal(size=(D,D))
        return np.linalg.qr(z)[0]
    feedback={(j,y):randunit() for j in range(d) for y in (-1,1)}
    start=randunit()[:,0]
    number=np.repeat([0]+[1]*d,mem)
    R=number*np.sin(delta)**2/d
    def ops(th,j,y):
        active=np.repeat([int(m==j+1) for m in range(d+1)],mem)
        C=np.cos(delta*active);S=np.sin(delta*active)
        return [(C+1j*y*th*S)/np.sqrt(2*d),1j*np.sqrt(1-th*th)*S/np.sqrt(2*d)]
    pairs=[(start,start)]
    E=np.zeros(2)
    change=0j
    k=1-th0*th1-np.sqrt((1-th0**2)*(1-th1**2))
    for _ in range(2):
        old=sum(np.vdot(a,b) for a,b in pairs)
        q=sum(np.vdot(a,R*b) for a,b in pairs)
        change+=q
        E+=np.sum([[np.vdot(a,number*a).real,np.vdot(b,number*b).real] for a,b in pairs],axis=0)
        nxt=[]
        for a,b in pairs:
            for j,y in product(range(d),(-1,1)):
                U=feedback[j,y]
                for A,B in zip(ops(th0,j,y),ops(th1,j,y)):
                    nxt.append((U@(A*a),U@(B*b)))
        pairs=nxt
        overlap=sum(np.vdot(a,b) for a,b in pairs)
        assert abs(overlap-(old-k*q))<1e-12
    assert abs(1-overlap-k*change)<1e-12
    bound=1-k*np.sin(delta)**2*np.sqrt(E.prod())/d
    assert abs(overlap)>=bound-1e-12
    print(f"Adaptive two-exposure purification overlaps {abs(overlap):.8f}, lower bound {bound:.8f}.")

if __name__=='__main__':
    check_transducer()
    check_adaptive()
