"""Colored Pauli bath with finite rectangular contacts. Python and NumPy only."""
from itertools import product
import numpy as np

states=np.array([(1,1),(-1,1),(-1,-1),(1,-1)])
sx,sz=states.T
one=np.ones(4)
X=np.array([[0,1],[1,0]])
Z=np.diag([1,-1])


def expm(m):
    out=np.eye(len(m),dtype=complex)
    term=out.copy()
    for j in range(1,200):
        term=term@m/j
        out+=term
        if np.max(abs(term))<1e-17:
            break
    return out


def generator(kx,ky,kz):
    G=np.zeros((4,4))
    for i,t in enumerate(states):
        for j,s in enumerate(states):
            if i!=j:
                flip=tuple(t!=s)
                G[i,j]={(True,False):kz,(False,True):kx,(True,True):ky}[flip]
        G[i,i]=-sum(G[i])
    return G


def probabilities(kx,ky,kz,g,h,tau,w):
    G=generator(kx,ky,kz)
    gap=expm((tau-w)*G)
    F={(i,j):expm(w*G+1j*np.diag(i*g*sx+j*h*sz)) for i,j in product((-1,1),repeat=2)}
    # Direct summation of the spin projectors in the four ordered factors.
    def characteristic(a,b,ap,bp):
        return one@F[a,b]@gap@F[ap,bp]@one/4
    px={a:(np.eye(2)+a*X)/2 for a in (-1,1)}
    pz={b:(np.eye(2)+b*Z)/2 for b in (-1,1)}
    Lq=sum(np.trace(pz[b]@px[ap]@pz[bp]@px[a])*characteristic(-a,b,ap,-bp)/2
           for a,b,ap,bp in product((-1,1),repeat=4))
    Lc=sum(characteristic(a,b,-a,-b) for a,b in product((-1,1),repeat=2))/4
    # Independent expression using the single Markov-chain parity eigenvector.
    transfer=(F[1,-1]-F[1,1]).real/2
    m=(transfer@one)[0]
    np.testing.assert_allclose(transfer@one,m*sx*sz,atol=1e-13)
    delta=m*m*np.exp(-2*(kx+kz)*(tau-w))
    np.testing.assert_allclose(delta,(Lc-Lq).real/2,atol=2e-13)
    if ky==0:
        def MI(k,angle):
            z=np.sqrt((k*w)**2-angle**2+0j)
            f=np.sinh(z)/z if abs(z)>1e-14 else 1
            M=np.exp(-2*k*tau)*(angle*f)**2
            C=(np.exp(-k*w)*(np.cosh(z)+k*w*f))**2
            return M,C
        ma,ca=MI(kz,g)
        mb,cb=MI(kx,h)
        np.testing.assert_allclose([delta,Lc],[ma*mb,(ca+ma)*(cb+mb)],atol=2e-13)
    return (1-Lc.real)/2,(1-Lq.real)/2,delta


def check_detuning():
    lam=1.
    for omega in (-.4,-.08,0,.23,.5):
        G=generator(lam/4,lam/4,lam/4)
        for i in range(4):
            G[i,(i+1)%4]+=omega/2
            G[i,(i-1)%4]-=omega/2
        for t in (.17,.4,.96):
            # E[s_j(t) s_k(0)], columns labeling the earlier spin component.
            cov=states.T@expm(G*t).T@states/4
            c,s=np.cos(omega*t),np.sin(omega*t)
            np.testing.assert_allclose(cov,np.exp(-lam*t)*np.array([[c,-s],[s,c]]),atol=1e-13)


def detuned_rectangle(lam,omega,tau,w,g):
    Y=np.array([[0,-1j],[1j,0]])
    ident=np.eye(2)
    start=ident.reshape(-1)/2
    # Column j is the full Lindblad derivative of matrix unit j.
    def prop(dt,left,right):
        columns=[]
        for e in np.eye(4):
            m=e.reshape(2,2)
            unitary=(-1j*(left@m-m@right)+1j*omega*dt*(Y@m-m@Y)/2)
            columns.append((unitary+lam*dt*(ident*np.trace(m)/2-m)).reshape(-1))
        return expm(np.column_stack(columns))
    empty=np.zeros((2,2))
    k=prop(w,g*Z,g*X)@prop(tau-w,empty,empty)@prop(w,g*X,g*Z)@start
    pq=(1-np.trace(k.reshape(2,2)).real)/2
    G=generator(lam/4,lam/4,lam/4)
    for i in range(4):
        G[i,(i+1)%4]+=omega/2
        G[i,(i-1)%4]-=omega/2
    d=g*np.diag(sx-sz)
    lc=one@expm(w*G+1j*d)@expm((tau-w)*G)@expm(w*G-1j*d)@one/4
    pc=(1-lc.real)/2
    z=(lam-1j*omega)*w
    r0=2*((z+np.expm1(-z))/z**2).real
    r1=(np.exp(-(lam-1j*omega)*(tau-w))*(np.expm1(-z)/z)**2).real
    ceiling=np.sin(min(np.pi,np.sqrt(4*g*g*(r0-r1)))/2)**2
    return pc,pq,ceiling


def main():
    rng=np.random.default_rng(170)
    for _ in range(40):
        kx,ky,kz=rng.uniform(0,.4,3)
        g,h=rng.uniform(.02,np.pi,2)
        tau=rng.uniform(.1,1.5)
        w=rng.uniform(0,tau)
        for k in (0,ky):
            probabilities(kx,k,kz,g,h,tau,w)
    check_detuning()
    for rates in ((.25,.25,.25),(.5,0,.5)):
        for w in (0,.025,.1):
            pc,pq,delta=probabilities(*rates,np.pi/2,np.pi/2,.1,w)
            print(f"rates={rates}, w={w:.3f}: pC={pc:.8f}, pQ={pq:.8f}, P={(1+delta)/2:.8f}")
    eps=.01+1-np.exp(-.01)
    delta=probabilities(.25,.25,.25,np.pi/2,np.pi/2,.1,.1)[2]
    print(f"Detuning |omega|=.1 lambda: eps={eps:.8f}, Pord <= {(1+eps)/2:.8f}, Psw >= {(1+delta-eps)/2:.8f}")
    pc,pq,ceiling=detuned_rectangle(1,.1,.1,.1,np.pi/2)
    print(f"Direct detuning: pC={pc:.8f}, pQ={pq:.8f}, P={(1+pq-pc)/2:.8f}, arbitrary classical pC <= {ceiling:.8f}, minimax P >= {(1+pq-ceiling)/2:.8f}")
    np.testing.assert_allclose(detuned_rectangle(1,0,.1,.1,np.pi/2)[:2],probabilities(.25,.25,.25,np.pi/2,np.pi/2,.1,.1)[:2],atol=1e-13)


if __name__=="__main__":
    main()
