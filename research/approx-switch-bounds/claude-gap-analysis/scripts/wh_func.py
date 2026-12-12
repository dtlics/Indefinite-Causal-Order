# Min over 1-call (and 2-call, d=2) combs of the transpose-component functional
# f(Lam) = E_W <J_{T_W}, J_{Lam_W}>/d^2, calls = Psi_{W,+}(rho)=(Tr rho I + W rho^T W^dag)/(d+1).
# f(Psi_+)=1/d, f(Psi_-)=-1/d.  Averages over W exact via Clifford 2-designs (d prime), qubit Clifford 3-design.
import numpy as np, cvxpy as cp, itertools, sys
def clifford(d):
    w=np.exp(2j*np.pi/d)
    X=np.roll(np.eye(d),1,axis=0); Z=np.diag([w**k for k in range(d)])
    H=np.array([[w**(j*k) for k in range(d)] for j in range(d)])/np.sqrt(d)
    if d==2: S=np.diag([1,1j])
    else: S=np.diag([w**(k*(k-1)//2 *1) if False else np.exp(2j*np.pi*(k*k*(d+1)//2 % d)/d) for k in range(d)])
    gens=[X,Z,H,S]
    def key(U):
        idx=np.argmax(np.abs(U.flatten())>1e-9); ph=U.flatten()[idx]; V=U/ph*abs(ph)
        return tuple(np.round(V.flatten(),6))
    seen={key(np.eye(d)):np.eye(d)}; frontier=[np.eye(d)]
    while frontier:
        nf=[]
        for U in frontier:
            for g in gens:
                V=g@U; k=key(V)
                if k not in seen: seen[k]=V; nf.append(V)
        frontier=nf
    return list(seen.values())
def JT(W):
    d=W.shape[0]; F=np.zeros((d*d,d*d))
    for i in range(d):
        for j in range(d): F[i*d+j,j*d+i]=1
    K=np.kron(np.eye(d),W); return K@F@K.conj().T
def ptrace(M,dims,keep):
    n=len(dims); M=M.reshape(dims+dims)
    tr=[i for i in range(n) if i not in keep]
    for k,i in enumerate(sorted(tr,reverse=True)):
        M=np.trace(M,axis1=i,axis2=i+M.ndim//2)
    dk=int(np.prod([dims[i] for i in keep])); return M.reshape(dk,dk)
def cvx_ptrace(X,dims,axis):
    return cp.partial_trace(X,dims,axis=axis)
def one_call(d, group):
    # systems order: P, Ai, Ao, F
    D=d**4; Om=np.zeros((D,D),complex)
    I2=np.eye(d*d)
    for W in group:
        jt=JT(W); jpsi=(I2+jt)/(d+1)
        # J_TW on (P,F), J_psi^T on (Ai,Ao); build in order P,F,Ai,Ao then permute to P,Ai,Ao,F
        M=np.kron(jt, jpsi.T).reshape([d]*8)
        M=M.transpose(0,2,3,1,4,6,7,5).reshape(D,D)
        Om+=M
    Om/=len(group)
    C=cp.Variable((D,D),hermitian=True)
    cons=[C>>0]
    TF=cvx_ptrace(C,[d**3,d],1)            # on P,Ai,Ao
    C1=cp.Variable((d*d,d*d),hermitian=True) # on P,Ai
    cons+=[TF==cp.kron(C1,np.eye(d)), cvx_ptrace(C1,[d,d],1)==np.eye(d)]
    obj=cp.real(cp.trace(C@Om))/d**2
    pmin=cp.Problem(cp.Minimize(obj),cons); pmin.solve(solver='SCS',eps=1e-8,max_iters=200000)
    vmin=pmin.value
    pmax=cp.Problem(cp.Maximize(obj),cons); pmax.solve(solver='SCS',eps=1e-8,max_iters=200000)
    return vmin,pmax.value
if __name__=="__main__":
    for d in [int(x) for x in sys.argv[1:]]:
        g=clifford(d)
        vmin,vmax=one_call(d,g)
        print(f"d={d} |G|={len(g)} f_min={vmin:.6f} (d*fmin={d*vmin:.4f}, target -1) f_max={vmax:.6f} (d*fmax={d*vmax:.4f}) 1/(d(d+1))={1/(d*(d+1)):.6f}",flush=True)
