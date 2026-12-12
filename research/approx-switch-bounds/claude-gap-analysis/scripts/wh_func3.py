import numpy as np, cvxpy as cp, sys
from wh_func import clifford, JT
from wh_func2 import haar
def q_call(d,q,samples):
    n=2*q+2; D=d**n; Om=np.zeros((D,D),complex); I2=np.eye(d*d)
    perm=[0]+list(range(2,2*q+2))+[1]
    for W in samples:
        jt=JT(W); jp=((I2+jt)/(d+1)).T
        M=jt
        for _ in range(q): M=np.kron(M,jp)
        M=M.reshape([d]*(2*n)).transpose(perm+[p+n for p in perm]).reshape(D,D)
        Om+=M
    Om/=len(samples)
    C=cp.Variable((D,D),hermitian=True); cons=[C>>0]; prev=C; dimprev=D
    for k in range(q,0,-1):
        Ck=cp.Variable((d**(2*k),d**(2*k)),hermitian=True)
        cons.append(cp.partial_trace(prev,[dimprev//d,d],1)==cp.kron(Ck,np.eye(d)))
        prev=Ck; dimprev=d**(2*k)
    cons.append(cp.partial_trace(prev,[d,d],1)==np.eye(d))
    p=cp.Problem(cp.Minimize(cp.real(cp.trace(C@Om))/d**2),cons); p.solve(solver='SCS',eps=1e-6,max_iters=300000)
    return p.value
d=int(sys.argv[1]); q=int(sys.argv[2]); ns=int(sys.argv[3])
rng=np.random.default_rng(2); G=clifford(d); S=[]
for _ in range(ns):
    U=haar(d,rng); S+=[g@U for g in G]
v=q_call(d,q,S); print(f"d={d} q={q} f_min={v:.6f} a_min={(1+d*v)/2:.4f}",flush=True)
