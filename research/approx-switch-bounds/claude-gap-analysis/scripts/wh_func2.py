import numpy as np, cvxpy as cp, sys
from wh_func import clifford, JT
def haar(d,rng):
    Z=(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))/np.sqrt(2)
    Q,R=np.linalg.qr(Z); return Q*(np.diag(R)/abs(np.diag(R)))
def two_call(d, samples):
    # order P, A1i, A1o, A2i, A2o, F
    D=d**6; Om=np.zeros((D,D),complex); I2=np.eye(d*d)
    for W in samples:
        jt=JT(W); jp=((I2+jt)/(d+1)).T
        M=np.kron(np.kron(jt,jp),jp).reshape([d]*12)   # P,F,A1i,A1o,A2i,A2o
        M=M.transpose(0,2,3,4,5,1, 6,8,9,10,11,7).reshape(D,D)
        Om+=M
    Om/=len(samples)
    C=cp.Variable((D,D),hermitian=True); cons=[C>>0]
    C2=cp.Variable((d**4,d**4),hermitian=True)  # P,A1i,A1o,A2i
    C1=cp.Variable((d**2,d**2),hermitian=True)  # P,A1i
    cons+=[cp.partial_trace(C,[d**5,d],1)==cp.kron(C2,np.eye(d)),
           cp.partial_trace(C2,[d**3,d],1)==cp.kron(C1,np.eye(d)),
           cp.partial_trace(C1,[d,d],1)==np.eye(d)]
    obj=cp.real(cp.trace(C@Om))/d**2
    p=cp.Problem(cp.Minimize(obj),cons); p.solve(solver='SCS',eps=1e-7,max_iters=300000)
    return p.value
if __name__=="__main__":
    d=int(sys.argv[1])
    if d==2: S=clifford(2)
    else:
        rng=np.random.default_rng(1); G=clifford(d); S=[]
        for _ in range(int(sys.argv[2])):
            U=haar(d,rng); S+=[g@U for g in G]
    v=two_call(d,S); print(f"d={d} two-call f_min={v:.6f} d*f={d*v:.4f} (one-call min {1/(d*(d+1)):.6f}, target {-1/d:.4f})",flush=True)
