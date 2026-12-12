"""Corner SDP restricted to pure dephasing pairs: c_A, c_B in {1, 1-lam/2, 1-lam} (phi=0).
Tests whether the double-kick suppression exists without any rotation."""
import numpy as np, cvxpy as cp, sys, json, time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
from tilted_fast import constraint_rows
sched=sys.argv[1]; lam=float(sys.argv[2]); q=len(sched); n=2*2**q*4
pts=[1,1-lam/2,1-lam]
t0=time.time()
W=cp.Variable((n,n),hermitian=True); w=cp.vec(W,order='C')
R,rhs=constraint_rows(q); cons=[W>>0,R@w==rhs]; t=cp.Variable()
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
for cA in pts:
    for cB in pts:
        S=np.ones((1,1))
        for s in sched: S=np.kron(S,jdiag(cA if s=='A' else cB).T)
        out=cp.reshape(link_op(S,q)@w,(8,8),order='C')
        Y=cp.Variable((8,8),hermitian=True); cons+=[Y>>0,Y>>(out-tgt(cA,cB))/2,cp.real(cp.trace(Y))<=t]
cp.Problem(cp.Minimize(t),cons).solve(solver="SCS",eps=1e-8,max_iters=300000)
print(json.dumps({"sched":sched,"lam":lam,"val":float(t.value),"val_over_lam2":float(t.value)/lam**2,"secs":round(time.time()-t0)}),flush=True)
np.save(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..","data")+f"/Wdeph_{sched}_{lam}.npy",np.asarray(W.value))
