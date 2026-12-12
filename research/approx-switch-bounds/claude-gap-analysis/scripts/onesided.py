"""One-sided corner D x R(lam,lam) (compressed D^2 solver, upper bounds): A X-Schur at 7 disk points,
B Z-Schur at the 5 corner points. Question: is the error ~ lam/N^2 (Heisenberg in the corner size)
or ~ min(lam, 1/N^2) (SAR-like saturation)?  Usage: onesided.py SCHED lam1 lam2 ..."""
import numpy as np, cvxpy as cp, sys, json, time, os
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
from tilted_fast import constraint_rows
sched=sys.argv[1]; q=len(sched); n=2*2**q*4
R,rhs=constraint_rows(q)
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
Apts=[1.0,np.exp(1.0j),np.exp(-2.0j),0.5,-0.3,0.6*np.exp(0.8j),0.0]
for lam in map(float,sys.argv[2:]):
    t0=time.time()
    Bpts=[1,(1-lam),np.exp(1j*lam),np.exp(-1j*lam),(1-lam)*np.exp(1j*lam)]
    W=cp.Variable((n,n),hermitian=True); w=cp.vec(W,order='C'); cons=[W>>0,R@w==rhs]; t=cp.Variable()
    for cA in Apts:
        for cB in Bpts:
            S=np.ones((1,1))
            for s in sched: S=np.kron(S,jdiag(cA if s=='A' else cB).T)
            out=cp.reshape(link_op(S,q)@w,(8,8),order='C')
            Y=cp.Variable((8,8),hermitian=True); cons+=[Y>>0,Y>>(out-tgt(cA,cB))/2,cp.real(cp.trace(Y))<=t]
    cp.Problem(cp.Minimize(t),cons).solve(solver="SCS",eps=float(os.environ.get("SCS_EPS","1e-6")),max_iters=300000)
    print(json.dumps({"sched":sched,"lam":lam,"val":float(t.value),"val_lam":float(t.value)/lam,"secs":round(time.time()-t0)}),flush=True)
