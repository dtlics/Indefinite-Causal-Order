"""Is there a short alternating comb exact whenever A or B is unitary (D^2, theta=0)?
Minimise the worst error over pairs (unit-circle c_A, any c_B) and (any c_A, unit-circle c_B)."""
import numpy as np, cvxpy as cp, sys, json, time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
from tilted_fast import constraint_rows
def solve(sched, pairs):
    q=len(sched); n=2*2**q*4
    W=cp.Variable((n,n),hermitian=True); w=cp.vec(W,order='C')
    R,rhs=constraint_rows(q); cons=[W>>0, R@w==rhs]; t=cp.Variable(); UB=basis_B(0.0)
    for cA,cB in pairs:
        S=np.ones((1,1))
        for s in sched: S=np.kron(S,jdiag(cA if s=='A' else cB).T)
        out=cp.reshape(link_op(S,q)@w,(8,8),order='C')
        tgt=C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,UB))
        Y=cp.Variable((8,8),hermitian=True); cons+=[Y>>0,Y>>(out-tgt)/2,cp.real(cp.trace(Y))<=t]
    cp.Problem(cp.Minimize(t),cons).solve(solver="SCS",eps=1e-8,max_iters=300000)
    return float(t.value)
if __name__=="__main__":
    sched=sys.argv[1]
    U=[np.exp(1j*a) for a in [0,np.pi/2,np.pi,3*np.pi/2,np.pi/4]]
    D=[0,0.5,-0.5,0.5j,-0.5j]
    pairs=[(u,d) for u in U for d in D]+[(d,u) for u in U for d in D]
    t0=time.time(); v=solve(sched,pairs)
    print(json.dumps({"sched":sched,"either_unitary":v,"secs":round(time.time()-t0)}),flush=True)
