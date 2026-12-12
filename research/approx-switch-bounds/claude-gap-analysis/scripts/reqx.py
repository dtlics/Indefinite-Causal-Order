"""Exactness test (compressed D^2 solver): is there a comb exact on
   {A Pauli-X (real c_A)} x {all B}  and  {all A} x {B Pauli-Z (real c_B)} ?
If yes, a sign-symmetrised phase estimate gives error O(e_A e_B) on D^2.
Usage: reqx.py SCHED"""
import numpy as np, cvxpy as cp, sys, json, time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
from tilted_fast import constraint_rows
sched=sys.argv[1]; q=len(sched); n=2*2**q*4
R,rhs=constraint_rows(q)
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
real=[1.0,0.6,-0.3,0.0]; cplx=[np.exp(0.4j),np.exp(-1.3j),0.7*np.exp(0.9j),0.4*np.exp(-2.2j)]
pairs=[(a,b) for a in real for b in real+cplx]+[(a,b) for a in cplx for b in real]
t0=time.time()
W=cp.Variable((n,n),hermitian=True); w=cp.vec(W,order='C'); cons=[W>>0,R@w==rhs]; t=cp.Variable()
for cA,cB in pairs:
    S=np.ones((1,1))
    for s in sched: S=np.kron(S,jdiag(cA if s=='A' else cB).T)
    out=cp.reshape(link_op(S,q)@w,(8,8),order='C')
    Y=cp.Variable((8,8),hermitian=True); cons+=[Y>>0,Y>>(out-tgt(cA,cB))/2,cp.real(cp.trace(Y))<=t]
cp.Problem(cp.Minimize(t),cons).solve(solver="SCS",eps=float(__import__("os").environ.get("SCS_EPS","1e-6")),max_iters=300000)
print(json.dumps({"sched":sched,"val":float(t.value),"pairs":len(pairs),"secs":round(time.time()-t0)}),flush=True)
