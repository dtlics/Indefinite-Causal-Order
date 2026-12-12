"""Optimal corner comb on R(lam,lam)^2 (D^2), then probe it with per-slot inputs:
single X-kick (c=-1) on one A slot, single Z-kick on one B slot, and one of each,
around the identity point.  Compare with the target's kick responses."""
import numpy as np, cvxpy as cp, sys, json, itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
from tilted_fast import constraint_rows
sched=sys.argv[1]; lam=float(sys.argv[2]); q=len(sched); n=2*2**q*4
pts=[1,(1-lam),np.exp(1j*lam),np.exp(-1j*lam),(1-lam)*np.exp(1j*lam)]
W=cp.Variable((n,n),hermitian=True); w=cp.vec(W,order='C')
R,rhs=constraint_rows(q); cons=[W>>0,R@w==rhs]; t=cp.Variable()
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
def out_of(Wv,cs):
    S=np.ones((1,1))
    for c in cs: S=np.kron(S,jdiag(c).T)
    return (link_op(S,q)@Wv).reshape(8,8)
for cA in pts:
    for cB in pts:
        S=np.ones((1,1))
        for s in sched: S=np.kron(S,jdiag(cA if s=='A' else cB).T)
        out=cp.reshape(link_op(S,q)@w,(8,8),order='C')
        Y=cp.Variable((8,8),hermitian=True); cons+=[Y>>0,Y>>(out-tgt(cA,cB))/2,cp.real(cp.trace(Y))<=t]
cp.Problem(cp.Minimize(t),cons).solve(solver="SCS",eps=1e-8,max_iters=300000)
Wv=np.asarray(W.value).reshape(-1)
def td(X): ev=np.linalg.eigvalsh((X+X.conj().T)/2); return 0.5*np.abs(ev).sum()
res={"sched":sched,"lam":lam,"opt":float(t.value)}
A=[i for i,s in enumerate(sched) if s=='A']; B=[i for i,s in enumerate(sched) if s=='B']
base=[1]*q
# kick responses: sum over slots of (out with kick) - (#slots)*out(base), compare with target difference
O0=out_of(Wv,base); T0=tgt(1,1)
rA=sum(out_of(Wv,[(-1 if i==j else 1) for i in range(q)]) for j in A)-len(A)*O0
rB=sum(out_of(Wv,[(-1 if i==k else 1) for i in range(q)]) for k in B)-len(B)*O0
rAB=sum(out_of(Wv,[(-1 if i in (j,k) else 1) for i in range(q)]) for j in A for k in B)
rAB=rAB-len(B)*(rA+len(A)*O0)-len(A)*(rB+len(B)*O0)+len(A)*len(B)*O0
res.update({"base_err":td(O0-T0),
 "kickA_err":td(rA-(tgt(-1,1)-T0)),"kickB_err":td(rB-(tgt(1,-1)-T0)),
 "kickAB_err":td(rAB-(tgt(-1,-1)-tgt(-1,1)-tgt(1,-1)+T0)),
 "kickAB_target_size":td(tgt(-1,-1)-tgt(-1,1)-tgt(1,-1)+T0)})
print(json.dumps(res),flush=True)
np.save(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..","data")+f"/W_{sched}_{lam}.npy",np.asarray(W.value))
