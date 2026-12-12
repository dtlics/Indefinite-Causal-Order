"""Is there a comb exact on all unitary pairs AND exact to first order in the noise
(radial derivative d/dr_A, d/dr_B at |c_A|=|c_B|=1)?  D^2 (theta=0), compressed slots.
Minimise the worst violation t over unit-circle samples.  t=0 => such a comb exists."""
import numpy as np, cvxpy as cp, sys, json, time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
from tilted_fast import constraint_rows
def djdiag(c): return np.array([[0,c],[np.conj(c),0]])
def slot_prod(sched,cA,cB,deriv=None):
    """Kron of slot kernels; deriv='A' or 'B' gives the radial derivative (sum over slots)."""
    mats=[jdiag(cA if s=='A' else cB).T for s in sched]
    if deriv is None:
        S=np.ones((1,1))
        for m in mats: S=np.kron(S,m)
        return S
    tot=0
    for j,s in enumerate(sched):
        if s!=deriv: continue
        S=np.ones((1,1))
        for k,m in enumerate(mats): S=np.kron(S, djdiag(cA if s=='A' else cB).T if k==j else m)
        tot=tot+S
    return tot
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
def solve(sched, angles, which):
    q=len(sched); n=2*2**q*4
    W=cp.Variable((n,n),hermitian=True); w=cp.vec(W,order='C')
    R,rhs=constraint_rows(q); cons=[W>>0,R@w==rhs]; t=cp.Variable(); viol=[]
    for a in angles:
        for b in angles:
            cA,cB=np.exp(1j*a),np.exp(1j*b)
            terms=[(slot_prod(sched,cA,cB), tgt(cA,cB))]
            if 'A' in which: terms.append((slot_prod(sched,cA,cB,'A'), tgt(cA,cB)-tgt(0,cB)))
            if 'B' in which: terms.append((slot_prod(sched,cA,cB,'B'), tgt(cA,cB)-tgt(cA,0)))
            for S,T in terms:
                out=cp.reshape(link_op(S,q)@w,(8,8),order='C')
                cons.append(cp.norm(out-T,'fro')<=t)
    cp.Problem(cp.Minimize(t),cons).solve(solver="SCS",eps=1e-9,max_iters=400000)
    return float(t.value)
if __name__=="__main__":
    sched=sys.argv[1]; which=sys.argv[2] if len(sys.argv)>2 else 'AB'
    ang=[0,1.1,2.3,3.7,5.0]
    t0=time.time(); v=solve(sched,ang,which)
    print(json.dumps({"sched":sched,"first_order":which,"viol":v,"secs":round(time.time()-t0)}),flush=True)
