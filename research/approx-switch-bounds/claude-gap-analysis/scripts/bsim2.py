# Can B = Psi_{W^T,+} (rho -> (I + W^T rho^T Wbar)/(d+1)) be produced exactly by a 1-slot superchannel
# with ONE query to the unitary W ?  (A = Ad_W o Psi trivially can.)
import numpy as np, cvxpy as cp, sys
from scipy.stats import unitary_group
d=int(sys.argv[1]); nq=d**4+4; import os; MODE=os.environ.get("MODE","B")
rng=np.random.default_rng(0)
def ket(W):  # |W>> on (Yin,Yout) = sum_k |k> (x) W|k>
    v=np.zeros(d*d,complex)
    for k in range(d): v[k*d:(k+1)*d]=W[:,k]
    return v
SW=np.zeros((d*d,d*d))
for i in range(d):
    for j in range(d): SW[j*d+i,i*d+j]=1
def JB(W):
    M=np.kron(np.eye(d),W.T)@SW@np.kron(np.eye(d),W.conj())
    v=ket(W.T); return np.outer(v,v.conj()) if MODE=="T" else (np.eye(d*d)+M)/(d+1)
# S on X,Yin,Yout,Z (order), superchannel: Tr_Z S = Tr_{Z Yout} S (x) I_Yout/d ... use standard:
D=d**4
S=cp.Variable((D,D),hermitian=True)
def ptr(Mexpr,dims,keep):
    return cp.partial_trace(Mexpr,dims,axis=keep)
dims=[d,d,d,d]
cons=[S>>0]
# comb conditions: Tr_Z S = I_Yout (x) R(X,Yin),  Tr_Yin R = I_X
TZ=cp.partial_trace(S,dims,axis=3)                      # X,Yin,Yout
R=cp.Variable((d*d,d*d),hermitian=True)
cons.append(TZ==cp.kron(R,np.eye(d)))
cons.append(cp.partial_trace(R,[d,d],axis=1)==np.eye(d))
errs=[]
for t in range(nq):
    W=unitary_group.rvs(d,random_state=rng)
    k=ket(W); P=np.outer(k,k.conj())
    # link: Tr_{Yin Yout}[ S^{T_{Y}} (I_X (x) P (x) I_Z) ] ; S^{T_Y}·P trace = S·P^T
    big=np.kron(np.kron(np.eye(d),P.T),np.eye(d))
    out=cp.partial_trace(cp.partial_trace(S@big,[d,d,d,d],axis=2),[d,d,d],axis=1)  # X,Z
    errs.append(out-JB(W))
t=cp.Variable()
cons+= [cp.norm(e,'fro')<=t for e in errs]
p=cp.Problem(cp.Minimize(t),cons); p.solve(solver='SCS',eps=1e-8,max_iters=200000)
print(d,p.status,t.value)
