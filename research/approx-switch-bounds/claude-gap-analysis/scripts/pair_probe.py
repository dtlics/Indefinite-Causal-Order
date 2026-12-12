import numpy as np, sys, json, itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
sched=sys.argv[1]; lam=sys.argv[2]; pref=sys.argv[3] if len(sys.argv)>3 else "W"
q=len(sched); Wv=np.load(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..","data")+f"/{pref}_{sched}_{lam}.npy").reshape(-1)
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
def out_of(cs):
    S=np.ones((1,1))
    for c in cs: S=np.kron(S,jdiag(c).T)
    return (link_op(S,q)@Wv).reshape(8,8)
def td(X): ev=np.linalg.eigvalsh((X+X.conj().T)/2); return 0.5*np.abs(ev).sum()
A=[i for i,s in enumerate(sched) if s=='A']; B=[i for i,s in enumerate(sched) if s=='B']
def kick(idx): return [(-1 if i in idx else 1) for i in range(q)]
O0=out_of(kick([]))
TXZ=tgt(-1,-1)-tgt(-1,1)-tgt(1,-1)+tgt(1,1)
print("td(TXZ)",td(TXZ))
tot=0
for j in A:
  for k in B:
    D=out_of(kick([j,k]))-out_of(kick([j]))-out_of(kick([k]))+O0
    tot=tot+D
    a=np.vdot(TXZ,D).real/np.vdot(TXZ,TXZ).real
    print(f"pair A{j} B{k}: td(D)={td(D):.4f} proj_on_TXZ={a:.4f} td(D-a*TXZ)={td(D-a*TXZ):.4f}")
print("sum: td(sum-TXZ)",td(tot-TXZ), "proj",np.vdot(TXZ,tot).real/np.vdot(TXZ,TXZ).real)
# higher-order: all-kicked responses
for SA in range(len(A)+1):
  for SB in range(len(B)+1):
    pass
# response with all A kicked and all B kicked vs target
print("all-kicked err", td(out_of(kick(A+B))-tgt(-1,-1)), "A-all", td(out_of(kick(A))-tgt(-1,1)), "B-all", td(out_of(kick(B))-tgt(1,-1)), "none", td(O0-tgt(1,1)))
