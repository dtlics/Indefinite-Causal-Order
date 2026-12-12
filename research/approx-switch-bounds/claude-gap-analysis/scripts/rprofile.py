import numpy as np, sys, itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
sched=sys.argv[1]; q=len(sched); Wv=np.load(f'Wgrid_{sched}.npy'); UB=basis_B(0.0)
def L(cs):
    S=np.ones((1,1))
    for c in cs: S=np.kron(S,jdiag(c).T)
    return (link_op(S,q)@Wv.reshape(-1)).reshape(8,8)
td=lambda X: 0.25*np.abs(np.linalg.eigvalsh((X+X.conj().T)/2)).sum()
rs=np.linspace(0,1,6); worst=0
for th in [0.0,0.7,1.6,2.5]:
  for thb in [0.0,1.1,2.2]:
    M=np.zeros((6,6))
    for i,r in enumerate(rs):
      for j,rb in enumerate(rs):
        cA=r*np.exp(1j*th); cB=rb*np.exp(1j*thb)
        M[i,j]=td(L([cA if s=='A' else cB for s in sched])-C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,UB)))
    worst=max(worst,M.max())
    if th==0.7 and thb==1.1: print(np.round(M,4))
print("worst over grid of r,theta:",round(worst,5))
