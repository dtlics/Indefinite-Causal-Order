import numpy as np, sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
sched=sys.argv[1]; lam=sys.argv[2]; q=len(sched)
Wv=np.load(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..","data")+f"/W_{sched}_{lam}.npy").reshape(-1)
def out_of(cs):
    S=np.ones((1,1))
    for c in cs: S=np.kron(S,jdiag(c).T)
    return (link_op(S,q)@Wv).reshape(8,8)
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
I2=np.eye(2); X=np.array([[0,1],[1,0]]); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1,-1])
P=[I2,X,Y,Z]; nm="IXYZ"
def offblock_map(J):
    J=J.reshape(2,2,2,2,2,2)  # i,c,t ; i',c',t'
    M=np.zeros((4,4),complex)  # vec(out) = M vec(rho), row-major
    for i in range(2):
        for ii in range(2):
            Eo=J[i,0,:,ii,1,:]   # <0_c| Phi(|i><ii|) |1_c>
            M[:, i*2+ii]=Eo.reshape(-1)
    return M
B=np.array([np.kron(Pa,Pb.T).reshape(-1) for Pa in P for Pb in P]).T  # vec(Pa rho Pb) = kron(Pa,Pb^T) vec(rho)
Bm=[np.kron(Pa,Pb.T) for Pa in P for Pb in P]
G=np.array([[np.trace(a.conj().T@b) for b in Bm] for a in Bm])
def chi(M):
    v=np.array([np.trace(a.conj().T@M) for a in Bm]); c=np.linalg.solve(G,v)
    return {nm[k//4]+"r"+nm[k%4]:np.round(c[k],3) for k in range(16) if abs(c[k])>1e-3}
A=[i for i,s in enumerate(sched) if s=='A']; Bs=[i for i,s in enumerate(sched) if s=='B']
for cA,lab in [(1,'A=1'),(-1,'A=X')]:
    base=[cA if s=='A' else 1 for s in sched]
    print(lab,'target B=1  ',chi(offblock_map(tgt(cA,1))))
    print(lab,'target kickB',chi(offblock_map(tgt(cA,-1)-tgt(cA,1))))
    print(lab,'comb   B=1  ',chi(offblock_map(out_of(base))))
    for k in Bs:
        cs=list(base); cs[k]=-1
        print(lab,f'comb kick slot{k}',chi(offblock_map(out_of(cs)-out_of(base))))
