"""Slot-derivative algebra (round 6). Slot kernel jdiag(c) = J1 + a*(2Ji) + b*(-4Jr), a=Im c/2, b=(1-Re c)/4.
D_j <-> kernel 2Ji at slot j, D_j^2 <-> -4Jr. Kick (c=-1) = 1 + D^2/2.  Reports defects of the conditions
 (U) unitary exactness to low order, (F) first-order noise: L C_D w = 0, L C_E w = 0, (K) double kick."""
import numpy as np, sys, itertools
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, link_op, Hd
sched=sys.argv[1]; lam=sys.argv[2]; pref=sys.argv[3] if len(sys.argv)>3 else "W"
q=len(sched); Wv=np.load(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)),"..","data")+f"/{pref}_{sched}_{lam}.npy").reshape(-1)
J1=np.array([[1,1],[1,1]],complex); Jr=np.array([[0,1],[1,0]],complex); Ji=np.array([[0,1j],[-1j,0]])
K={'1':J1,'D':2*Ji,'DD':-4*Jr}
def out(lab):
    S=np.ones((1,1))
    for l in lab: S=np.kron(S,K[l].T)
    return (link_op(S,q)@Wv).reshape(8,8)
def tgt(cA,cB): return C.switch_choi(schur_kraus(cA,Hd),schur_kraus(cB,basis_B(0.0)))
# target in the same basis: T(c) affine; coefficient extraction
def tco(la,lb):
    def part(l,which):
        # returns dict c-> weight so that sum w*T(c) gives the l-coefficient
        if l=='1': return {1:1.0}
        if l=='D': return {1j:2.0,1:-2.0}      # 2*Ji coeff: T(i)-T(1) = (Im)TI - TR ... see below
        if l=='DD': return {1:-2.0,-1:2.0}    # -4*TR*(...)
    # T(c)=T0+Re c*TR+Im c*TI with T(1)=T0+TR; kernel coefficient of '1' is T(1)=T0+TR? use direct linear solve instead
    return None
def coef(cfun):
    # T as function of one c with the other fixed: T(c)=P+Re c*R+Im c*I -> in kernel basis: J1-coef=P+R, D-coef=I/2, DD-coef=-R/4... 
    P=(cfun(1)+cfun(-1))/2; R=(cfun(1)-cfun(-1))/2; I=cfun(1j)-P
    return {'1':P+R,'D':2*I,'DD':-4*R}
def tgt_lab(la,lb):
    # bilinear: apply coef in A then in B
    fA=lambda cA: coef(lambda cB: tgt(cA,cB))[lb]
    return coef(fA)[la]
def td(X): ev=np.linalg.eigvalsh((X+X.conj().T)/2); return 0.5*np.abs(ev).sum()
A=[i for i,s in enumerate(sched) if s=='A']; B=[i for i,s in enumerate(sched) if s=='B']
def lab(d): return [d.get(i,'1') for i in range(q)]
def S(assign_list): return sum(out(lab(d)) for d in assign_list)
sumD=[{j:'D'} for j in A]; sumE=[{k:'D'} for k in B]
sumDD=[{j:'DD'} for j in A]; sumEE=[{k:'DD'} for k in B]
CD=[{j:'D',jj:'D'} for j in A for jj in A if j!=jj]; CE=[{k:'D',kk:'D'} for k in B for kk in B if k!=kk]
def prod(L1,L2): return [ {**a,**b} for a in L1 for b in L2 if not (set(a)&set(b))]
rep={}
rep['base']=td(out(lab({}))-tgt_lab('1','1'))
rep['U:D']=td(S(sumD)-tgt_lab('D','1')); rep['U:E']=td(S(sumE)-tgt_lab('1','D'))
rep['U:DE']=td(S(prod(sumD,sumE))-tgt_lab('D','D'))
rep['F:DD']=td(S(sumDD)-tgt_lab('DD','1')); rep['F:EE']=td(S(sumEE)-tgt_lab('1','DD'))
rep['F:C_D']=td(S(CD)) if CD else 0.0; rep['F:C_E']=td(S(CE)) if CE else 0.0
rep['K:DDEE']=td(S(prod(sumDD,sumEE))-tgt_lab('DD','DD'))
rep['size:DDEE']=td(tgt_lab('DD','DD'))
print(sched,lam,{k:round(float(v),4) for k,v in rep.items()})
