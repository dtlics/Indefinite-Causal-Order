"""Check: with T_p = depolarizing (1-p) id + p R_{I/d}, the switch S (control |+>) satisfies
S[A o T_pa, B] + S[A, B o T_pb] - S[A o T_pa, B o T_pb] - S[A,B] = -pa*pb*S[A - A o R, B - B o R]  (bilinear extension),
and the half-diamond-type size of the error is <= 4 pa pb. Uses random qubit/qutrit channels, Kraus-level switch."""
import numpy as np
rng=np.random.default_rng(7)
def randchan(d,r):
    G=rng.normal(size=(d*r,d))+1j*rng.normal(size=(d*r,d)); Q,_=np.linalg.qr(G); return [Q[k*d:(k+1)*d] for k in range(r)]
def compose(K2,K1): return [a@b for a in K2 for b in K1]          # K2 after K1
def depol(d,p):
    P=[np.eye(d,dtype=complex)*np.sqrt(1-p)]
    for i in range(d):
        for j in range(d):
            E=np.zeros((d,d),complex); E[i,j]=np.sqrt(p/d); P.append(E)
    return P
def switch_choi(KA,KB,d):
    J=np.zeros((2*d*d,2*d*d),complex)
    for A in KA:
        for B in KB:
            W=(np.kron([[1],[0]],B@A)+np.kron([[0],[1]],A@B))/np.sqrt(2)
            v=sum(np.kron(np.eye(d)[i],W[:,i]) for i in range(d)); J+=np.outer(v,v.conj())
    return J/d
for d in (2,3):
    A=randchan(d,3); B=randchan(d,2); pa,pb=0.13,0.29
    Ta,Tb=depol(d,pa),depol(d,pb); R=depol(d,1.0)
    S=lambda X,Y: switch_choi(X,Y,d)
    lhs=S(compose(A,Ta),B)+S(A,compose(B,Tb))-S(compose(A,Ta),compose(B,Tb))-S(A,B)
    AR,BR=compose(A,R),compose(B,R)
    rhs=-pa*pb*(S(A,B)-S(AR,B)-S(A,BR)+S(AR,BR))
    print(d,"identity residual",np.abs(lhs-rhs).max(),"| Choi trace norm of error",np.abs(np.linalg.eigvalsh(lhs)).sum(),"<= 8 pa pb =",8*pa*pb)
