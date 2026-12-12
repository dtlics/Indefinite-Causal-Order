# "Phase-role" comb class on D^2 (flip picture). Fixed call order; in each control branch every call
# acts either on the target (sigma=+1, or inverted sigma=-1 via Pauli conjugation) or on an ancilla that is an
# eigenstate of the call's flip Pauli (eigenvalue +1 or -1), where the call only produces a phase.
# Output per flip pattern is a pure branch superposition; we average over flips and mix over role assignments.
import numpy as np, itertools, sys, cvxpy as cp, json
I2=np.eye(2); X=np.array([[0,1],[1,0]],complex); Z=np.diag([1,-1]).astype(complex)
def UX(t): return np.cos(t/2)*I2-1j*np.sin(t/2)*X
def UZ(t): return np.cos(t/2)*I2-1j*np.sin(t/2)*Z
ROLES=['T+','T-','P0','P1']
def call_op(kind,ang,flip,role):
    # returns (matrix on target or None, phase)
    if kind=='A':
        U=UX(ang)@np.linalg.matrix_power(X,flip)
        if role=='T+': return U,1
        if role=='T-': return Z@U@Z,1
        if role=='P0': return None,np.exp(-1j*ang/2)
        return None,np.exp(1j*ang/2)*(-1)**flip
    else:
        V=UZ(ang)@np.linalg.matrix_power(Z,flip)
        if role=='T+': return V,1
        if role=='T-': return X@V@X,1
        if role=='P0': return None,np.exp(-1j*ang/2)
        return None,np.exp(1j*ang/2)*(-1)**flip
def choi_vec(W0,W1,ph0,ph1):
    v=np.zeros(8,complex)  # R(2) x C(2) x T(2)
    for i in range(2):
        e=np.zeros(2); e[i]=1
        v[i*4+0*2:i*4+0*2+2]+=ph0*(W0@e)
        v[i*4+1*2:i*4+1*2+2]+=ph1*(W1@e)
    return v/2
def target(cA,cB):
    rA,fA=abs(cA),np.angle(cA); rB,fB=abs(cB),np.angle(cB)
    pA,pB=(1-rA)/2,(1-rB)/2; T=np.zeros((8,8),complex)
    for a in (0,1):
        for b in (0,1):
            U=UX(fA)@np.linalg.matrix_power(X,a); V=UZ(fB)@np.linalg.matrix_power(Z,b)
            v=choi_vec(V@U,U@V,1,1); w=(pA if a else 1-pA)*(pB if b else 1-pB)
            T+=w*np.outer(v,v.conj())
    return T
def proto(sched,roles,cA,cB):
    # roles: tuple of (role_br0, role_br1) per call
    rA,fA=abs(cA),np.angle(cA); rB,fB=abs(cB),np.angle(cB)
    pr={'A':(1-rA)/2,'B':(1-rB)/2}; ang={'A':fA,'B':fB}
    q=len(sched); O=np.zeros((8,8),complex)
    for flips in itertools.product((0,1),repeat=q):
        w=1.0
        for k,f in zip(sched,flips): w*= pr[k] if f else 1-pr[k]
        if w==0: continue
        Ws=[];phs=[]
        for br in (0,1):
            W=I2.copy(); ph=1
            for j,k in enumerate(sched):
                M,p=call_op(k,ang[k],flips[j],roles[j][br])
                if M is not None: W=M@W
                ph*=p
            Ws.append(W);phs.append(ph)
        v=choi_vec(Ws[0],Ws[1],phs[0],phs[1]); O+=w*np.outer(v,v.conj())
    return O
def valid(sched,roles):
    # each branch must have net one A rotation and one B rotation on target? (not required; let optimizer decide)
    return True
if __name__=="__main__":
    sched=sys.argv[1]
    pts=[0,1,-1,1j,-1j,0.5,0.5j,-0.5,-0.5j,np.exp(0.7j)*0.8]
    grid=[(a,b) for a in pts for b in pts]
    allroles=list(itertools.product(itertools.product(ROLES,ROLES),repeat=len(sched)))
    print(len(allroles),"assignments",flush=True)
    tg=[target(a,b) for a,b in grid]
    D=[[proto(sched,r,a,b)-tg[g] for g,(a,b) in enumerate(grid)] for r in allroles]
    w=cp.Variable(len(allroles),nonneg=True); t=cp.Variable(); cons=[cp.sum(w)==1]
    for g in range(len(grid)):
        E=sum(w[j]*D[j][g] for j in range(len(allroles)))
        Y=cp.Variable((8,8),hermitian=True); cons+=[Y>>0,Y>>E,cp.real(cp.trace(Y))<=t]
    cp.Problem(cp.Minimize(t),cons).solve(solver="SCS",eps=1e-7,max_iters=200000)
    print(json.dumps({"sched":sched,"val":float(t.value)}))
    idx=np.argsort(-w.value)[:12]
    for j in idx:
        if w.value[j]>1e-4: print(round(float(w.value[j]),4),allroles[j])
