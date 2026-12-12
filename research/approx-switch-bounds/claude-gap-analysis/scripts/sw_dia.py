# Minimal half-diamond error of q-call combs (fixed order or parallel) simulating S[Psi_{W,+},Psi_{W^T,+}],
# exact via symmetry: optimal comb is invariant under W->XWY^dag (two-group typed Brauer category algebra),
# error is W-independent; at W=I the Watrous SDP variable Z lives in the commutant of the stabilizer
# {(X,X)} acting by V=|0><0|X+|1><1|conj(X) on C_in P and C_out F (one-group typed algebra).
import numpy as np, sys, os, cvxpy as cp
from sw_sdp import *
def tyM(lbl,c):
    if lbl=='P': return ('X',-1) if c[0]==0 else ('X',+1)
    if lbl=='F': return ('X',+1) if c[1]==0 else ('X',-1)
    raise KeyError(lbl)
def comb(d,order,parallel,cons):
    labels=['P']+callnames(order)+['F']
    Bf=[(ct,cb,D) for ct in OBJS for cb in OBJS for D in enum(labels,ct,cb)]
    N=len(Bf); c=cp.Variable(N)
    def add(Dct,k,v): Dct[k]=Dct[k]+v if k in Dct else v
    def lin_eq(lhs,rhs):
        keys=list(set(lhs)|set(rhs))
        cons.append(cp.hstack([lhs.get(k,0)-rhs.get(k,0)+0*c[0] for k in keys])==0)
    cobj=[(a,None) for a in (0,1)]
    lhs={}
    for i,(ct,cb,D) in enumerate(Bf):
        if ct[1]!=cb[1]: continue
        m,L=ptrace(D,['F']); add(lhs,(ct[0],cb[0],m),d**L*c[i])
    names=callnames(order)
    if parallel:
        outs=[k+'o' for k in order]; ins=[k+'i' for k in order]
        B1=[(ct,cb,E) for ct in cobj for cb in cobj for E in enum(['P']+ins,ct,cb)]
        v=cp.Variable(len(B1)); rhs={}
        for j,(ct,cb,E) in enumerate(B1): add(rhs,(ct[0],cb[0],E|ident(outs)),v[j])
        lin_eq(lhs,rhs); lhs={}
        for j,(ct,cb,E) in enumerate(B1):
            m,L=ptrace(E,ins); add(lhs,(ct[0],cb[0],m),d**L*v[j])
    else:
        for k in range(len(order),0,-1):
            labk=['P']+names[:2*k-1]
            Bk=[(ct,cb,E) for ct in cobj for cb in cobj for E in enum(labk,ct,cb)]
            v=cp.Variable(len(Bk)); rhs={}
            for j,(ct,cb,E) in enumerate(Bk): add(rhs,(ct[0],cb[0],E|ident([names[2*k-1]])),v[j])
            lin_eq(lhs,rhs); lhs={}
            for j,(ct,cb,E) in enumerate(Bk):
                m,L=ptrace(E,[names[2*k-2]]); add(lhs,(ct[0],cb[0],m),d**L*v[j])
    lin_eq(lhs,{(a,a,ident(['P'])):1.0 for a in (0,1)})
    ixX,repX=cat_irreps(labels,'X',d); ixY,repY=cat_irreps(labels,'Y',d)
    gx=[ixX[(ct,cb,restrict(D,'X',ct,cb))] for ct,cb,D in Bf]
    gy=[ixY[(ct,cb,restrict(D,'Y',ct,cb))] for ct,cb,D in Bf]
    for rx in repX:
        A=rx[gx]
        for ry in repY:
            Bm=ry[gy]; da=A.shape[1]; db=Bm.shape[1]
            K=np.einsum('nab,ncd->acbdn',A,Bm).reshape(da*db*da*db,N)
            if np.abs(K).max()<1e-12: continue
            blk=cp.reshape(K@c,(da*db,da*db),order='C'); cons.append((blk+blk.T)/2>>0)
    return Bf,c,labels
def psd_alg(expr_by_key,Bz,ix,reps,cons):
    vec=cp.hstack([expr_by_key.get(b,0)+0*cp.Constant(0) for b in Bz])
    for r in reps:
        da=r.shape[1]; K=np.einsum('nab->abn',r).reshape(da*da,len(Bz))
        blk=cp.reshape(K@vec,(da,da),order='C'); cons.append((blk+blk.T)/2>>0)
def solve(d,order,parallel=False):
    cons=[]
    Bf,c,labels=comb(d,order,parallel,cons)
    calls=callnames(order)
    # comb output at W=I: link with calls (I+SWAP)/(d+1)
    terms=[(1.0,ident(['P','F']))]
    for k in order:
        new=[]
        for w,E in terms:
            new.append((w/(d+1),E|ident([k+'i',k+'o'])))
            new.append((w/(d+1),E|frozenset([frozenset((('t',k+'i'),('b',k+'o'))),frozenset((('t',k+'o'),('b',k+'i')))])))
        terms=new
    JC={}
    for i,(ct,cb,D) in enumerate(Bf):
        for w,E in terms:
            m,L=compose(D,E,labels); m2,L2=ptrace(m,calls)
            key=(ct,cb,m2); JC[key]=JC.get(key,0)+w*d**(L+L2)*c[i]
    idPF=ident(['P','F']); cupcap=frozenset([frozenset((('t','P'),('t','F'))),frozenset((('b','P'),('b','F')))])
    swap=frozenset([frozenset((('t','P'),('b','F'))),frozenset((('t','F'),('b','P')))])
    s=1/(d+1)**2; o0=(0,0); o1=(1,1)
    JT={(o0,o0,idPF):(d+2)*s,(o0,o0,cupcap):s,(o1,o1,idPF):(d+2)*s,(o1,o1,cupcap):s,
        (o0,o1,cupcap):s,(o0,o1,swap):(d+2)*s,(o1,o0,cupcap):s,(o1,o0,swap):(d+2)*s}
    Bz=[(ct,cb,E) for ct in OBJS for cb in OBJS for E in enum(['P','F'],ct,cb,None,tyM)]
    for k in list(JC)+list(JT): assert k in Bz,k
    ixz,repz=cat_irreps(['P','F'],'X',d,OBJS,tyM)
    z=cp.Variable(len(Bz)); Z={b:z[i] for i,b in enumerate(Bz)}
    psd_alg(Z,Bz,ixz,repz,cons)
    ZmD={b:Z[b]-JC.get(b,0)+JT.get(b,0) for b in Bz}
    psd_alg(ZmD,Bz,ixz,repz,cons)
    t=cp.Variable()
    for a in (0,1):
        tr=0
        for i,(ct,cb,E) in enumerate(Bz):
            if ct[0]==a and cb[0]==a and ct[1]==cb[1]:
                m,L=ptrace(E,['F'])
                assert m==ident(['P']),m
                tr=tr+d**L*z[i]
        cons.append(tr<=t)
    p=cp.Problem(cp.Minimize(t),cons); p.solve(solver=SOLVER,**KW)
    return p.value,p.status,len(Bf)
if __name__=="__main__":
    order=list(sys.argv[1].split(',')) if sys.argv[1]!='-' else []
    par=sys.argv[2]=='par'
    for d in [int(x) for x in sys.argv[3:]]:
        v,s,N=solve(d,order,par)
        pm=(d-1)*(d+2)/(4*(d+1)**2)
        print(f"order={order} {'par' if par else 'seq'} d={d} N={N} eps*={v:.8f} p-/2={pm:.6f} {s}",flush=True)
