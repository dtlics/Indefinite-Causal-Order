# Cauchy-Schwarz split test: h <= 0.5*sqrt(v_P * Tr[J1 T1]) with T1 = I/d^{q+1} (uniform tester),
# v_P = d^{q+1} * max over covariant combs J0 (object (0,0)) of Tr[J0 Obar^dag Obar].
# Usage: python3 cs_split.py ORDER d...   (distinct labels, e.g. A1,B1)
import os, sys, numpy as np, cvxpy as cp, scipy.sparse as sp
os.environ.setdefault('DIAGOBJ','1')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sw_sdp3 as S

def terms(order,d):
    out=[(1.0,S.ident(['P','F'])),(-1.0,frozenset([frozenset((('t','P'),('b','F'))),frozenset((('t','F'),('b','P')))]))]
    out=[(w/2,E) for w,E in out]
    for k in order:
        new=[]
        for w,E in out:
            new.append((w/(d+1),E|S.ident([k+'i',k+'o'])))
            new.append((w/(d+1),E|frozenset([frozenset((('t',k+'i'),('b',k+'o'))),frozenset((('t',k+'o'),('b',k+'i')))])))
        out=new
    return out

def solve(d,order):
    labels=['P']+S.callnames(order)+['F']
    obj0=(0,0)
    Bf=[(obj0,obj0,D) for D in S.enum(labels,obj0,obj0)]
    N=len(Bf)
    T=terms(order,d)
    # Q = Obar^dag Obar as list of (coef, diagram)
    Q={}
    for w1,E1 in T:
        for w2,E2 in T:
            m,L=S.compose(S.flip(E1),E2,labels)
            Q[m]=Q.get(m,0.0)+w1*w2*d**L
    obj=np.zeros(N)
    for i,(_,_,D) in enumerate(Bf):
        tot=0.0
        for m,c in Q.items():
            mm,L=S.compose(D,m,labels); tot+=c*d**(L+S.trace_loops(mm,labels))
        obj[i]=tot*d**(len(order)+1)
    # comb constraints on object (0,0) only
    names=S.callnames(order); cobj=[(0,None)]
    blocks=[Bf]; eqs=[]
    R={}
    for i,(ct,cb,D) in enumerate(Bf):
        m,L=S.ptrace(D,['F']); R.setdefault((ct[0],cb[0],m),[]).append((0,i,d**L))
    lhs=R
    for k in range(len(order),0,-1):
        labk=['P']+names[:2*k-1]
        Bk=[(ct,cb,E) for ct in cobj for cb in cobj for E in S.enum(labk,ct,cb)]
        blocks.append(Bk); lev=len(blocks)-1
        for j,(ct,cb,E) in enumerate(Bk): lhs.setdefault((ct[0],cb[0],E|S.ident([names[2*k-1]])),[]).append((lev,j,-1.0))
        eqs.append((lhs,{})); lhs={}
        for j,(ct,cb,E) in enumerate(Bk):
            m,L=S.ptrace(E,[names[2*k-2]]); lhs.setdefault((ct[0],cb[0],m),[]).append((lev,j,d**L))
    eqs.append((lhs,{(0,0,S.ident(['P'])):1.0}))
    off=np.cumsum([0]+[len(b) for b in blocks]); NX=off[-1]
    x=cp.Variable(NX)
    ri=[];ci=[];vv=[];bvec=[];r=0
    for L,Rh in eqs:
        for key in set(L)|set(Rh):
            for (lev,j,cf) in L.get(key,[]): ri.append(r); ci.append(off[lev]+j); vv.append(cf)
            bvec.append(Rh.get(key,0.0)); r+=1
    Aeq=sp.csr_matrix((vv,(ri,ci)),shape=(r,NX))
    ncup=lambda D: sum(1 for pp in D if len({e[0] for e in pp})==1)
    sc=np.concatenate([[float(d)**(-ncup(E)/2) for (_,_,E) in b] for b in blocks])
    Aeq=Aeq@sp.diags(sc)
    rn=np.sqrt(np.asarray(Aeq.multiply(Aeq).sum(axis=1)).ravel()); rn[rn==0]=1
    Aeq=sp.diags(1/rn)@Aeq; bvec=np.array(bvec)/rn
    cons=[Aeq@x==bvec]
    ixX,repX=S.cat_irreps(labels,'X',d,objs=[obj0]); ixY,repY=S.cat_irreps(labels,'Y',d,objs=[obj0])
    gx=[ixX[(ct,cb,S.restrict(D,'X',ct,cb))] for ct,cb,D in Bf]
    gy=[ixY[(ct,cb,S.restrict(D,'Y',ct,cb))] for ct,cb,D in Bf]
    for rx in repX:
        A=rx[gx]
        for ry in repY:
            Bm=ry[gy]; da=A.shape[1]; db=Bm.shape[1]
            K=np.einsum('nab,ncd->acbdn',A,Bm).reshape(da*db*da*db,N)
            if np.abs(K).max()<1e-12: continue
            K=K*sc[:N][None,:]; K=K/np.abs(K).max()
            blk=cp.reshape(K@x[:N],(da*db,da*db),order='C')
            cons.append((blk+blk.T)/2>>0)
    p=cp.Problem(cp.Maximize((obj*sc[:N])@x[:N]),cons)
    p.solve(solver='CLARABEL')
    return p.value,p.status,N

if __name__=="__main__":
    order=sys.argv[1].split(',')
    for d in map(int,sys.argv[2:]):
        vP,st,N=solve(d,order)
        print(f"order={order} d={d} N={N} vP={vP:.6f} CSbound h<= {0.5*np.sqrt(max(vP,0)):.6f} {st}",flush=True)
