# Exact symmetry-reduced SDP for the switch witness of ASB-73.
# Max over combs (fixed call order, or parallel) of E_W Tr[O(W) J(comb)], calls A=Psi_{W,+}, B=Psi_{W^T,+},
# control input |+>, witness O_01 of proofs/19 (2.1), covariantized (see switch-gap-analysis.md 10.17).
# Twirl W -> X W Y^dag acts on C_in P by V=|0><0|(x)X + |1><1|(x)conj(Y) (also on C_out F), so each
# control block gives P, F a different symmetry type. Invariant combs = typed Brauer category algebra
# over control objects c=(c_in,c_out); strands split into an X group and a Y group.
import numpy as np, itertools, sys, os, cvxpy as cp
SOLVER=os.environ.get('SOLVER','CLARABEL')
KW=dict(eps=float(os.environ.get('SCSEPS','1e-10')),max_iters=2000000) if SOLVER=='SCS' else dict(tol_gap_abs=float(os.environ.get('CTOL','1e-11')),tol_gap_rel=float(os.environ.get('CTOL','1e-11')),tol_feas=float(os.environ.get('CTOL','1e-11')),max_iter=400)

def types(lbl,c):
    """(group, orient) of strand lbl on an object c=(cin,cout); cout None if F absent"""
    if lbl=='P': return ('X',-1) if c[0]==0 else ('Y',+1)
    if lbl=='F': return ('X',+1) if c[1]==0 else ('Y',-1)
    k=lbl[0]; io=lbl[-1]
    return {('A','i'):('Y',-1),('A','o'):('X',-1),('B','i'):('X',+1),('B','o'):('Y',+1)}[(k,io)]

def enum(labels,ct,cb,group=None,tyf=None):
    tyf=tyf or types
    eps=[(s,l) for s in 'tb' for l in labels]
    ty={('t',l):tyf(l,ct) for l in labels}; ty.update({('b',l):tyf(l,cb) for l in labels})
    if group: eps=[e for e in eps if ty[e][0]==group]
    def ok(e1,e2):
        (g1,o1),(g2,o2)=ty[e1],ty[e2]
        if g1!=g2: return False
        return o1==-o2 if e1[0]==e2[0] else o1==o2
    out=[]
    def rec(rem,acc):
        if not rem: out.append(frozenset(acc)); return
        e=rem[0]
        for j in range(1,len(rem)):
            if ok(e,rem[j]): rec(rem[1:j]+rem[j+1:],acc+[frozenset((e,rem[j]))])
    rec(eps,[]); return out

def close(pairs,glue):
    """pairs: 2-sets of nodes (each node in exactly one); glue: list of (u,v). Each node has <=1 glue edge.
    Return (frozenset of result pairs on unglued nodes, #closed loops)"""
    pe={}
    for p in pairs:
        u,v=tuple(p); pe[u]=v; pe[v]=u
    ge={}
    for u,v in glue: ge[u]=v; ge[v]=u
    seen=set(); res=[]
    for s in pe:
        if s in ge or s in seen: continue
        cur=s; seen.add(cur)
        while True:
            x=pe[cur]; seen.add(x)
            if x not in ge: break
            cur=ge[x]; seen.add(cur)
        res.append(frozenset((s,x)))
    loops=0
    for s in pe:
        if s in seen: continue
        loops+=1; cur=s
        while True:
            seen.add(cur); x=pe[cur]; seen.add(x); cur=ge[x]
            if cur==s: break
    return frozenset(res),loops

def compose(D1,D2,labels):
    """D1 (top) * D2 (bottom-first operator product D1 D2): glue D1 bottom with D2 top"""
    P=[frozenset(((1,)+a,(1,)+b)) for a,b in map(tuple,D1)]+[frozenset(((2,)+a,(2,)+b)) for a,b in map(tuple,D2)]
    glue=[((1,'b',l),(2,'t',l)) for l in labels]
    r,L=close(P,glue)
    def back(x): return (x[1],x[2])
    return frozenset(frozenset(map(back,p)) for p in r),L
def ptrace(D,labels):
    glue=[(('t',l),('b',l)) for l in labels]
    return close(D,glue)
def trace_loops(D,labels): return ptrace(D,labels)[1]
def flip(D):
    sw=lambda e:('b' if e[0]=='t' else 't',e[1])
    return frozenset(frozenset(map(sw,p)) for p in D)
def ident(labels): return frozenset(frozenset((('t',l),('b',l))) for l in labels)
def restrict(D,group,ct,cb,tyf=None):
    tyf=tyf or types
    ty=lambda e: tyf(e[1],ct if e[0]=='t' else cb)[0]
    return frozenset(p for p in D if ty(next(iter(p)))==group)

OBJS=[(a,b) for a in (0,1) for b in (0,1)] if not os.environ.get("DIAGOBJ") else [(0,0),(1,1)]
def cat_irreps(labels,group,d,objs=OBJS,tyf=None):
    tyf=tyf or types
    B=[(ct,cb,x) for ct in objs for cb in objs for x in enum(labels,ct,cb,group,tyf)]
    ix={b:i for i,b in enumerate(B)}; N=len(B)
    glab=lambda c:[l for l in labels if tyf(l,c)[0]==group]
    def mul(a,b):
        if a[1]!=b[0]: return None,0
        m,L=compose(a[2],b[2],glab(a[1])); return (a[0],b[1],m),L
    def tau(a): return d**trace_loops(a[2],glab(a[0])) if a[0]==a[1] else 0.0
    G=np.zeros((N,N))
    for i,a in enumerate(B):
        at=(a[1],a[0],flip(a[2]))
        for j,b in enumerate(B):
            m,L=mul(at,b)
            if m is not None: G[i,j]=d**L*tau(m)
    nrm=1/np.sqrt(np.diag(G)); G=G*nrm[:,None]*nrm[None,:]
    w,V=np.linalg.eigh(G); assert w.min()>1e-9,(group,w.min())
    Gh=V@np.diag(np.sqrt(w))@V.T; Ghi=V@np.diag(1/np.sqrt(w))@V.T
    Lm=np.zeros((N,N,N)); Rm=np.zeros((N,N,N))
    for g,a in enumerate(B):
        for j,b in enumerate(B):
            m,L=mul(a,b)
            if m is not None: Lm[g][ix[m],j]+=d**L
            m,L=mul(b,a)
            if m is not None: Rm[g][ix[m],j]+=d**L
    # similarity to normalized basis: Lhat = N^-1 L N
    Lm=Lm/nrm[None,:,None]*nrm[None,None,:]; Rm=Rm/nrm[None,:,None]*nrm[None,None,:]
    M=Gh@Lm@Ghi; R=Gh@Rm@Ghi
    rng=np.random.default_rng(1); c=rng.normal(size=N)*nrm
    bb=np.einsum('g,gij->ij',c,R); bb=bb+bb.T
    e,U=np.linalg.eigh(bb)
    sca=max(1.0,np.abs(e).max())
    groups=[]; cur=[0]
    for k in range(1,N):
        if abs(e[k]-e[k-1])<1e-7*sca: cur.append(k)
        else: groups.append(cur); cur=[k]
    groups.append(cur)
    reps=[]; chars=[]
    for gr in groups:
        Q=U[:,gr]; mats=Q.T@M@Q
        ch=np.einsum('gaa->g',mats)*nrm
        if any(np.allclose(ch,c2,atol=1e-6*max(1,np.abs(ch).max())) for c2 in chars): continue
        chars.append(ch); reps.append(mats)
    assert sum(r.shape[1]**2 for r in reps)==N,[r.shape[1] for r in reps]
    return ix,reps

def callnames(order): return [s for k in order for s in (k+'i',k+'o')]

def solve(d,order,parallel=False,verbose=False):
    labels=['P']+callnames(order)+['F']
    nc=lambda D: sum(1 for pp in D if len({e[0] for e in pp})==1)
    keep=(lambda D: nc(D)==0) if os.environ.get('NOCUP') else (lambda D: True)
    tmax=int(os.environ.get('TMAX','99'))
    thr=lambda D: sum(1 for pp in D if len({e[0] for e in pp})==2)
    Bf=[(ct,cb,D) for ct in OBJS for cb in OBJS for D in enum(labels,ct,cb) if keep(D) and thr(D)<=tmax]
    N=len(Bf); c=cp.Variable(N)
    # objective
    def call_terms():
        out=[(1.0,ident(['P','F'])),(-1.0,frozenset([frozenset((('t','P'),('b','F'))),frozenset((('t','F'),('b','P')))]))]
        out=[(w/2,E) for w,E in out]
        for k in order:
            new=[]
            for w,E in out:
                new.append((w/(d+1),E|ident([k+'i',k+'o'])))
                new.append((w/(d+1),E|frozenset([frozenset((('t',k+'i'),('b',k+'o'))),frozenset((('t',k+'o'),('b',k+'i')))])))
            out=new
        return out
    terms=call_terms()
    obj=np.zeros(N)
    for i,(ct,cb,D) in enumerate(Bf):
        if ct[1]==cb[1]: continue
        if os.environ.get('WIT','bar')=='bar' and not (ct[0]==ct[1] and cb[0]==cb[1]): continue
        tot=0.0
        for w,E in terms:
            m,L=compose(D,E,labels); tot+=w*d**(L+trace_loops(m,labels))
        obj[i]=-0.25*tot
    cons=[]
    import scipy.sparse as sp
    cobj=[(a,None) for a in (0,1)]
    names=callnames(order)
    # levels: list of (basis) ; equality rows keyed; x = concat of all level vectors
    blocks=[Bf]; rows=[]   # rows: list of dict key->list of (level, idx, coef)
    def trF():
        R={}
        for i,(ct,cb,D) in enumerate(Bf):
            if ct[1]!=cb[1]: continue
            m,L=ptrace(D,['F']); R.setdefault((ct[0],cb[0],m),[]).append((0,i,d**L))
        return R
    lhs=trF(); eqs=[]
    if parallel:
        outs=[k+'o' for k in order]; ins=[k+'i' for k in order]
        B1=[(ct,cb,E) for ct in cobj for cb in cobj for E in enum(['P']+ins,ct,cb) if keep(E)]
        blocks.append(B1); lev=1
        for j,(ct,cb,E) in enumerate(B1): lhs.setdefault((ct[0],cb[0],E|ident(outs)),[]).append((lev,j,-1.0))
        eqs.append((lhs,{})); lhs={}
        for j,(ct,cb,E) in enumerate(B1):
            m,L=ptrace(E,ins); lhs.setdefault((ct[0],cb[0],m),[]).append((lev,j,d**L))
    else:
        for k in range(len(order),0,-1):
            labk=['P']+names[:2*k-1]
            Bk=[(ct,cb,E) for ct in cobj for cb in cobj for E in enum(labk,ct,cb) if keep(E)]
            blocks.append(Bk); lev=len(blocks)-1
            for j,(ct,cb,E) in enumerate(Bk): lhs.setdefault((ct[0],cb[0],E|ident([names[2*k-1]])),[]).append((lev,j,-1.0))
            eqs.append((lhs,{})); lhs={}
            for j,(ct,cb,E) in enumerate(Bk):
                m,L=ptrace(E,[names[2*k-2]]); lhs.setdefault((ct[0],cb[0],m),[]).append((lev,j,d**L))
    eqs.append((lhs,{(a,a,ident(['P'])):1.0 for a in (0,1)}))
    off=np.cumsum([0]+[len(b) for b in blocks]); NX=off[-1]
    x=cp.Variable(NX); c=x[:N]
    ri=[];ci=[];vv=[];bvec=[]; r=0
    for L,Rh in eqs:
        for key in set(L)|set(Rh):
            for (lev,j,cf) in L.get(key,[]): ri.append(r); ci.append(off[lev]+j); vv.append(cf)
            bvec.append(Rh.get(key,0.0)); r+=1
    Aeq=sp.csr_matrix((vv,(ri,ci)),shape=(r,NX))
    def ncup(D): return sum(1 for pp in D if len({e[0] for e in pp})==1)
    sc=np.concatenate([[float(d)**(-ncup(E)/2) for (_,_,E) in b] for b in blocks])
    Aeq=Aeq@sp.diags(sc)
    cm=np.asarray(abs(Aeq).max(axis=0).todense()).ravel(); cm[:N]=1; cm[cm==0]=1
    Aeq=Aeq@sp.diags(1/cm)
    # row-normalize
    rn=np.sqrt(np.asarray(Aeq.multiply(Aeq).sum(axis=1)).ravel()); rn[rn==0]=1
    Aeq=sp.diags(1/rn)@Aeq; bvec=np.array(bvec)/rn
    cons.append(Aeq@x==bvec)
    c=cp.multiply(sc[:N],x[:N])
    # positivity
    ixX,repX=cat_irreps(labels,'X',d); ixY,repY=cat_irreps(labels,'Y',d)
    gx=[ixX[(ct,cb,restrict(D,'X',ct,cb))] for ct,cb,D in Bf]
    gy=[ixY[(ct,cb,restrict(D,'Y',ct,cb))] for ct,cb,D in Bf]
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
    p.solve(solver=SOLVER,verbose=bool(os.environ.get("VERB")),**KW)
    if os.environ.get('DUMP'):
        import pickle; pickle.dump((Bf,x.value[:N].copy(),sc[:N].copy(),obj.copy()),open(os.environ['DUMP'],'wb'))
    return p.value,p.status,N

if __name__=="__main__":
    order=list(sys.argv[1].split(',')) if sys.argv[1]!='-' else []
    par=sys.argv[2]=='par'
    for d in [int(x) for x in sys.argv[3:]]:
        v,s,N=solve(d,order,par)
        pm=(d-1)*(d+2)/(4*(d+1)**2)
        print(f"WIT={os.environ.get('WIT','bar')} order={order} {'par' if par else 'seq'} d={d} N={N} norm={v/d:.8f} d*norm={v:.6f} target p-/2={pm:.6f} {s}",flush=True)
