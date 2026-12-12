# Exact symmetry-reduced SDP: min over q-call combs of f = E_W <J_{T_W}, J_{Lambda_W}>/d^2
# using calls to Psi_{W,+}. Twirl over W -> XWY reduces combs to walled Brauer algebra B_{1,q}
# on input-type strands (P, A1i..Aqi) and on output-type strands (F, A1o..Aqo); Omega -> Omega_I.
import numpy as np, itertools, sys, cvxpy as cp, os
SOLVER=os.environ.get('SOLVER','CLARABEL')
SOLVER_KW=dict(eps=1e-10,max_iters=2000000) if SOLVER=='SCS' else dict(tol_gap_abs=1e-11,tol_gap_rel=1e-11,tol_feas=1e-11,max_iter=400)
from functools import lru_cache
# diagram on n strands: tuple m of length 2n, nodes 0..n-1 top(out), n..2n-1 bottom(in); m[i]=partner
def perm_diag(sigma):  # t_{sigma(j)} -- b_j
    n=len(sigma); m=[0]*(2*n)
    for j in range(n): m[sigma[j]]=n+j; m[n+j]=sigma[j]
    return tuple(m)
def ptrans(m,js):
    n=len(m)//2; sw=lambda x: (x+n if x<n else x-n) if (x%n) in js else x
    out=[0]*(2*n)
    for i in range(2*n): out[sw(i)]=sw(m[i])
    return tuple(out)
def flip(m):
    n=len(m)//2; sw=lambda x: x+n if x<n else x-n
    out=[0]*(2*n)
    for i in range(2*n): out[sw(i)]=sw(m[i])
    return tuple(out)
def compose(A,B):
    """A*B (B first). returns (diagram, loops)"""
    n=len(A)//2
    # nodes: ('T',j) final top = A top; ('M',j) middle; ('B',j) final bottom = B bottom
    def adjA(x):  # x in A-node space: top j -> ('T',j), bottom j -> ('M',j)
        return ('T',x) if x<n else ('M',x-n)
    def adjB(x):
        return ('M',x) if x<n else ('B',x-n)
    nbrA={}; nbrB={}
    for i in range(2*n): nbrA[adjA(i)]=adjA(A[i]); nbrB[adjB(i)]=adjB(B[i])
    res=[None]*(2*n); seenM=set()
    def idx(node): return node[1] if node[0]=='T' else n+node[1]
    for start in [('T',j) for j in range(n)]+[('B',j) for j in range(n)]:
        if res[idx(start)] is not None: continue
        cur=start; useA = start[0]=='T'
        while True:
            nxt = nbrA[cur] if useA else nbrB[cur]
            if nxt[0]=='M': seenM.add(nxt[1]); cur=nxt; useA=not useA; continue
            res[idx(start)]=idx(nxt); res[idx(nxt)]=idx(start); break
    loops=0; rem=set(range(n))-seenM
    while rem:
        j=rem.pop(); cur=('M',j); useA=True
        while True:
            nxt=nbrA[cur] if useA else nbrB[cur]
            useA=not useA
            if nxt==('M',j) : break
            rem.discard(nxt[1]); cur=nxt
        loops+=1
    return tuple(res),loops
def ptrace(m,j):
    """trace strand j: glue top j to bottom j. returns (diagram on n-1 strands, loops)"""
    n=len(m)//2; t=j; b=n+j
    # walk
    nb=dict(enumerate(m))
    def other(x): return b if x==t else t
    loops=0; res={}
    if m[t]==b: loops=1
    else:
        # path: a -- t ...(glue) b -- c  => a--c
        a=m[t]; c=m[b]
        nb[a]=c; nb[c]=a
    keep=[i for i in range(2*n) if i not in (t,b)]
    newidx={}
    for i in keep:
        s=i if i<n else i-n
        s2=s if s<j else s-1
        newidx[i]= s2 if i<n else (n-1)+s2
    out=[0]*(2*(n-1))
    for i in keep: out[newidx[i]]=newidx[nb[i]]
    return tuple(out),loops
def tensor(A,B):
    na=len(A)//2; nb=len(B)//2; n=na+nb
    def mapA(x): return x if x<na else n+(x-na)
    def mapB(x): return na+x if x<nb else n+na+(x-nb)
    out=[0]*(2*n)
    for i in range(2*na): out[mapA(i)]=mapA(A[i])
    for i in range(2*nb): out[mapB(i)]=mapB(B[i])
    return tuple(out)
def trace(A):
    n=len(A)//2; loops=0; m=A
    for j in range(n-1,-1,-1):
        m,l=ptrace(m,j); loops+=l
    return loops
def basis(n):  # B_{1,n-1}: strand 0 unbarred, 1..n-1 barred
    return [ptrans(perm_diag(s),set(range(1,n))) for s in itertools.permutations(range(n))]
def permbasis(n): return [perm_diag(s) for s in itertools.permutations(range(n))]

def irreps(B,d):
    N=len(B); ix={b:i for i,b in enumerate(B)}
    L=np.zeros((N,N,N)); R=np.zeros((N,N,N))
    for g in range(N):
        for j in range(N):
            m,l=compose(B[g],B[j]); L[g][ix[m],j]+=d**l
            m,l=compose(B[j],B[g]); R[g][ix[m],j]+=d**l
    G=np.array([[d**trace(compose(flip(B[i]),B[j])[0])*d**compose(flip(B[i]),B[j])[1] for j in range(N)] for i in range(N)],float)
    w,V=np.linalg.eigh(G); assert w.min()>1e-9, w.min()
    Gh=V@np.diag(np.sqrt(w))@V.T; Ghi=V@np.diag(1/np.sqrt(w))@V.T
    M=[Gh@L[g]@Ghi for g in range(N)]; Rm=[Gh@R[g]@Ghi for g in range(N)]
    rng=np.random.default_rng(0); c=rng.normal(size=N)
    b=sum(c[g]*(Rm[g]+Rm[g].T) for g in range(N))
    for g in range(N): assert np.allclose(M[flip(B[g]) and ix[flip(B[g])]],M[g].T,atol=1e-8)
    e,U=np.linalg.eigh(b)
    groups=[]; cur=[0]
    for k in range(1,N):
        if abs(e[k]-e[k-1])<1e-7: cur.append(k)
        else: groups.append(cur); cur=[k]
    groups.append(cur)
    reps=[]; chars=[]
    cr=rng.normal(size=N)
    for gr in groups:
        Q=U[:,gr]; mats=[Q.T@M[g]@Q for g in range(N)]
        ch=np.array([np.trace(x) for x in mats])
        if any(np.allclose(ch,c2,atol=1e-6) for c2 in chars): continue
        chars.append(ch); reps.append(mats)
    assert sum(len(r[0])**2 for r in reps)==N, [len(r[0]) for r in reps]
    return reps

def solve(d,q,verbose=False,parallel=False):
    n=q+1
    Bin=basis(n); Bout=basis(n)
    N=len(Bin)
    c=cp.Variable(N*N)  # C = sum c[i*N+j] Bin[i] (x) Bout[j]
    # objective: Tr[(g x h) Omega_I], Omega_I = F_{P,F} (x) prod_k (I+F)_{Aki,Ako}/(d+1)
    # combined strand order: in 0..q, out q+1..2q+1
    obj=np.zeros(N*N)
    ident=lambda k: perm_diag(tuple(range(k)))
    for i,g in enumerate(Bin):
        for j,h in enumerate(Bout):
            gh=tensor(g,h); tot=0.0
            for bits in itertools.product([0,1],repeat=q):
                sig=list(range(2*n)); sig[0],sig[n]=n,0
                for k,bt in enumerate(bits):
                    if bt: sig[1+k],sig[n+1+k]=n+1+k,1+k
                Om=perm_diag(tuple(sig))
                m,l=compose(gh,Om); tot+=d**(l+trace(m))
            obj[i*N+j]=tot/(d+1)**q
    cons=[]
    def lin_eq(lhs, rhs):
        keys=sorted(set(lhs)|set(rhs))
        cons.append(cp.hstack([lhs.get(k,0)-rhs.get(k,0)+0*c[0] for k in keys])==0)
    def add(D,k,v):
        D[k]=D[k]+v if k in D else v
    if parallel:
        # Tr_F C = C1 (x) I_{A1o..Aqo};  Tr_{A1i..Aqi} C1 = I_P
        lhs={}
        for i,g in enumerate(Bin):
            for j,h in enumerate(Bout):
                m,l=ptrace(h,0)
                # must be identity on all remaining out strands: keep as key
                add(lhs,(g,m),(d**l)*c[i*N+j])
        c1=cp.Variable(N); rhs={}
        for i,g in enumerate(Bin): add(rhs,(g,ident(q)),c1[i])
        lin_eq(lhs,rhs)
        lhs={}
        for i,g in enumerate(Bin):
            m=g; L=0
            for k in range(q,0,-1):
                m,l=ptrace(m,k); L+=l
            add(lhs,m,(d**L)*c1[i])
        lin_eq(lhs,{ident(1):1.0})
    else:
        # Level q: Tr_F C = C_q (x) I_{Aqo}
        # represent general element as dict key->(expr) ; build via coefficient matrices
        def lin_eq(lhs, rhs):  # dicts key->affine expr
            keys=sorted(set(lhs)|set(rhs))
            cons.append(cp.hstack([lhs.get(k,0)-rhs.get(k,0)+0*c[0] for k in keys])==0)
        def add(D,k,v):
            D[k]=D[k]+v if k in D else v
        # Tr_F C
        lhs={}
        for i,g in enumerate(Bin):
            for j,h in enumerate(Bout):
                m,l=ptrace(h,0); add(lhs,(g,m),(d**l)*c[i*N+j])
        prev_in=Bin; 
        # C_q: in-group n strands (B_{1,q}), out perms on q-1 bars
        lvl_out=q-1
        Pout=permbasis(lvl_out) if lvl_out>0 else [tuple()]
        cq=cp.Variable(len(prev_in)*len(Pout))
        rhs={}
        for i,g in enumerate(prev_in):
            for j,h in enumerate(Pout):
                hh=tensor(h,ident(1)) if lvl_out>0 else ident(1)
                add(rhs,(g,hh),cq[i*len(Pout)+j])
        lin_eq(lhs,rhs)
        cur_var=cq; cur_in=prev_in; cur_out=Pout; k=q
        while k>=1:
            # Tr_{Aki} (in strand k) of C_k = C_{k-1} (x) I_{A(k-1)o}
            lhs={}
            for i,g in enumerate(cur_in):
                for j,h in enumerate(cur_out):
                    m,l=ptrace(g,k); add(lhs,(m,h),(d**l)*cur_var[i*len(cur_out)+j])
            if k==1:
                # Tr_{A1i} C_1 = I_P
                rhs={(ident(1),tuple()):1.0}
                lin_eq(lhs,rhs); break
            new_in=basis(k); lo=k-2
            new_out=permbasis(lo) if lo>0 else [tuple()]
            v=cp.Variable(len(new_in)*len(new_out)); rhs={}
            for i,g in enumerate(new_in):
                for j,h in enumerate(new_out):
                    hh=tensor(h,ident(1)) if lo>0 else ident(1)
                    add(rhs,(g,hh),v[i*len(new_out)+j])
            lin_eq(lhs,rhs)
            cur_var=v; cur_in=new_in; cur_out=new_out; k-=1
    # positivity (vectorized)
    reps=irreps(Bin,d)
    for ra in reps:
        Ra=np.array(ra)  # N x da x da
        for rb in reps:
            Rb=np.array(rb); da=Ra.shape[1]; db=Rb.shape[1]
            K=np.einsum('iab,jcd->acbdij',Ra,Rb).reshape(da*db*da*db, N*N)
            blk=cp.reshape(K@c,(da*db,da*db),order='C')
            cons.append((blk+blk.T)/2>>0)
    p=cp.Problem(cp.Minimize(obj@c/d**2),cons)
    p.solve(solver=SOLVER, **SOLVER_KW)
    return p.value, p.status+(' dual=%s'%getattr(p.solver_stats,'extra_stats',None) if False else '')
if __name__=="__main__":
    q=int(sys.argv[1]); par=sys.argv[2]=='par'
    for d in [int(x) for x in sys.argv[3:]]:
        v,s=solve(d,q,parallel=par)
        print(f"q={q} d={d} f_min={v:.8f} d^3*(1/d^2-f)={d**3*(1/d**2-v):.6f} a={(1+d*v)/2:.6f} {s}",flush=True)
