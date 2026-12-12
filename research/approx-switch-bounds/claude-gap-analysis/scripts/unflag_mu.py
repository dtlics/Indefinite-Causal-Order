# mu_unflag(r,q) of the unflagged split-and-relabel polar simulator (branch proofs/04 Thm 7.2):
# mu = (r^{-2q}/q) * sum_{lam |- n, <=r rows} (f^lam/n!) |prod_cells (r+content)| * ||G_lam||_1,
# G_lam = sum_{a,a'} |a><a'| (x) rho_lam(pi_{a a'}),  n = 2q-1.
import numpy as np, sys, math, itertools
from functools import lru_cache
def parts(n, maxpart=None):
    if maxpart is None: maxpart=n
    if n==0: yield (); return
    for p in range(min(n,maxpart),0,-1):
        for rest in parts(n-p,p): yield (p,)+rest
def syt(lam):
    # standard Young tableaux as tuple of (row,col) for entries 1..n
    n=sum(lam); res=[]
    def rec(shape, k, acc):
        if k==0: res.append(tuple(reversed(acc))); return
        # remove a corner containing k
        for i in range(len(shape)):
            if shape[i]>0 and (i==len(shape)-1 or shape[i+1]<shape[i]):
                s=list(shape); s[i]-=1
                rec(tuple(s), k-1, acc+[(i,shape[i]-1)])
    rec(tuple(lam), n, [])
    return res
def young_orth(lam):
    T=syt(lam); idx={t:i for i,t in enumerate(T)}; f=len(T); n=sum(lam)
    gens=[]
    for k in range(n-1):  # transposition (k,k+1), entries k+1,k+2 (1-based) -> positions k,k+1 in tuple
        M=np.zeros((f,f))
        for t,i in idx.items():
            (r1,c1),(r2,c2)=t[k],t[k+1]
            ax=(c2-r2)-(c1-r1)  # content(k+2)-content(k+1)
            M[i,i]=1.0/ax
            if abs(ax)>1:
                t2=list(t); t2[k],t2[k+1]=t2[k+1],t2[k]; j=idx[tuple(t2)]
                M[i,j]=math.sqrt(1-1.0/ax**2)
        gens.append(M)
    return f,gens
def perm_matrix(perm, f, gens):
    # perm: list l->perm[l]; decompose into adjacent transpositions via bubble sort
    p=list(perm); M=np.eye(f); n=len(p)
    # find word: we want rho(perm). Use: sort p by adjacent swaps; perm = s_{i1}...s_{ik} (as composition)
    word=[]
    arr=p[:]
    for i in range(n):
        for j in range(n-1-i):
            if arr[j]>arr[j+1]:
                arr[j],arr[j+1]=arr[j+1],arr[j]; word.append(j)
    for j in reversed(word): M=gens[j]@M
    return M
def pi_aa(q,a,ap):
    n=2*q-1; pi=[0]*n
    for l in range(n):
        if l<q:
            if l<a: pi[l]=l
            elif l>a: pi[l]=l-1
            else: pi[l]=(q-1)+ap
        else:
            k=l-q if (l-q)<ap else l-q+1
            pi[l]=(q-1)+k
    return pi
def contents_prod(lam,r):
    p=1
    for i,row in enumerate(lam):
        for j in range(row): p*= (r+j-i)
    return p
def compute(q, rs, transpose=False):
    n=2*q-1; out={r:0.0 for r in rs}; cq=0.0
    for lam in parts(n):
        f,gens=young_orth(lam)
        G=np.zeros((q*f,q*f))
        for a in range(q):
            for ap in range(q):
                P=perm_matrix(pi_aa(q,a,ap),f,gens)
                if transpose: P=P.T
                G[a*f:(a+1)*f, ap*f:(ap+1)*f]=P
        tn=np.linalg.svd(G,compute_uv=False).sum()
        w=f/math.factorial(n)*tn
        cq+=w/q
        for r in rs:
            z=contents_prod(lam,r)
            if z!=0: out[r]+= (r**(-2*q))/q*w*abs(z)
    return cq,out
if __name__=="__main__":
    qmax=int(sys.argv[1]); tr=len(sys.argv)>2
    for q in range(int(sys.argv[3]) if len(sys.argv)>3 else 1,qmax+1):
        cq,out=compute(q,[2,3,4,5,6,8,10,16],transpose=tr)
        print(q,"c_q=%.4f"%cq," ".join("r%d:%.4f"%(r,v) for r,v in out.items()),flush=True)
