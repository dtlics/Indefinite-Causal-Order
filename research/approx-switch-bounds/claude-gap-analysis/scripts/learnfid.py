# Optimal fidelity of learning an unknown U in U(d) from N uses:
# F = lambda_max(T)/d^2, T[lam,mu] = #(add box then remove box) paths, partitions of N with <= d rows.
import numpy as np, sys
from functools import lru_cache
def parts(n, maxpart=None, maxrows=99):
    if maxpart is None: maxpart=n
    if n==0: yield (); return
    if maxrows==0: return
    for p in range(min(n,maxpart),0,-1):
        for rest in parts(n-p,p,maxrows-1): yield (p,)+rest
def adds(l,d):
    l=list(l); out=[]
    for i in range(len(l)+1):
        if i==len(l):
            if len(l)<d: out.append(tuple(l+[1]))
        elif i==0 or l[i-1]>l[i]:
            m=l[:]; m[i]+=1; out.append(tuple(m))
    return out
def rems(l):
    l=list(l); out=[]
    for i in range(len(l)):
        if i==len(l)-1 or l[i]>l[i+1]:
            m=l[:]; m[i]-=1; out.append(tuple(x for x in m if x>0))
    return out
for d in [2,3,5]:
    for N in range(1,8):
        P=list(parts(N,maxrows=d)); idx={p:i for i,p in enumerate(P)}
        T=np.zeros((len(P),len(P)))
        for p in P:
            for nu in adds(p,d):
                for mu in rems(nu): T[idx[p],idx[mu]]+=1
        lam=max(np.linalg.eigvals(T).real)
        extra = f"  qubit cos^2(pi/(N+3))*4={4*np.cos(np.pi/(N+3))**2:.4f}" if d==2 else ""
        print(d,N,round(lam,4),"F=",round(lam/d**2,4),"(N+1)/d^2=",round((N+1)/d**2,4),extra)
