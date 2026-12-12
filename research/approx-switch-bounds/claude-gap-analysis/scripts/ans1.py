# Single-comb dual with a tester ansatz: min a+sum b_j s.t. a*N + sum_j b_j*L_j >= Qt  (Qt = d^{q+1} Obar01 Obar10)
# N = identity/d^{q+1}; L_j = cup(x_j,y_j) (x) I / d^{q+1}  (loop: tester sends half of Phi into x_j, projects y_j onto it)
# Usage: LOOPS="A1i:B1o;A2i:B1o" python3 ans1.py ORDER d...
import os, sys, numpy as np, cvxpy as cp
os.environ.setdefault('DIAGOBJ','1')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sw_sdp3 as S, cs2
def Qt(order,d):
    labels=['P']+S.callnames(order)+['F']
    OB=[(0,0),(1,1)]
    B2=[(ct,cb,D) for ct in OB for cb in OB for D in S.enum(labels,ct,cb)]
    T=cs2.terms(order,d); ob=np.zeros(len(B2))
    for i,(ct,cb,D) in enumerate(B2):
        if ct==cb: continue
        tot=0.0
        for w,E in T:
            m,L=S.compose(D,E,labels); tot+=w*d**(L+S.trace_loops(m,labels))
        ob[i]=-0.25*tot
    G=np.zeros((len(B2),)*2)
    for i,(a0,a1,Da) in enumerate(B2):
        for j,(b0,b1,Db) in enumerate(B2):
            if a1!=b0 or b1!=a0: continue
            m,L=S.compose(Da,Db,labels); G[i,j]=d**(L+S.trace_loops(m,labels))
    o=np.linalg.solve(G,ob)
    Pm={}
    for i,(a0,a1,Da) in enumerate(B2):
      if (a0,a1)!=((0,0),(1,1)) or o[i]==0: continue
      for j,(b0,b1,Db) in enumerate(B2):
        if (b0,b1)!=((1,1),(0,0)) or o[j]==0: continue
        m,L=S.compose(Da,Db,labels); Pm[m]=Pm.get(m,0.0)+o[i]*o[j]*d**L
    q=len(order)
    return labels,{m:c*d**(q+1) for m,c in Pm.items()}
def cupdiag(labels,x,y):
    D=set(S.ident([l for l in labels if l not in (x,y)]))
    D.add(frozenset((('t',x),('t',y)))); D.add(frozenset((('b',x),('b',y))))
    return frozenset(D)
def run(order,d,loops):
    labels,Q=Qt(order,d); q=len(order); obj0=(0,0)
    Bf=[D for D in S.enum(labels,obj0,obj0)]; idx={D:i for i,D in enumerate(Bf)}; N=len(Bf)
    qv=np.zeros(N)
    for m,c in Q.items(): qv[idx[m]]+=c
    comps=[S.ident(labels)]+[cupdiag(labels,x,y) for x,y in loops]
    cv=[]
    for D in comps:
        v=np.zeros(N); v[idx[D]]=d**(-(q+1)); cv.append(v)
    w=cp.Variable(len(comps),nonneg=True)
    M=sum(w[i]*cv[i] for i in range(len(comps)))-qv
    ixX,repX=S.cat_irreps(labels,'X',d,objs=[obj0]); ixY,repY=S.cat_irreps(labels,'Y',d,objs=[obj0])
    gx=[ixX[(obj0,obj0,S.restrict(D,'X',obj0,obj0))] for D in Bf]
    gy=[ixY[(obj0,obj0,S.restrict(D,'Y',obj0,obj0))] for D in Bf]
    cons=[]
    for rx in repX:
        A=rx[gx]
        for ry in repY:
            Bm=ry[gy]; da=A.shape[1]; db=Bm.shape[1]
            K=np.einsum('nab,ncd->acbdn',A,Bm).reshape(da*db*da*db,N)
            if np.abs(K).max()<1e-12: continue
            K=K/np.abs(K).max()
            blk=cp.reshape(K@M,(da*db,da*db),order='C')
            cons.append((blk+blk.T)/2>>0)
    cost=np.array([1.0]+[float(d)**(-1) for _ in loops])
    p=cp.Problem(cp.Minimize(cost@w),cons); p.solve(solver='CLARABEL')
    return p.value,w.value,p.status
if __name__=="__main__":
    order=sys.argv[1].split(',')
    loops=[tuple(s.split(':')) for s in os.environ.get('LOOPS','').split(';') if s]
    for d in map(int,sys.argv[2:]):
        v,w,st=run(order,d,loops)
        print(f"order={order} d={d} loops={loops} vP_ans={v:.6f} hbound={2*np.sqrt(v):.6f} w={np.round(w,6)} {st}",flush=True)
