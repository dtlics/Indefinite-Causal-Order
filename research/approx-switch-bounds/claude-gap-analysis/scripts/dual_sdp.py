# Dual of the 2-object (DIAGOBJ) switch-witness SDP, in the typed diagram basis, to read off certificates.
# primal: max Tr[O J] over J=[[J0,J01],[J10,J1]] >= 0 (commutant), J_c combs of the given order.
# dual:   min sum_c Tr z^c_0  s.t.  Y = sum_c I_F (x) Z^c_q - twirl(O) >= 0,
#         Tr_{last in} Z^c_k = I_{last out} (x) Z^c_{k-1}, ... , Tr_{first out} Z^c_1 = I... (tester chain)
import os, sys, pickle, numpy as np, cvxpy as cp, scipy.sparse as sp
os.environ['DIAGOBJ']='1'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sw_sdp3 as S

def run(d,order):
    labels=['P']+S.callnames(order)+['F']; names=S.callnames(order)
    OB=[(0,0),(1,1)]
    Bf=[(ct,cb,D) for ct in OB for cb in OB for D in S.enum(labels,ct,cb)]
    N=len(Bf); ix={b:i for i,b in enumerate(Bf)}
    # objective vector exactly as sw_sdp3 (WIT=bar)
    out=[(0.5,S.ident(['P','F'])),(-0.5,frozenset([frozenset((('t','P'),('b','F'))),frozenset((('t','F'),('b','P')))]))]
    for k in order:
        new=[]
        for w,E in out:
            new.append((w/(d+1),E|S.ident([k+'i',k+'o'])))
            new.append((w/(d+1),E|frozenset([frozenset((('t',k+'i'),('b',k+'o'))),frozenset((('t',k+'o'),('b',k+'i')))])))
        out=new
    obj=np.zeros(N)
    for i,(ct,cb,D) in enumerate(Bf):
        if ct==cb: continue
        tot=0.0
        for w,E in out:
            m,L=S.compose(D,E,labels); tot+=w*d**(L+S.trace_loops(m,labels))
        obj[i]=-0.25*tot
    # Gram G_ij = Tr[D_i D_j] (operator product then trace) within compatible objects
    G=np.zeros((N,N))
    for i,(a0,a1,Da) in enumerate(Bf):
        for j,(b0,b1,Db) in enumerate(Bf):
            if a1!=b0 or b1!=a0: continue
            m,L=S.compose(Da,Db,labels); G[i,j]=d**(L+S.trace_loops(m,labels))
    o=np.linalg.solve(G,obj)       # twirl(O) = sum o_i D_i, so Tr[J O]=x.G.o = x.obj
    # tester chain variables per object c: levels k=q..1 on labels P,names[:2k] (no F), then z0 on P
    q=len(order); lev={}
    for c in (0,1):
        oc=(c,c)
        for k in range(q,0,-1):
            labk=['P']+names[:2*k]
            lev[(c,k)]=[E for E in S.enum(labk,oc,oc)]
        lev[(c,0)]=[E for E in S.enum(['P'],oc,oc)]
    keys=list(lev); off={}; n=0
    for kk in keys: off[kk]=n; n+=len(lev[kk])
    z0=cp.Variable(n)
    ncup=lambda D: sum(1 for pp in D if len({e[0] for e in pp})==1)
    scl=np.concatenate([[float(d)**(-ncup(E)/2) for E in lev[kk]] for kk in keys])
    z=cp.multiply(scl,z0)
    rows={}  # equality constraints as dict key->list(var idx, coef)
    eqs=[]
    def add(eq,key,vi,cf): eq.setdefault(key,[]).append((vi,cf))
    for c in (0,1):
        oc=(c,c)
        for k in range(q,0,-1):
            eq={}
            # Tr_{names[2k-1]} Z_k  (last comb input of level k = call k output 'ko')
            for j,E in enumerate(lev[(c,k)]):
                m,L=S.ptrace(E,[names[2*k-1]]); add(eq,m,off[(c,k)]+j,d**L)
            # = I_{names[2k-2]} (x) Z_{k-1}
            for j,E in enumerate(lev[(c,k-1)]):
                add(eq,E|S.ident([names[2*k-2]]),off[(c,k-1)]+j,-1.0)
            eqs.append(eq)
    ri=[];ci=[];vv=[];r=0
    for eq in eqs:
        for key,lst in eq.items():
            for vi,cf in lst: ri.append(r); ci.append(vi); vv.append(cf)
            r+=1
    Aeq=sp.csr_matrix((vv,(ri,ci)),shape=(r,n))@sp.diags(scl)
    rn=np.sqrt(np.asarray(Aeq.multiply(Aeq).sum(axis=1)).ravel()); rn[rn==0]=1
    Aeq=sp.diags(1/rn)@Aeq
    cons=[Aeq@z0==0]
    if os.environ.get('ANSATZ'):
        allowed=[set(a.split(';')) for a in os.environ['ANSATZ'].split('|')]   # per object c: set of diagram strings
        def fmt(D):
            out=[]
            for pp in D:
                a,b=sorted(pp); out.append(f"{a[0]}{a[1]}-{b[0]}{b[1]}")
            return ' '.join(sorted(out))
        for c in (0,1):
            for j,E in enumerate(lev[(c,q)]):
                if fmt(E) not in allowed[c]: cons.append(z0[off[(c,q)]+j]==0)
    # Y coefficients in Bf basis: Y = sum_c Z^c_q (x) I_F - twirl(O)
    M=np.zeros((N,n))
    for c in (0,1):
        oc=(c,c)
        for j,E in enumerate(lev[(c,q)]):
            M[ix[(oc,oc,E|S.ident(['F']))],off[(c,q)]+j]+=1.0
    scB=np.array([float(d)**(-sum(1 for pp in D if len({e[0] for e in pp})==1)/2) for _,_,D in Bf])
    yvec=cp.multiply(1/scB,M@z) - o/scB
    print('max|o_hat|',np.abs(o/scB).max(),'min nonzero',np.abs(o/scB)[np.abs(o)>0].min(),flush=True)
    ixX,repX=S.cat_irreps(labels,'X',d,objs=OB); ixY,repY=S.cat_irreps(labels,'Y',d,objs=OB)
    gx=[ixX[(ct,cb,S.restrict(D,'X',ct,cb))] for ct,cb,D in Bf]
    gy=[ixY[(ct,cb,S.restrict(D,'Y',ct,cb))] for ct,cb,D in Bf]
    for rx in repX:
        A=rx[gx]
        for ry in repY:
            Bm=ry[gy]; da=A.shape[1]; db=Bm.shape[1]
            K=np.einsum('nab,ncd->acbdn',A,Bm).reshape(da*db*da*db,N)
            if np.abs(K).max()<1e-12: continue
            K=K*scB[None,:]; s=np.abs(K).max(); K=K/s
            blk=cp.reshape(K@yvec,(da*db,da*db),order='C')
            cons.append((blk+blk.T)/2>>0)
    # objective: sum_c Tr z^c_0 ; z^c_0 = coef * ident(P), Tr = d
    objv=sum(z[off[(c,0)]]*d for c in (0,1))
    if os.environ.get('SPARSE'):
        tgt=float(os.environ['SPARSE'])
        cons.append(objv<=tgt)
        lq=np.concatenate([np.arange(off[(c,q)],off[(c,q)]+len(lev[(c,q)])) for c in (0,1)])
        wts=np.array([float(d)**(-sum(1 for pp in E if len({e[0] for e in pp})==1)/2) for kk in [(0,q),(1,q)] for E in lev[kk]])
        objv2=cp.norm1(cp.multiply(1/wts, cp.multiply(scl[lq],z0[lq])))
        p=cp.Problem(cp.Minimize(objv2),cons); p.solve(solver='CLARABEL',tol_gap_abs=1e-9,tol_gap_rel=1e-9,tol_feas=1e-9,max_iter=400)
        print('sparse objective',p.value,p.status,'dual value',objv.value,flush=True)
    else:
      p=cp.Problem(cp.Minimize(objv),cons); p.solve(solver='CLARABEL',tol_gap_abs=1e-10,tol_gap_rel=1e-10,tol_feas=1e-10,max_iter=400)
    zv=scl*z0.value
    res={kk:(lev[kk],zv[off[kk]:off[kk]+len(lev[kk])]) for kk in keys}
    return (objv.value if os.environ.get('SPARSE') else p.value),p.status,res

if __name__=="__main__":
    order=sys.argv[1].split(',')
    allres={}
    for d in map(int,sys.argv[2:]):
        v,st,res=run(d,order); allres[d]=(v,res)
        print(f"order={order} d={d} dual h={v:.6f} {st}",flush=True)
        for c in (0,1):
            print(f"  z^{c}_0 = {res[(c,0)][1]}")
    pickle.dump(allres,open(os.environ.get("PKL",f"/tmp/dual_{'_'.join(order)}.pkl"),"wb"))
