import numpy as np, cvxpy as cp
from scipy.stats import binom
for N in [32,64,128,256]:
    xs=np.unique(np.concatenate([np.linspace(0,1,4001),np.geomspace(1e-6,0.2,3000)]))
    Bm=np.array([binom.pmf(k,N,xs) for k in range(N+1)]).T
    b=cp.Variable(N+1); t=cp.Variable()
    cp.Problem(cp.Minimize(t),[b[0]==0,b[1]==0,cp.abs(b)<=1,cp.abs(xs-Bm@b)<=t]).solve(solver="CLARABEL")
    tv=float(t.value); print(N, tv, tv*N, tv*N*np.log(N), tv*N**1.5, flush=True)
