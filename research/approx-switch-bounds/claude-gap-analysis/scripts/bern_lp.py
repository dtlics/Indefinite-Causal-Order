# 1D r-model LP with physical (bounded) pattern coefficients:
# min_beta max_x |x - sum_{k>=2} B_{N,k}(x) beta_k|, |beta_k|<=1, beta_0=beta_1=0
import numpy as np, cvxpy as cp, sys
from scipy.stats import binom
for N in [2,3,4,6,8,12,16,24,32]:
    xs=np.linspace(0,1,2001)
    Bm=np.array([binom.pmf(k,N,xs) for k in range(N+1)]).T
    b=cp.Variable(N+1); t=cp.Variable()
    cons=[b[0]==0,b[1]==0,cp.abs(b)<=1, cp.abs(xs-Bm@b)<=t]
    cp.Problem(cp.Minimize(t),cons).solve()
    print(N, round(float(t.value),6), round(float(t.value)*N,4), round(float(t.value)*N*N,4))
