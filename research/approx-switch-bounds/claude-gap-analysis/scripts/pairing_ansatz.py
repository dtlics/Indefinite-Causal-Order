"""Test the 'pairing' ansatz for an axis-exact comb (section 10.7).
Omega = (|0>G0 + |1>G1)/sqrt2, slots X=store a, Y=store b, Z=fresh A, T=fresh B.
G0 (B-first component; fresh T may not precede fresh Z on the target):
   Z Y n(X,T) + X T n(Z,Y) - X Y n(Z,T)
G1 (A-first): s T Z n(X,Y) + (1-s)[T X n(Z,Y) + Y Z n(X,T)] + (s-1) Y X n(Z,T)
with n(P,Q) = L vec(P (x) Q) bilinear. Search for L, s making Omega an isometry
for all unitaries. Loss = mean ||Omega^+ Omega - I||_F^2 over random unitaries."""
import numpy as np, sys
from scipy.optimize import minimize
from scipy.stats import unitary_group
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
k = int(sys.argv[2]) if len(sys.argv)>2 else 16
NS = 60
samp = [[unitary_group.rvs(2, random_state=int(rng.integers(1e9))) for _ in range(4)] for _ in range(NS)]
def unpack(p):
    L = (p[:16*k] + 1j*p[16*k:32*k]).reshape(k,16); s = p[-2] + 1j*p[-1]; return L, s
def n(L, P, Q): return L @ np.kron(P, Q).reshape(-1)
def omega(L, s, X, Y, Z, T):
    t = lambda O, v: np.kron(O, v[:,None])        # target op (x) env vector: (2k x 2)
    G0 = t(Z@Y, n(L,X,T)) + t(X@T, n(L,Z,Y)) - t(X@Y, n(L,Z,T))
    G1 = s*t(T@Z, n(L,X,Y)) + (1-s)*(t(T@X, n(L,Z,Y)) + t(Y@Z, n(L,X,T))) + (s-1)*t(Y@X, n(L,Z,T))
    return np.vstack([G0, G1])/np.sqrt(2)
def loss(p):
    L, s = unpack(p); tot = 0
    for X,Y,Z,T in samp:
        O = omega(L, s, X, Y, Z, T); D = O.conj().T@O - np.eye(2); tot += np.real(np.sum(np.abs(D)**2))
    return tot/NS
best = None
for trial in range(4):
    p0 = rng.normal(size=32*k+2)*0.3
    r = minimize(loss, p0, method='L-BFGS-B', options={'maxiter':3000})
    print('trial', trial, 'loss', r.fun, flush=True)
    if best is None or r.fun < best.fun: best = r
print('best', best.fun)
