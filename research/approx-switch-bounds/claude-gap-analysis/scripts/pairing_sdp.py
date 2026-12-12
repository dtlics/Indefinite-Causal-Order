"""Pairing ansatz (section 10.7) as an exact SDP. Omega^+Omega depends on L only
through G = L^+L (16x16 PSD), linearly. For fixed s, 'Omega is an isometry for all
unitaries' is a linear constraint on G; we impose it on random unitary samples and
minimize the worst residual."""
import numpy as np, cvxpy as cp, sys
from scipy.stats import unitary_group
rng = np.random.default_rng(0)
NS = int(sys.argv[1]) if len(sys.argv)>1 else 80
samp = [[unitary_group.rvs(2, random_state=int(rng.integers(1e9))) for _ in range(4)] for _ in range(NS)]
v = lambda P,Q: np.kron(P,Q).reshape(-1)
def Atens(s, X,Y,Z,T):
    terms0 = [(1, Z@Y, v(X,T)), (1, X@T, v(Z,Y)), (-1, X@Y, v(Z,T))]
    terms1 = [(s, T@Z, v(X,Y)), (1-s, T@X, v(Z,Y)), (1-s, Y@Z, v(X,T)), (s-1, Y@X, v(Z,T))]
    A = np.zeros((2,2,2,16), complex)   # c, tau, j, mu
    for c, terms in enumerate([terms0, terms1]):
        for coef, O, vv in terms: A[c] += coef*np.einsum('tj,m->tjm', O, vv)/np.sqrt(2)
    return A
def solve(s):
    G = cp.Variable((16,16), hermitian=True); r = cp.Variable(); cons = [G >> 0]
    for smp in samp:
        A = Atens(s, *smp)
        Bm = np.einsum('ctjm,ctkn->jkmn', A.conj(), A).reshape(4, 256)   # (j,j') x (mu,mu')
        expr = Bm @ cp.vec(G, order='C')   # index mu*16+mu' -> G[mu,mu']
        cons += [cp.abs(expr - np.eye(2).reshape(-1)) <= r]
    cp.Problem(cp.Minimize(r), cons).solve(solver='CLARABEL')
    return r.value, G.value
for s in [complex(x) for x in (sys.argv[2].split(',') if len(sys.argv)>2 else ['0','0.5','1'])]:
    r, G = solve(s); print('s', s, 'worst residual', r, 'rank', np.sum(np.linalg.eigvalsh(G)>1e-6) if G is not None else None, flush=True)

def check(s, G, n=200, seed=7):
    rr = np.random.default_rng(seed); worst = 0
    w = np.linalg.eigvalsh((G+G.conj().T)/2)
    for _ in range(n):
        smp = [unitary_group.rvs(2, random_state=int(rr.integers(1e9))) for _ in range(4)]
        A = Atens(s, *smp); Bm = np.einsum('ctjm,ctkn->jkmn', A.conj(), A).reshape(4,256)
        worst = max(worst, np.max(np.abs(Bm @ G.reshape(-1) - np.eye(2).reshape(-1))))
    return worst, w.min()
