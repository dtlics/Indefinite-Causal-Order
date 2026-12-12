"""Corner SDP for GENERAL qubit channel families (sparse link maps), fixed-order schedule.
Family 'd2'  : A = X-Schur(c), B = Z-Schur(c), c in {1, 1-lam, e^{+-i lam}, (1-lam)e^{i lam}}  (validation)
Family 'ad'  : A = X-rotation(phi) o amplitude-damping toward |+> (rate g); B = same with Z / |0>.
               points (phi,g) in {(0,0),(lam,0),(-lam,0),(0,lam),(lam,lam)}
Family 'adm' : like 'ad' but damping toward |->/|1> for the mixed point (sign test).
Usage: gen_corner.py FAMILY SCHED lam [lam ...]
"""
import numpy as np, cvxpy as cp, scipy.sparse as sp, sys, json, time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from comb_sdp import choi, switch_choi, xschur, zschur, I2, X, Z

Hd = np.array([[1, 1], [1, -1]]) / np.sqrt(2)

def ad_kraus(g, phi, basis):     # damping toward first basis vector, then rotation about the basis axis
    K0 = np.array([[1, 0], [0, np.sqrt(1 - g)]]); K1 = np.array([[0, np.sqrt(g)], [0, 0]])
    R = np.diag([np.exp(-1j * phi / 2), np.exp(1j * phi / 2)])
    return [basis @ R @ K @ basis.conj().T for K in (K0, K1)]

def family(name, lam):
    if name == 'd2':
        pts = [1, 1 - lam, np.exp(1j * lam), np.exp(-1j * lam), (1 - lam) * np.exp(1j * lam)]
        return [xschur(c) for c in pts], [zschur(c) for c in pts]
    pts = [(0, 0), (lam, 0), (-lam, 0), (0, lam), (lam, lam)]
    A = [ad_kraus(g, ph, Hd) for ph, g in pts]
    B = [ad_kraus(g, ph, I2) for ph, g in pts]
    return A, B

def ptrace_last_map(dims_left, dlast):
    """sparse map vec(M) -> vec(Tr_last M), M on (L x dlast), row-major vec"""
    L = int(np.prod(dims_left)); n = L * dlast
    rows, cols = [], []
    for a in range(L):
        for b in range(L):
            for k in range(dlast):
                rows.append(a * L + b); cols.append((a * dlast + k) * n + (b * dlast + k))
    return sp.csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(L * L, n * n))

def link_map(q, Xs):
    """vec(W) -> vec(out), out_{(p f),(p' f')} = sum_{s,s'} W[(p s f),(p' s' f')] Xs[s',s]; W on P(2) S(4^q) F(4)"""
    S = 4 ** q; D = 2 * S * 4
    rows, cols, vals = [], [], []
    nz = np.argwhere(np.abs(Xs) > 1e-14)
    for p in range(2):
        for pp in range(2):
            for f in range(4):
                for ff in range(4):
                    r = (p * 4 + f) * 8 + (pp * 4 + ff)
                    for sp_, s in nz:          # Xs[s', s]
                        i = (p * S + s) * 4 + f; j = (pp * S + sp_) * 4 + ff
                        rows.append(r); cols.append(i * D + j); vals.append(Xs[sp_, s])
    return sp.csr_matrix((vals, (rows, cols)), shape=(64, D * D))

def solve(fam, sched, lam):
    q = len(sched); S = 4 ** q; D = 2 * S * 4
    W = cp.Variable((D, D), hermitian=True); w = cp.vec(W, order='C')
    cons = [W >> 0]
    # causal constraints: Tr_F W = W_q (x) 1_{O_q}; Tr_{I_k} W_k = W_{k-1} (x) 1_{O_{k-1}}; Tr_{I_1} W_1 = 1_P
    cur = w; dims = [2] + [2] * (2 * q) + [4]
    for k in range(q, 0, -1):
        red = ptrace_last_map(dims[:-1], dims[-1]) @ cur
        n = int(np.prod(dims[:-2]))
        Wk = cp.Variable((n, n), hermitian=True)
        cons.append(red == cp.vec(cp.kron(Wk, np.eye(2)), order='C'))
        cur = cp.vec(Wk, order='C'); dims = dims[:-2]
    red = ptrace_last_map([2], 2) @ cur
    cons.append(red == np.eye(2).flatten())
    As, Bs = family(fam, lam)
    t = cp.Variable()
    pairs = [(a, b) for a in range(len(As)) for b in range(len(Bs))]
    if fam.startswith('req'):   # keep (Pauli, Pauli) pairs and pairs where one side is the identity
        kind = lambda k: 'id' if k == 0 else ('rot' if k <= 3 else 'pau')
        pairs = [(a, b) for a, b in pairs if (kind(a) != 'rot' and kind(b) != 'rot') or kind(a) == 'id' or kind(b) == 'id']
    for ia, ib in pairs:
            KA, KB = As[ia], Bs[ib]
            JA, JB = choi(KA), choi(KB)
            Xs = np.ones((1, 1))
            for s in sched: Xs = np.kron(Xs, (JA if s == 'A' else JB).T)
            out = cp.reshape(link_map(q, Xs) @ w, (8, 8), order='C') / 2
            tgt = switch_choi(KA, KB) / 2
            Y = cp.Variable((8, 8), hermitian=True)
            cons += [Y >> 0, Y >> out - tgt, cp.real(cp.trace(Y)) <= t]
    cp.Problem(cp.Minimize(t), cons).solve(solver="SCS", eps=float(__import__("os").environ.get("SCS_EPS","1e-6")), max_iters=100000, **({"linear_solver": __import__("scs").LinearSolver.QDLDL} if __import__("os").environ.get("SCS_LS")=="qdldl" else {}))
    return float(t.value)

# ---- generic Lindbladian corner family ('gen<seed>') ----
from scipy.linalg import expm
def lind_super(H, Ls):   # column-stacking superoperator of -i[H,.] + sum L.L^+ - 1/2{L^+L,.}
    I = np.eye(2); S = -1j*(np.kron(I, H) - np.kron(H.T, I))
    for L in Ls:
        S += np.kron(L.conj(), L) - 0.5*np.kron(I, L.conj().T@L) - 0.5*np.kron((L.conj().T@L).T, I)
    return S
def super_to_kraus(S):
    J = np.zeros((4,4),complex)               # Choi (in,out) with J = sum |i><j| x E(|i><j|)
    for i in range(2):
        for j in range(2):
            E = np.zeros((2,2),complex); E[i,j]=1
            out = (S @ E.flatten(order='F')).reshape(2,2,order='F')
            J += np.kron(E, out)
    w, V = np.linalg.eigh(J); Ks=[]
    for k in range(4):
        if w[k] > 1e-13:
            v = V[:,k]*np.sqrt(w[k]); Ks.append(np.array([[v[0*2+0], v[1*2+0]],[v[0*2+1], v[1*2+1]]]))
    return Ks
def gen_family(seed, lam):
    rng = np.random.default_rng(seed)
    def rnd():
        G = rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)); return G
    def herm(): G=rnd(); return (G+G.conj().T)/2
    out=[]
    for side in range(2):
        H1 = herm(); H1/=np.linalg.norm(H1,2); L2 = rnd(); L2/=np.linalg.norm(L2,2); H2 = herm()*0.3
        gens = [lind_super(0*H1,[]), lind_super(H1,[]), lind_super(-H1,[]), lind_super(H2,[L2]), lind_super(H1+H2,[L2])]
        out.append([super_to_kraus(expm(lam*S)) for S in gens])
    return out[0], out[1]
_old_family = family
def family(name, lam):
    if name.startswith('gen'): return gen_family(int(name[3:]), lam)
    return _old_family(name, lam)

# ---- global (non-corner) test sets ----
_GPTS = [0, 1, -1, 1j, -1j]
_prev_family = family
def family(name, lam):
    if name == 'd2g':   # full-disk D^2 points, validation against 0.17324 (AB)
        return [xschur(c) for c in _GPTS], [zschur(c) for c in _GPTS]
    if name == 'sym':   # both slots from {X-Schur, Z-Schur} at {0,+-1,+-i}: 9 channels per side
        S = [xschur(c) for c in _GPTS] + [zschur(c) for c in _GPTS[1:] if c != 1] + [zschur(0)]
        return S, S
    if name == 'adg':   # rank-2 boundary: amplitude damping g=1/2 at 4 phases + full damping; A on X axis, B on Z axis
        pts = [(0.5, k * np.pi / 2) for k in range(4)] + [(1.0, 0.0)]
        return [ad_kraus(g, ph, Hd) for g, ph in pts], [ad_kraus(g, ph, I2) for g, ph in pts]
    if name == 'pauliB':   # A: random channels; B: random Pauli channels (lemma: BA comb exact)
        rng = np.random.default_rng(7)
        def rand_ch(r):
            G = rng.normal(size=(2 * r, 2)) + 1j * rng.normal(size=(2 * r, 2)); Q, _ = np.linalg.qr(G)
            return [Q[2 * k:2 * k + 2] for k in range(r)]
        P = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
        Bs = []
        for _ in range(4):
            q = rng.dirichlet(np.ones(4)); Bs.append([np.sqrt(q[k]) * P[k] for k in range(4)])
        return [rand_ch(r) for r in (1, 2, 3, 4)], Bs
    if name == 'rax':   # corner: identity + dephasing of strength lam along 4 non-Pauli axes (same set both sides)
        def deph(n, p):
            n = np.array(n, float); n /= np.linalg.norm(n)
            S = n[0] * np.array([[0, 1], [1, 0]]) + n[1] * np.array([[0, -1j], [1j, 0]]) + n[2] * np.diag([1, -1])
            return [np.sqrt(1 - p) * np.eye(2), np.sqrt(p) * S]
        axes = [(1, 1, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)]
        C = [[np.eye(2)]] + [deph(a, lam / 2) for a in axes]
        return C, C
    if name == 'upx':   # union test: pure rotations (|c|=1) and pure known-axis dephasing (c real) on each side
        pts = [np.exp(1j*a) for a in (0.3, 1.1, 2.0, -0.7)] + [0.5, -0.2]
        return [xschur(c) for c in pts], [zschur(c) for c in pts]
    if name == 'req':   # index 0 identity, 1-3 rotations, 4-5 known-axis dephasing
        pts = [1.0] + [np.exp(1j*a) for a in (0.3, 1.1, -2.0)] + [0.5, -0.2]
        return [xschur(c) for c in pts], [zschur(c) for c in pts]
    return _prev_family(name, lam)

if __name__ == "__main__":
    fam, sched = sys.argv[1], sys.argv[2]
    for lam in map(float, sys.argv[3:]):
        t0 = time.time(); v = solve(fam, sched, lam)
        print(json.dumps({"fam": fam, "sched": sched, "lam": lam, "val": v, "val_lam2": v / lam ** 2,
                          "secs": round(time.time() - t0)}), flush=True)

