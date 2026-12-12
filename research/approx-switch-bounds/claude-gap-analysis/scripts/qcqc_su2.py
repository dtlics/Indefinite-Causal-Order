"""SU(2)-covariant QC-QC SDP for simulating the qubit switch S_+ (control |+>).

Comb Choi W on P (x) [I_k O_k for each operation k] (x) C (x) T, invariant under
  Ubar_P (x) (U_I (x) Ubar_O)^{ops} (x) 1_C (x) U_T     (checked numerically, see notes).
In the frame rotated by sigma_y on P and every O_k this is U^{(x)n}, so every block of the
QC-QC decomposition (Wechs-Dourdent-Abbott-Branciard) is parametrized in the Schur-Weyl basis:
  W = sum_j V_j (X_j (x) 1_{2j+1}) V_j^dag,  X_j on (C x) multiplicity space.
Operations are labelled by strings; `allowed(K, k)` restricts which operation may come next
given the (unordered) set K of operations already used.
"""
import numpy as np, cvxpy as cp, itertools, functools

SY = np.array([[0, -1j], [1j, 0]])

@functools.lru_cache(None)
def schur_basis(n):
    """dict j -> V_j of shape (2^n, m_j*(2j+1)), columns (alpha major, m minor; m from j down to -j)."""
    N = 2 ** n
    if n == 0:
        return {0.0: np.ones((1, 1), complex)}
    bits = (np.arange(N)[:, None] >> np.arange(n - 1, -1, -1)) & 1      # qubit 0 = most significant
    Jz = (n - 2 * bits.sum(1)) / 2.0                                      # |0> has +1/2
    Jp = np.zeros((N, N)); Jm = np.zeros((N, N))
    for q in range(n):
        flip = 1 << (n - 1 - q)
        for x in range(N):
            if (x & flip):          # qubit q is 1 -> J+ raises to 0
                Jp[x ^ flip, x] = 1
            else:
                Jm[x ^ flip, x] = 1
    out = {}
    jmax = n / 2
    j = jmax
    while j >= -1e-9:
        idx = np.where(np.abs(Jz - j) < 1e-9)[0]
        # highest weight vectors: kernel of J+ on weight-j space
        A = Jp[:, idx]
        if j + 1e-9 < jmax:
            u, s, vh = np.linalg.svd(A)
            rank = int((s > 1e-9).sum())
            ker = vh[rank:].conj().T
        else:
            ker = np.eye(len(idx))
        m = ker.shape[1]
        if m > 0:
            dim = int(round(2 * j + 1))
            V = np.zeros((N, m * dim), complex)
            for a in range(m):
                v = np.zeros(N, complex); v[idx] = ker[:, a]
                mm = j
                for mi in range(dim):
                    V[:, a * dim + mi] = v
                    if mi < dim - 1:
                        v = Jm @ v / np.sqrt(j * (j + 1) - mm * (mm - 1)); mm -= 1
            out[round(j, 1)] = V
        j -= 1
    return out

def _insert(V, n, pos, s):
    """V: (2^n, r). Return (2^(n+1), r) with qubit |s> inserted at position pos."""
    r = V.shape[1]
    T = V.reshape((2,) * n + (r,))
    e = np.zeros(2); e[s] = 1
    T = np.moveaxis(np.tensordot(e, T, axes=0), 0, pos)
    return T.reshape(2 ** (n + 1), r)

def _project(V, n, pos, s):
    """V: (2^n, r). Return (2^(n-1), r) = (<s| on qubit pos) V."""
    r = V.shape[1]
    T = V.reshape((2,) * n + (r,))
    return np.take(T, s, axis=pos).reshape(2 ** (n - 1), r)

def _kraus_for_map(n_from, n_to, vec_maps):
    """Generic: linear map X -> Y between reduced reps, given vec_maps(Vfrom_j) -> list of (2^n_to, r_j) arrays
    whose sum over s of  G_s (X(x)1) G_s^dag  is the full-space image. Returns dict (j,j') -> list of K (m'_{j'} x m_j)."""
    Bf, Bt = schur_basis(n_from), schur_basis(n_to)
    out = {}
    for j, Vf in Bf.items():
        dim = int(round(2 * j + 1)); mf = Vf.shape[1] // dim
        for s_img in vec_maps(Vf):
            for jt, Vt in Bt.items():
                dt = int(round(2 * jt + 1)); mt = Vt.shape[1] // dt
                G = Vt.conj().T @ s_img                       # (mt*dt, mf*dim)
                if np.abs(G).max() < 1e-12: continue
                rows = G[0::dt, :]                            # fixed top weight m'=j'
                for mi in range(dim):
                    K = rows[:, mi::dim]
                    if np.abs(K).max() > 1e-12:
                        out.setdefault((j, jt), []).append(K)
    return out

def trace_qubit_map(n, pos):
    return _kraus_for_map(n, n - 1, lambda V: [_project(V, n, pos, s) for s in (0, 1)])

def insert_identity_map(n, pos):
    return _kraus_for_map(n, n + 1, lambda V: [_insert(V, n, pos, s) for s in (0, 1)])

def apply_map(kmap, X, n_to, c_from=1, c_to=1):
    """X: dict j -> cvxpy var/expr (c*m_j square). Returns dict j' -> expr. C register (dim c) carried along if c_from==c_to."""
    Y = {}
    Ic = np.eye(c_from)
    for (j, jt), Ks in kmap.items():
        if j not in X: continue
        for K in Ks:
            Kc = np.kron(Ic, K)
            term = Kc @ X[j] @ Kc.conj().T
            Y[jt] = term if jt not in Y else Y[jt] + term
    return Y

def trace_C(X, c=2):
    Y = {}
    for j, Xj in X.items():
        m = Xj.shape[0] // c
        Y[j] = sum(Xj[a * m:(a + 1) * m, a * m:(a + 1) * m] for a in range(c))
    return Y

def identity_rep(n):
    return {j: np.eye(V.shape[1] // int(round(2 * j + 1))) for j, V in schur_basis(n).items()}

def choi(kraus):
    J = np.zeros((4, 4), complex)
    for K in kraus:
        v = sum(np.kron(np.eye(2)[i], K[:, i]) for i in range(2)); J += np.outer(v, v.conj())
    return J

def switch_choi(KA, KB):
    """unnormalized Choi of S_+ on (P, C, T)."""
    J = np.zeros((8, 8), complex)
    k0, k1 = np.array([[1], [0]]), np.array([[0], [1]])
    for A in KA:
        for B in KB:
            Wm = (np.kron(k0, B @ A) + np.kron(k1, A @ B)) / np.sqrt(2)
            v = sum(np.kron(np.eye(2)[i], Wm[:, i]) for i in range(2)); J += np.outer(v, v.conj())
    return J

class QCQC:
    def __init__(self, ops, allowed):
        self.ops = list(ops); self.allowed = allowed
        self.order = ['P'] + [x for k in self.ops for x in (('I', k), ('O', k))] + ['T']
        N = frozenset(self.ops)
        # valid prefix sets (reachable)
        valid = {frozenset()}
        frontier = [frozenset()]
        while frontier:
            K = frontier.pop()
            for k in self.ops:
                if k not in K and allowed(K, k):
                    K2 = K | {k}
                    if K2 not in valid: valid.add(K2); frontier.append(K2)
        self.valid = valid
        self.comps = [(K, k) for K in valid for k in self.ops if k not in K and allowed(K, k) and len(K) < len(self.ops)]
        self.finals = [k for k in self.ops if (N - {k}) in valid and allowed(N - {k}, k)]
        self.cons = []
        self.vars = {}
        for (K, k) in self.comps:
            q = self.qubits(K, k)
            self.vars[(K, k)] = self._newvar(len(q), 1)
        # QC-QC: a single final process matrix W on all systems (coherence between final branches allowed)
        self.Wfin = self._newvar(len(self.order), 2)
        self._constraints()

    def qubits(self, K, k=None, final=False):
        s = {'P'} | {('I', x) for x in K} | {('O', x) for x in K}
        if k is not None: s.add(('I', k))
        if final: s |= {('I', k), ('O', k), 'T'}
        return [x for x in self.order if x in s]

    def _newvar(self, n, c):
        X = {}
        for j, V in schur_basis(n).items():
            m = V.shape[1] // int(round(2 * j + 1))
            v = cp.Variable((c * m, c * m), hermitian=True)
            self.cons.append(v >> 0); X[j] = v
        return X

    def _eq(self, Y1, Y2):
        for j in set(Y1) | set(Y2):
            a = Y1.get(j, 0); b = Y2.get(j, 0)
            if isinstance(a, int) and isinstance(b, int): continue
            self.cons.append(a == b)

    def _add(self, acc, Y):
        for j, e in Y.items():
            acc[j] = e if j not in acc else acc[j] + e

    def _constraints(self):
        # level constraints: for each valid K (|K|<N): sum_{k next} Tr_{I_k} W_(K,k) = sum_{k_n in K} W_(K\k_n,k_n) (x) 1_{O_kn}
        for K in self.valid:
            if len(K) == len(self.ops): continue
            lhs = {}
            for k in self.ops:
                if k in K or (K, k) not in self.vars: continue
                q = self.qubits(K, k); pos = q.index(('I', k))
                self._add(lhs, apply_map(trace_qubit_map(len(q), pos), self.vars[(K, k)], len(q) - 1))
            target_q = self.qubits(K)
            if len(K) == 0:
                rhs = {j: cp.Constant(e) for j, e in identity_rep(1).items()}
            else:
                rhs = {}
                for kn in K:
                    Kp = K - {kn}
                    if (Kp, kn) not in self.vars: continue
                    q = self.qubits(Kp, kn)            # has I_kn, lacks O_kn
                    pos = target_q.index(('O', kn))
                    self._add(rhs, apply_map(insert_identity_map(len(q), pos), self.vars[(Kp, kn)], len(q) + 1))
            if lhs or rhs: self._eq(lhs, rhs)
        # final (QC-QC): Tr_{C,T} W = sum_{k_N} W_(N\k_N,k_N) (x) 1_{O_kN}
        N = frozenset(self.ops)
        n = len(self.order)
        Y = trace_C(self.Wfin)
        Y = apply_map(trace_qubit_map(n, n - 1), Y, n - 1)
        R = {}
        full = [x for x in self.order if x != 'T']
        for k in self.finals:
            Kp = N - {k}
            q = self.qubits(Kp, k)
            self._add(R, apply_map(insert_identity_map(len(q), full.index(('O', k))), self.vars[(Kp, k)], len(q) + 1))
        self._eq(Y, R)
        # cache physical-frame Schur bases for the output functional
        n = len(self.order)
        Ys = [SY if (x == 'P' or (isinstance(x, tuple) and x[0] == 'O')) else np.eye(2) for x in self.order]
        Yfull = functools.reduce(np.kron, Ys)
        self.Vphys = {j: Yfull.conj().T @ V for j, V in schur_basis(n).items()}

    def output(self, chois):
        """chois: dict op -> 4x4 Choi. Returns cvxpy 8x8 expr (unnormalized Choi on P,C,T). Vectorized."""
        X = functools.reduce(np.kron, [chois[k] for k in self.ops]).T   # link product uses the transpose
        nx = X.shape[0]
        total = 0
        for j, V in self.Vphys.items():
            dim = int(round(2 * j + 1)); m = V.shape[1] // dim
            Vr = V.reshape(2, nx, 2, V.shape[1])
            L = np.zeros((64, (2 * m) ** 2), complex)
            for pa, ta, pb, tb in itertools.product(range(2), repeat=4):
                M = Vr[pb, :, tb, :].conj().T @ X @ Vr[pa, :, ta, :]
                Rj = M.reshape(m, dim, m, dim).trace(axis1=1, axis2=3)       # R[beta, alpha]
                for c, c2 in itertools.product(range(2), repeat=2):
                    row = pa * 4 + c * 2 + ta; col = pb * 4 + c2 * 2 + tb
                    blk = np.zeros((2 * m, 2 * m), complex)
                    blk[c * m:(c + 1) * m, c2 * m:(c2 + 1) * m] = Rj.T        # coefficient of W[c*m+a, c2*m+b] is R[b,a]
                    L[row * 8 + col] += blk.reshape(-1)
            term = L @ cp.vec(self.Wfin[j], order='C')
            total = term if isinstance(total, int) else total + term
        return cp.reshape(total, (8, 8), order='C')

def solve_minimax(model, tuples, solver="SCS", **kw):
    """tuples: list of (chois_dict, target_choi). Minimize max normalized-Choi trace distance."""
    t = cp.Variable(); cons = list(model.cons)
    for chois, tgt in tuples:
        out = model.output(chois) / 2
        Yv = cp.Variable((8, 8), hermitian=True)
        cons += [Yv >> 0, Yv - (out - tgt / 2) >> 0, cp.real(cp.trace(Yv)) <= t]
    prob = cp.Problem(cp.Minimize(t), cons)
    import warnings
    with warnings.catch_warnings():
        warnings.simplefilter('ignore'); prob.solve(solver=solver, **kw)
    return prob.value, prob.status
