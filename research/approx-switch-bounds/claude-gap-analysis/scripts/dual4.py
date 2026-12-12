# Two-sided dual of the switch-witness SDP with an ANSATZ for the top tester level, memory-lean
# (factored X x Y), so that 4-call orders fit. Any feasible point is a certified UPPER bound on h.
#   min sum_c Tr z^c_0  s.t.  sum_c Z^c_q (x) I_F - twirl(O) >= 0 (2-object algebra), tester chains.
# Usage: ANS0="comp/comp/..." ANS1="comp/..." python3 dual4.py ORDER d...
#   comp = "x:y,x2:y2" cups on both sides (identity elsewhere); "" = identity.  ORDER e.g. A1,B1,A2,B2
import os, sys, time, numpy as np, cvxpy as cp, scipy.sparse as sp
os.environ.setdefault('DIAGOBJ', '1')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sw_sdp3 as S
from cs2 import terms

def log(*a): print(*a, file=sys.stderr, flush=True)

def cat_irreps(labels, group, d, objs):
    B = [(a, b, x) for a in objs for b in objs for x in S.enum(labels, a, b, group)]
    N = len(B); ix = {b: i for i, b in enumerate(B)}
    gl = lambda c: [l for l in labels if S.types(l, c)[0] == group]
    mulL = -np.ones((N, N), dtype=np.int64); powL = np.zeros((N, N))
    for i, a in enumerate(B):
        for j, b in enumerate(B):
            if a[1] != b[0]: continue
            m, L = S.compose(a[2], b[2], gl(a[1])); mulL[i, j] = ix[(a[0], b[1], m)]; powL[i, j] = float(d) ** L
    tr = np.array([float(d) ** S.trace_loops(b[2], gl(b[0])) if b[0] == b[1] else 0.0 for b in B])
    fl = np.array([ix[(b[1], b[0], S.flip(b[2]))] for b in B])
    G = np.zeros((N, N))
    for i in range(N):
        js = np.where(mulL[fl[i]] >= 0)[0]; G[i, js] = powL[fl[i], js] * tr[mulL[fl[i], js]]
    nrm = 1 / np.sqrt(np.diag(G)); G = G * nrm[:, None] * nrm[None, :]
    w, V = np.linalg.eigh(G); assert w.min() > 1e-9, (group, w.min())
    Gh = V @ np.diag(np.sqrt(w)) @ V.T; Ghi = V @ np.diag(1 / np.sqrt(w)) @ V.T
    ar = np.arange(N)
    def Lmat(g):
        M = np.zeros((N, N)); ok = mulL[g] >= 0; M[mulL[g][ok], ar[ok]] += powL[g][ok]
        return M / nrm[:, None] * nrm[None, :]
    def Rmat(g):
        M = np.zeros((N, N)); ok = mulL[:, g] >= 0; M[mulL[:, g][ok], ar[ok]] += powL[:, g][ok]
        return M / nrm[:, None] * nrm[None, :]
    rng = np.random.default_rng(1); c = rng.normal(size=N) * nrm
    bb = np.zeros((N, N))
    for g in range(N): bb += c[g] * Rmat(g)
    bb = Gh @ bb @ Ghi; bb = bb + bb.T
    e, U = np.linalg.eigh(bb); sca = max(1.0, np.abs(e).max())
    groups = []; cur = [0]
    for k in range(1, N):
        if abs(e[k] - e[k - 1]) < 1e-7 * sca: cur.append(k)
        else: groups.append(cur); cur = [k]
    groups.append(cur)
    reps = []; chars = []
    for gr in groups:
        Q = U[:, gr]; L_ = Gh @ Q; Rr = Ghi @ Q
        Rn = Rr * nrm[:, None]
        def LR(g):
            ok = mulL[g] >= 0; out = np.zeros((N, Rr.shape[1]))
            np.add.at(out, mulL[g][ok], powL[g][ok][:, None] * Rn[ok])
            return out / nrm[:, None]
        mats = np.stack([L_.T @ LR(g) for g in range(N)])
        ch = np.einsum('gaa->g', mats) * nrm
        if any(np.allclose(ch, c2, atol=1e-6 * max(1, np.abs(ch).max())) for c2 in chars): continue
        chars.append(ch); reps.append(mats)
    assert sum(r.shape[1] ** 2 for r in reps) == N, [r.shape[1] for r in reps]
    return ix, reps

def dg(labels, cups):
    used = [x for c in cups for x in c]
    D = set(S.ident([l for l in labels if l not in used]))
    for x, y in cups: D.add(frozenset((('t', x), ('t', y)))); D.add(frozenset((('b', x), ('b', y))))
    return frozenset(D)

def parse(spec, labs):
    return [dg(labs, [tuple(c.split(':')) for c in s.split(',') if c]) for s in spec.split('/')]

def run(d, order, ans):
    t0 = time.time()
    labels = ['P'] + S.callnames(order) + ['F']; names = S.callnames(order); q = len(order)
    o0, o1 = (0, 0), (1, 1); OB = [o0, o1]
    gl = lambda g, c: [l for l in labels if S.types(l, c)[0] == g]
    E = {g: {(a, b): S.enum(labels, a, b, g) for a in OB for b in OB} for g in 'XY'}
    T = terms(order, d)
    def functional(a, b):
        ob = np.zeros((len(E['X'][(a, b)]), len(E['Y'][(a, b)])))
        for i, x in enumerate(E['X'][(a, b)]):
            for j, y in enumerate(E['Y'][(a, b)]):
                D = x | y; tot = 0.0
                for w, Et in T:
                    m, L = S.compose(D, Et, labels); tot += w * d ** (L + S.trace_loops(m, labels))
                ob[i, j] = -0.25 * tot
        return ob
    def gram(g, a, b):
        A_, B_ = E[g][(a, b)], E[g][(b, a)]; G = np.zeros((len(A_), len(B_)))
        for i, x in enumerate(A_):
            for j, y in enumerate(B_):
                m, L = S.compose(x, y, gl(g, b)); G[i, j] = float(d) ** (L + S.trace_loops(m, gl(g, a)))
        return G
    # twirl(O): coefficient matrices on (1,1)->(0,0) [o10] and (0,0)->(1,1) [o01]
    o10 = np.linalg.solve(gram('X', o0, o1), np.linalg.solve(gram('Y', o0, o1), functional(o0, o1).T).T)
    o01 = np.linalg.solve(gram('X', o1, o0), np.linalg.solve(gram('Y', o1, o0), functional(o1, o0).T).T)
    log('O built', time.time() - t0)
    ixX, repX = cat_irreps(labels, 'X', d, OB); ixY, repY = cat_irreps(labels, 'Y', d, OB)
    log('irreps X', [r.shape[1] for r in repX], 'Y', [r.shape[1] for r in repY], time.time() - t0)
    # tester chain: top level restricted to the ansatz; lower levels free
    labq = ['P'] + names
    lev = {}
    for c, oc in enumerate(OB):
        if os.environ.get('SUPPORT'):
            K = int(os.environ['SUPPORT'])
            def supp(Ek):
                calls = set()
                for pp in Ek:
                    a, b = sorted(pp)
                    if a[1] == b[1] and a[0] != b[0]: continue
                    for e in pp:
                        if e[1] != 'P': calls.add(e[1][:-1])
                return len(calls)
            lev[(c, q)] = [Ek for Ek in S.enum(labq, oc, oc) if supp(Ek) <= K]
        else:
            lev[(c, q)] = parse(ans[c], labq)
        for k in range(q - 1, 0, -1): lev[(c, k)] = S.enum(['P'] + names[:2 * k], oc, oc)
        lev[(c, 0)] = S.enum(['P'], oc, oc)
    keys = list(lev); off = {}; n = 0
    for kk in keys: off[kk] = n; n += len(lev[kk])
    z = cp.Variable(n)
    eqs = []
    def add(eq, key, vi, cf): eq.setdefault(key, []).append((vi, cf))
    for c in (0, 1):
        for k in range(q, 0, -1):
            eq = {}
            for j, Ek in enumerate(lev[(c, k)]):
                m, L = S.ptrace(Ek, [names[2 * k - 1]]); add(eq, m, off[(c, k)] + j, d ** L)
            for j, Ek in enumerate(lev[(c, k - 1)]):
                add(eq, Ek | S.ident([names[2 * k - 2]]), off[(c, k - 1)] + j, -1.0)
            eqs.append(eq)
    ri = []; ci = []; vv = []; r = 0
    for eq in eqs:
        for key, lst in eq.items():
            for vi, cf in lst: ri.append(r); ci.append(vi); vv.append(cf)
            r += 1
    ncup = lambda D: sum(1 for pp in D if len({e[0] for e in pp}) == 1)
    scl = np.array([float(d) ** (-ncup(Ek) / 2) for kk in keys for Ek in lev[kk]])
    Aeq = sp.csr_matrix((vv, (ri, ci)), shape=(r, n)) @ sp.diags(scl)
    rn = np.sqrt(np.asarray(Aeq.multiply(Aeq).sum(axis=1)).ravel()); rn[rn == 0] = 1
    Aeq = sp.diags(1 / rn) @ Aeq
    cons = [Aeq @ z == 0]
    zt = cp.multiply(scl, z)   # true coefficients
    # positivity of sum_c Z^c_q (x) I_F - O, block by block
    def rep(rr, ix_, keyfun, items): return np.stack([rr[ix_[keyfun(it)]] for it in items])
    nblk = 0
    for rx in repX:
        for ry in repY:
            da = rx.shape[1]; db = ry.shape[1]
            const = np.zeros((da * db, da * db))
            for (a, b), Om in (((o1, o0), o10), ((o0, o1), o01)):
                AX = rep(rx, ixX, lambda x: (a, b, x), E['X'][(a, b)]).reshape(-1, da * da).T
                BY = rep(ry, ixY, lambda y: (a, b, y), E['Y'][(a, b)]).reshape(-1, db * db)
                Z = AX @ Om @ BY
                const -= Z.reshape(da, da, db, db).transpose(0, 2, 1, 3).reshape(da * db, da * db)
            cols = []; vidx = []
            for c, oc in enumerate(OB):
                for j, Ek in enumerate(lev[(c, q)]):
                    D = Ek | S.ident(['F'])
                    xa = rx[ixX[(oc, oc, S.restrict(D, 'X', oc, oc))]]; yb = ry[ixY[(oc, oc, S.restrict(D, 'Y', oc, oc))]]
                    cols.append(np.kron(xa, yb).reshape(-1)); vidx.append(off[(c, q)] + j)
            Mv = sp.csc_matrix(np.stack(cols, 1)); Mv.data[np.abs(Mv.data) < 1e-13] = 0; Mv.eliminate_zeros()
            mx = max(np.abs(Mv.data).max() if Mv.nnz else 0.0, np.abs(const).max())
            if mx < 1e-12: continue
            s = mx
            blk = cp.reshape((Mv / s) @ zt[vidx], (da * db, da * db), order='C') + const / s
            cons.append((blk + blk.T) / 2 >> 0); nblk += 1
    objv = sum(zt[off[(c, 0)]] * d for c in (0, 1))
    log('blocks', nblk, 'vars', n, time.time() - t0)
    p = cp.Problem(cp.Minimize(objv), cons)
    p.solve(solver='CLARABEL', **S.KW)
    zv = scl * z.value
    top = {c: len(lev[(c, q)]) for c in (0, 1)}
    return p.value, p.status, top

if __name__ == "__main__":
    order = sys.argv[1].split(',')
    ans = [os.environ.get('ANS0', ''), os.environ.get('ANS1', '')]
    for d in map(int, sys.argv[2:]):
        v, st, top = run(d, order, ans)
        print(f"order={order} d={d} dual={v:.6f} h<= {v:.6f} {st}  top={top}", flush=True)
