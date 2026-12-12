# Memory-lean version of cs2.py (one-sided Cauchy-Schwarz bound h <= 2 sqrt(v_P)) that factors every
# diagram as (X part) x (Y part). Needed for 4 calls, where cs2's full Gram matrix does not fit.
# v_P = d^{q+1} max over covariant combs J0 on object (0,0) of Tr[J0 O01 O10].
# Usage: python3 cs4.py ORDER d...   (distinct labels, e.g. A1,A2,B1,B2)
import os, sys, time, numpy as np, cvxpy as cp, scipy.sparse as sp
os.environ.setdefault('DIAGOBJ', '1')
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sw_sdp3 as S
from cs2 import terms

def log(*a): print(*a, file=sys.stderr, flush=True)

def irreps1(labels, group, d, obj):
    """Irreps of the single-object algebra of `group` diagrams on object obj, without N^3 memory."""
    B = S.enum(labels, obj, obj, group); N = len(B); ix = {b: i for i, b in enumerate(B)}
    gl = [l for l in labels if S.types(l, obj)[0] == group]
    mulL = np.zeros((N, N), dtype=np.int64); powL = np.zeros((N, N))
    for i, a in enumerate(B):
        for j, b in enumerate(B):
            m, L = S.compose(a, b, gl); mulL[i, j] = ix[m]; powL[i, j] = float(d) ** L
    tr = np.array([float(d) ** S.trace_loops(b, gl) for b in B])
    fl = np.array([ix[S.flip(b)] for b in B])
    G = np.array([[powL[fl[i], j] * tr[mulL[fl[i], j]] for j in range(N)] for i in range(N)])
    nrm = 1 / np.sqrt(np.diag(G)); G = G * nrm[:, None] * nrm[None, :]
    w, V = np.linalg.eigh(G); assert w.min() > 1e-9, (group, w.min())
    Gh = V @ np.diag(np.sqrt(w)) @ V.T; Ghi = V @ np.diag(1 / np.sqrt(w)) @ V.T
    def Lmat(g):  # left mult by B[g] in normalized basis: column j -> mulL[g,j]
        M = np.zeros((N, N)); M[mulL[g], np.arange(N)] += powL[g]
        return M / nrm[:, None] * nrm[None, :]
    def Rmat(g):  # right mult by B[g]: column j -> mulL[j,g]
        M = np.zeros((N, N)); M[mulL[:, g], np.arange(N)] += powL[:, g]
        return M / nrm[:, None] * nrm[None, :]
    rng = np.random.default_rng(1); c = rng.normal(size=N) * nrm
    bb = sum(c[g] * Rmat(g) for g in range(N)); bb = Gh @ bb @ Ghi; bb = bb + bb.T
    e, U = np.linalg.eigh(bb); sca = max(1.0, np.abs(e).max())
    groups = []; cur = [0]
    for k in range(1, N):
        if abs(e[k] - e[k - 1]) < 1e-7 * sca: cur.append(k)
        else: groups.append(cur); cur = [k]
    groups.append(cur)
    # one representative block per distinct character
    reps = []; chars = []
    for gr in groups:
        Q = U[:, gr]; L_ = Gh @ Q; Rr = Ghi @ Q
        mats = np.stack([L_.T @ (Lmat(g) @ Rr) for g in range(N)])
        ch = np.einsum('gaa->g', mats) * nrm
        if any(np.allclose(ch, c2, atol=1e-6 * max(1, np.abs(ch).max())) for c2 in chars): continue
        chars.append(ch); reps.append(mats)
    assert sum(r.shape[1] ** 2 for r in reps) == N, [r.shape[1] for r in reps]
    return B, ix, reps

def solve(d, order):
    t0 = time.time()
    labels = ['P'] + S.callnames(order) + ['F']; q = len(order)
    o0, o1 = (0, 0), (1, 1)
    gl = lambda g, c: [l for l in labels if S.types(l, c)[0] == g]
    E = {g: {(a, b): S.enum(labels, a, b, g) for a in (o0, o1) for b in (o0, o1)} for g in 'XY'}
    I = {g: {k: {D: i for i, D in enumerate(v)} for k, v in E[g].items()} for g in 'XY'}
    log('sizes', {g: {k: len(v) for k, v in E[g].items()} for g in 'XY'})
    # witness functional on off-diagonal diagrams (computed on full diagrams, then reshaped X x Y)
    T = terms(order, d)
    def functional(a, b):
        nX, nY = len(E['X'][(a, b)]), len(E['Y'][(a, b)]); ob = np.zeros((nX, nY))
        for ix_, x in enumerate(E['X'][(a, b)]):
            for iy, y in enumerate(E['Y'][(a, b)]):
                D = x | y; tot = 0.0
                for w, Et in T:
                    m, L = S.compose(D, Et, labels); tot += w * d ** (L + S.trace_loops(m, labels))
                ob[ix_, iy] = -0.25 * tot
        return ob
    def gram(g, a, b):  # G[i,j] = Tr(D_i D_j), D_i: a->b, D_j: b->a
        A_, B_ = E[g][(a, b)], E[g][(b, a)]
        G = np.zeros((len(A_), len(B_)))
        for i, x in enumerate(A_):
            for j, y in enumerate(B_):
                m, L = S.compose(x, y, gl(g, b)); G[i, j] = float(d) ** (L + S.trace_loops(m, gl(g, a)))
        return G
    ob01 = functional(o0, o1); ob10 = functional(o1, o0)
    # o10 solves sum_j G01,10[i,j] o10[j] = ob01[i]; G factorizes as GX (x) GY
    o10 = np.linalg.solve(gram('X', o0, o1), np.linalg.solve(gram('Y', o0, o1), ob01.T).T)
    o01 = np.linalg.solve(gram('X', o1, o0), np.linalg.solve(gram('Y', o1, o0), ob10.T).T)
    log('O built', time.time() - t0)
    # Pm = O01 O10 on object (0,0): product tables X and Y
    def prodtab(g):
        A_, B_ = E[g][(o0, o1)], E[g][(o1, o0)]; idx = I[g][(o0, o0)]
        M = np.zeros((len(A_), len(B_)), dtype=np.int64); C = np.zeros((len(A_), len(B_)))
        for i, x in enumerate(A_):
            for j, y in enumerate(B_):
                m, L = S.compose(x, y, gl(g, o1)); M[i, j] = idx[m]; C[i, j] = float(d) ** L
        return M, C
    MX, CX = prodtab('X'); MY, CY = prodtab('Y')
    nX0, nY0 = len(E['X'][(o0, o0)]), len(E['Y'][(o0, o0)])
    nY01, nY10 = o01.shape[1], o10.shape[1]
    MY3 = np.zeros((nY01, nY10, nY0)); MY3[np.arange(nY01)[:, None], np.arange(nY10)[None, :], MY] = CY
    Tt = np.einsum('aj,jkm->akm', o01, MY3)          # (nX01, nY10, nY0)
    U = np.einsum('bk,akm->abm', o10, Tt)            # (nX01, nX10, nY0)
    Pm = np.zeros((nX0, nY0))
    np.add.at(Pm, MX.ravel(), (CX[:, :, None] * U).reshape(-1, nY0))
    log('Pm built', time.time() - t0)
    def trtab(g):
        B0 = E[g][(o0, o0)]; TT = np.zeros((len(B0), len(B0)))
        for i, x in enumerate(B0):
            for j, y in enumerate(B0):
                m, L = S.compose(x, y, gl(g, o0)); TT[i, j] = float(d) ** (L + S.trace_loops(m, gl(g, o0)))
        return TT
    obj = d ** (q + 1) * trtab('X') @ Pm @ trtab('Y').T   # (nX0, nY0)
    # comb constraints on object (0,0); full basis ordered X-major
    BX, BY = E['X'][(o0, o0)], E['Y'][(o0, o0)]
    Bf = [(o0, o0, x | y) for x in BX for y in BY]; N = len(Bf)
    names = S.callnames(order); cobj = [(0, None)]
    blocks = [Bf]; eqs = []; R = {}
    for i, (ct, cb, D) in enumerate(Bf):
        m, L = S.ptrace(D, ['F']); R.setdefault((ct[0], cb[0], m), []).append((0, i, d ** L))
    lhs = R
    for k in range(q, 0, -1):
        labk = ['P'] + names[:2 * k - 1]
        Bk = [(ct, cb, Ek) for ct in cobj for cb in cobj for Ek in S.enum(labk, ct, cb)]
        blocks.append(Bk); lev = len(blocks) - 1
        for j, (ct, cb, Ek) in enumerate(Bk): lhs.setdefault((ct[0], cb[0], Ek | S.ident([names[2 * k - 1]])), []).append((lev, j, -1.0))
        eqs.append((lhs, {})); lhs = {}
        for j, (ct, cb, Ek) in enumerate(Bk):
            m, L = S.ptrace(Ek, [names[2 * k - 2]]); lhs.setdefault((ct[0], cb[0], m), []).append((lev, j, d ** L))
    eqs.append((lhs, {(0, 0, S.ident(['P'])): 1.0}))
    off = np.cumsum([0] + [len(b) for b in blocks]); NX = off[-1]
    ri = []; ci = []; vv = []; bvec = []; r = 0
    for L, Rh in eqs:
        for key in set(L) | set(Rh):
            for (lev, j, cf) in L.get(key, []): ri.append(r); ci.append(off[lev] + j); vv.append(cf)
            bvec.append(Rh.get(key, 0.0)); r += 1
    Aeq = sp.csr_matrix((vv, (ri, ci)), shape=(r, NX))
    ncup = lambda D: sum(1 for pp in D if len({e[0] for e in pp}) == 1)
    sc = np.concatenate([[float(d) ** (-ncup(Ek) / 2) for (_, _, Ek) in b] for b in blocks])
    Aeq = Aeq @ sp.diags(sc)
    rn = np.sqrt(np.asarray(Aeq.multiply(Aeq).sum(axis=1)).ravel()); rn[rn == 0] = 1
    Aeq = sp.diags(1 / rn) @ Aeq; bvec = np.array(bvec) / rn
    log('constraints', Aeq.shape, time.time() - t0)
    _, ixX, repX = irreps1(labels, 'X', d, o0); _, ixY, repY = irreps1(labels, 'Y', d, o0)
    log('irreps X', [r.shape[1] for r in repX], 'Y', [r.shape[1] for r in repY], time.time() - t0)
    pX = np.array([ixX[x] for x in BX]); pY = np.array([ixY[y] for y in BY])
    scX = np.array([float(d) ** (-ncup(x) / 2) for x in BX]); scY = np.array([float(d) ** (-ncup(y) / 2) for y in BY])
    x = cp.Variable(NX)
    Xs = cp.reshape(x[:N], (len(BX), len(BY)), order='C')   # true coefficient = Xs * scX scY
    cons = [Aeq @ x == bvec]
    for rx in repX:
        A = rx[pX] * scX[:, None, None]; da = A.shape[1]
        At = A.reshape(len(BX), da * da).T                    # (da^2, nX)
        Yv = cp.Variable((da * da, len(BY)))
        cons.append(Yv == At @ Xs)
        for ry in repY:
            Bm = ry[pY] * scY[:, None, None]; db = Bm.shape[1]
            Bt = Bm.reshape(len(BY), db * db)                 # (nY, db^2)
            Z = Yv @ Bt                                       # Z[(a,b),(c,e)] = block[(a,c),(b,e)]
            idx = np.arange(da * da * db * db).reshape(da, da, db, db).transpose(0, 2, 1, 3).reshape(-1)
            Pperm = sp.csr_matrix((np.ones(len(idx)), (np.arange(len(idx)), idx)), shape=(len(idx), len(idx)))
            blk = cp.reshape(Pperm @ cp.reshape(Z, (da * da * db * db,), order='C'), (da * db, da * db), order='C')
            s = max(np.abs(At).max() * np.abs(Bt).max(), 1e-12)
            cons.append((blk + blk.T) / (2 * s) >> 0)
    objv = (obj * scX[:, None] * scY[None, :]).ravel()
    p = cp.Problem(cp.Maximize(objv @ x[:N]), cons)
    log('solving', time.time() - t0)
    p.solve(solver='CLARABEL', **S.KW)
    return p.value, p.status, N

if __name__ == "__main__":
    order = sys.argv[1].split(',')
    for d in map(int, sys.argv[2:]):
        vP, st, N = solve(d, order)
        print(f"order={order} d={d} N={N} vP={vP:.6f} CSbound h<= {2*np.sqrt(max(vP,0)):.6f} {st}", flush=True)
