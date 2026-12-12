"""Memory-lean version of comb_sdp.solve: the link product is a sparse linear map on vec(W)."""
import numpy as np, scipy.sparse as sp, cvxpy as cp, sys
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from comb_sdp import choi, switch_choi, comb_constraints

def link_map(q, Xs):
    """Return sparse L (64 x D^2) with vec_rowmajor(out) = L @ vec_rowmajor(W), out = Tr_X[W (I_P (x) Xs^T (x) I_F)]."""
    nx = 4**q; D = 2*nx*4
    XT = Xs.T
    rows, cols, vals = [], [], []
    nzx = np.argwhere(np.abs(XT) > 1e-13)
    for p in range(2):
        for f in range(4):
            for p2 in range(2):
                for f2 in range(4):
                    r = (p*4+f)*8 + (p2*4+f2)
                    # out[(p,f),(p2,f2)] = sum_{x,x2} W[(p,x,f),(p2,x2,f2)] * XT[x2,x]
                    for x2, x in nzx:
                        i = (p*nx + x)*4 + f; j = (p2*nx + x2)*4 + f2
                        rows.append(r); cols.append(i*D + j); vals.append(XT[x2, x])
    return sp.csr_matrix((vals, (rows, cols)), shape=(64, D*D))

def solve(sched, pairs, eps=1e-6, max_iters=50000, return_errs=True):
    q = len(sched); D = 2*4**q*4
    W = cp.Variable((D, D), hermitian=True)
    cons = comb_constraints(W, q); t = cp.Variable()
    vW = cp.vec(W, order='C')
    outs, tgts = [], []
    for KA, KB in pairs:
        JA, JB = choi(KA), choi(KB)
        Xs = None
        for s in sched:
            J = JA if s == 'A' else JB
            Xs = J if Xs is None else np.kron(Xs, J)
        L = link_map(q, Xs)
        out = cp.reshape(L @ vW, (8, 8), order='C') / 2
        tgt = switch_choi(KA, KB) / 2
        Yv = cp.Variable((8, 8), hermitian=True)
        cons += [Yv >> 0, Yv - (out - tgt) >> 0, cp.real(cp.trace(Yv)) <= t]
        outs.append(out); tgts.append(tgt)
    prob = cp.Problem(cp.Minimize(t), cons)
    prob.solve(solver="SCS", eps=eps, max_iters=max_iters)
    errs = [0.5*np.abs(np.linalg.eigvalsh(o.value - g)).sum() for o, g in zip(outs, tgts)] if return_errs else None
    return float(t.value), W.value, errs
