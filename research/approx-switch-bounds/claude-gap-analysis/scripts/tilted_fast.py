"""Faster version of tilted_d2.py: all linear maps on vec(W) built as sparse matrices."""
import numpy as np, cvxpy as cp, scipy.sparse as sp, sys, json, time
sys.path.insert(0, '.')
import comb_sdp as C, os
SOLVER = os.environ.get("SOLVER","SCS")
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
def constraint_rows(q):
    """Rows (as sparse matrix) and rhs for prefix diagonality + normalization, W on P,s1..sq,F."""
    m = 2**q; n = 2*m*4; rows=[]; rhs=[]
    def idx(p, s, f): return (p*m + s)*4 + f
    # prefix-k marginal entry (p,s_1..s_k),(p',s'_1..s'_k) = sum over tail t and f of W[(p,s,t,f),(p',s',t,f)]
    for k in range(0, q+1):
        tail = 2**(q-k)
        for p in range(2):
            for pp in range(2):
                for a in range(2**k):
                    for b in range(2**k):
                        if k == 0:
                            need = True; target = 1.0 if p == pp else 0.0
                        else:
                            need = (a % 2) != (b % 2) and (p*2**k + a) < (pp*2**k + b)
                            target = 0.0
                        if not need: continue
                        r = {}
                        for t in range(tail):
                            for f in range(4):
                                i = idx(p, a*tail + t, f); j = idx(pp, b*tail + t, f)
                                r[i*n + j] = r.get(i*n + j, 0) + 1
                        rows.append(r); rhs.append(target)
    R = sp.lil_matrix((len(rows), n*n), dtype=complex)
    for i, r in enumerate(rows):
        for c, v in r.items(): R[i, c] = v
    return R.tocsr(), np.array(rhs, dtype=complex)
def solve(sched, theta, pts):
    q = len(sched); n = 2*2**q*4
    W = cp.Variable((n, n), hermitian=True); w = cp.vec(W, order='C')
    R, rhs = constraint_rows(q)
    cons = [W >> 0, R @ w == rhs]
    t = cp.Variable(); UB = basis_B(theta)
    for cA in pts:
        for cB in pts:
            S = np.ones((1,1))
            for s in sched: S = np.kron(S, jdiag(cA if s=='A' else cB).T)
            out = cp.reshape(link_op(S, q) @ w, (8, 8), order='C')
            tgt = C.switch_choi(schur_kraus(cA, Hd), schur_kraus(cB, UB))
            Y = cp.Variable((8,8), hermitian=True)
            cons += [Y >> 0, Y >> (out - tgt)/2, cp.real(cp.trace(Y)) <= t]
    cp.Problem(cp.Minimize(t), cons).solve(**({"solver":"CLARABEL"} if SOLVER=="CLARABEL" else {"solver":"SCS","eps":1e-7,"max_iters":200000}))
    return float(t.value)
if __name__ == "__main__":
    sched = sys.argv[1]; theta = float(sys.argv[2])*np.pi/180
    pts = [0, 1, -1, 1j, -1j] if (len(sys.argv) < 4 or sys.argv[3] == "corner") else \
          [0] + [r*np.exp(1j*p) for r in (0.5, 0.85, 1.0) for p in np.arange(0, 2*np.pi, np.pi/3)]
    t0 = time.time(); v = solve(sched, theta, pts)
    print(json.dumps({"sched": sched, "theta_deg": float(sys.argv[2]), "grid": sys.argv[3] if len(sys.argv)>3 else "corner", "val": v, "secs": round(time.time()-t0)}), flush=True)
