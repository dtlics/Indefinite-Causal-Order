"""Balanced-schedule SDPs on the tilted bidisk D^2_theta (section 10.8).
A = Schur channel in the X basis (parameter cA), B = Schur channel in the basis whose
Bloch axis is at angle theta from Z toward X (theta=0 is the branch's X-Schur x Z-Schur
bidisk; theta=90 deg makes A and B share an axis). Each slot is a Schur channel in its
own basis, so the branch's exact diagonal-slot compression (proofs/11, Prop. 1) applies:
W on P (x) s_1..s_q (x) F (F = C (x) T), PSD, prefix-diagonal on each slot, Tr = I_P.
Error = trace distance of normalized Choi states (equals half-diamond for S_+ on unital
pairs after the branch's Lemma 1 twirl)."""
import numpy as np, cvxpy as cp, sys, json, time
sys.path.insert(0, '.')
import comb_sdp as C
Hd = np.array([[1,1],[1,-1]])/np.sqrt(2)
def basis_B(theta):   # unitary whose columns are the eigenbasis of n.sigma, n=(sin t,0,cos t)
    return np.array([[np.cos(theta/2), -np.sin(theta/2)],[np.sin(theta/2), np.cos(theta/2)]])
def schur_kraus(c, U):   # Schur channel multiplying off-diagonals (in basis U) by c
    r, ph = abs(c), np.angle(c); al = np.arccos(min(r,1.0))
    D = lambda t: np.diag([1, np.exp(1j*t)])
    return [np.sqrt(.5)*U@D(ph+al)@U.conj().T, np.sqrt(.5)*U@D(ph-al)@U.conj().T]
def jdiag(c): return np.array([[1, c],[np.conj(c), 1]])
def ptrace_last(M, dims, keep):  # numpy helper not needed
    pass
import scipy.sparse as sp
def link_op(S, q):
    """Sparse map vec_C(W) -> vec_C(out), out[(p,f),(p',f')] = sum W[(p,s,f),(p',s',f')] S[s',s]."""
    m = 2**q; n = 2*m*4
    rows, cols, vals = [], [], []
    for p in range(2):
        for f in range(4):
            for pp in range(2):
                for ff in range(4):
                    r = (p*4+f)*8 + (pp*4+ff)
                    for a in range(m):
                        for b in range(m):
                            v = S[b, a]
                            if v != 0:
                                rows.append(r); cols.append(((p*m+a)*4+f)*n + (pp*m+b)*4+ff); vals.append(v)
    return sp.csr_matrix((vals, (rows, cols)), shape=(64, n*n))
def solve(sched, theta, pts, solver="CLARABEL"):
    q = len(sched); n = 2*2**q*4
    W = cp.Variable((n, n), hermitian=True); cons = [W >> 0]
    # prefix diagonality and normalization
    for k in range(q, 0, -1):
        dims = [2] + [2]*q + [4]
        Mk = cp.partial_trace(W, dims, axis=len(dims)-1)   # trace F
        dims = dims[:-1]
        for j in range(q, k, -1):
            Mk = cp.partial_trace(Mk, dims, axis=len(dims)-1); dims = dims[:-1]
        m = 2**k  # Mk on P (x) s_1..s_k, dim 2*m
        idx = np.arange(2*m); sk = idx % 2
        for a in range(2*m):
            for b in range(a+1, 2*m):
                if sk[a] != sk[b]: cons.append(Mk[a, b] == 0)
    M0 = W
    dims = [2] + [2]*q + [4]
    for ax in range(len(dims)-1, 0, -1):
        M0 = cp.partial_trace(M0, dims, axis=ax); dims = dims[:-1]
    cons.append(M0 == np.eye(2))
    t = cp.Variable(); UB = basis_B(theta)
    for cA in pts:
        for cB in pts:
            S = np.ones((1,1))
            for s in sched: S = np.kron(S, jdiag(cA if s=='A' else cB).T)
            out = cp.reshape(link_op(S, q) @ cp.vec(W, order='C'), (8, 8), order='C')
            tgt = C.switch_choi(schur_kraus(cA, Hd), schur_kraus(cB, UB))
            Y = cp.Variable((8,8), hermitian=True)
            cons += [Y >> 0, Y >> (out - tgt)/2, cp.real(cp.trace(Y)) <= t]
    cp.Problem(cp.Minimize(t), cons).solve(solver=solver)
    return float(t.value)
if __name__ == "__main__":
    sched = sys.argv[1]; theta = float(sys.argv[2])*np.pi/180
    grid = sys.argv[3] if len(sys.argv)>3 else "corner"
    if grid == "corner": pts = [0, 1, -1, 1j, -1j]
    else: pts = [0] + [r*np.exp(1j*p) for r in (0.5, 0.85, 1.0) for p in np.arange(0, 2*np.pi, np.pi/3)]
    t0 = time.time(); v = solve(sched, theta, pts)
    print(json.dumps({"sched": sched, "theta_deg": float(sys.argv[2]), "grid": grid, "val": v, "secs": round(time.time()-t0)}), flush=True)
