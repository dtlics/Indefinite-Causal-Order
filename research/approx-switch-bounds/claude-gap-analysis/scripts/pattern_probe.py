"""Solve the compressed D^2 grid problem {0,+-1,+-i}^2 for SCHED, then evaluate the optimal comb on
'pattern' inputs: every slot gets either the rotation U (c=e^{i th}) or the full measurement M (c=0).
By linearity, for A_c = r U + (1-r) M, the output is sum_patterns r^#U (1-r)^#M Phi(pattern).
Prints, for each pattern, the half trace distance of Phi(pattern) to the four switch targets S[x,y], x,y in {U,M}.
Usage: pattern_probe.py SCHED th_A th_B"""
import numpy as np, cvxpy as cp, sys, itertools, json
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import comb_sdp as C
from tilted_d2 import basis_B, schur_kraus, jdiag, link_op, Hd
from tilted_fast import constraint_rows
sched = sys.argv[1]; thA, thB = float(sys.argv[2]), float(sys.argv[3]); q = len(sched); n = 2 * 2 ** q * 4
pts = [0, 1, -1, 1j, -1j]
W = cp.Variable((n, n), hermitian=True); w = cp.vec(W, order='C'); R, rhs = constraint_rows(q)
cons = [W >> 0, R @ w == rhs]; t = cp.Variable(); UB = basis_B(0.0)
def out_expr(cs):
    S = np.ones((1, 1))
    for c in cs: S = np.kron(S, jdiag(c).T)
    return S
for cA in pts:
    for cB in pts:
        out = cp.reshape(link_op(out_expr([cA if s == 'A' else cB for s in sched]), q) @ w, (8, 8), order='C')
        tgt = C.switch_choi(schur_kraus(cA, Hd), schur_kraus(cB, UB))
        Y = cp.Variable((8, 8), hermitian=True); cons += [Y >> 0, Y >> (out - tgt) / 2, cp.real(cp.trace(Y)) <= t]
cp.Problem(cp.Minimize(t), cons).solve(solver="SCS", eps=1e-6, max_iters=200000)
print(json.dumps({"sched": sched, "grid_val": float(t.value)}))
Wv = W.value; np.save(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'..','data')+f'/Wgrid_{sched}.npy', Wv)
L = lambda cs: (link_op(out_expr(cs), q) @ Wv.reshape(-1)).reshape(8, 8)
cU, cUB = np.exp(1j * thA), np.exp(1j * thB)
tg = {(x, y): C.switch_choi(schur_kraus(cU if x == 'U' else 0, Hd), schur_kraus(cUB if y == 'U' else 0, UB))
      for x in 'UM' for y in 'UM'}
td = lambda X: 0.5 * np.abs(np.linalg.eigvalsh((X + X.conj().T) / 2)).sum() / 2
nA = sched.count('A'); nB = sched.count('B')
for pa in itertools.product('UM', repeat=nA):
    for pb in itertools.product('UM', repeat=nB):
        ia = iter(pa); ib = iter(pb); cs = []
        for s in sched:
            x = next(ia) if s == 'A' else next(ib); cs.append((cU if s == 'A' else cUB) if x == 'U' else 0)
        o = L(cs)
        d = {f"{x}{y}": round(td(o - tg[(x, y)]), 4) for x in 'UM' for y in 'UM'}
        print(''.join(pa), ''.join(pb), d)
