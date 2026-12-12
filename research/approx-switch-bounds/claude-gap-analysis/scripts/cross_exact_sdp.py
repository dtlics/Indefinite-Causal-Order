"""Axis-exactness test (write-up §10.5): QC-QC over ops a=A-store, b=B-store, A, B (fresh A before fresh B).
Cases: 0 both stores perfect; 1 A-store fully depolarized (replacement by A(I/2)); 2 B-store depolarized.
Minimax normalized-Choi trace distance to S_+[A,B] over a test set of channel pairs (SU(2)-covariant comb)."""
import sys, time, json; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import numpy as np, qcqc_su2 as Q, comb_sdp as C

def repl_choi(K):
    sigma = sum(k @ (np.eye(2) / 2) @ k.conj().T for k in K)
    return np.kron(np.eye(2), sigma)

def test_pairs(kind, seed=0):
    rng = np.random.default_rng(seed)
    H = np.array([[1, 1], [1, -1]]) / np.sqrt(2)
    if kind == "d2":
        pts = [1j, -1, 0.5j][:int(__import__("os").environ.get("NPTS","3"))]
        return [(C.xschur(a), C.zschur(b)) for a in pts for b in pts]
    pairs = [(C.xschur(1j), C.zschur(1j)), (C.xschur(-1), C.zschur(1j)), (C.xschur(0.5j), C.zschur(0)),
             (C.ampdamp(1.0), C.ampdamp(1.0, H)), (C.ampdamp(0.5), C.rot(C.Y, np.pi / 2))]
    pairs += [(C.randchan(rng), C.randchan(rng)) for _ in range(5)]
    return pairs

def build(cases, kind):
    tuples = []
    for KA, KB in test_pairs(kind):
        JA, JB = Q.choi(KA), Q.choi(KB); tgt = Q.switch_choi(KA, KB)
        for c in cases:
            a = JA if c != 1 else repl_choi(KA)
            b = JB if c != 2 else repl_choi(KB)
            tuples.append(({'a': a, 'b': b, 'A': JA, 'B': JB}, tgt))
    return tuples

if __name__ == "__main__":
    cases = [int(x) for x in sys.argv[1].split(',')]; kind = sys.argv[2]
    t0 = time.time()
    m = Q.QCQC(['a', 'b', 'A', 'B'], lambda K, k: k != 'B' or 'A' in K)
    tuples = build(cases, kind)
    val, st = Q.solve_minimax(m, tuples, eps=1e-6, max_iters=100000)
    print(json.dumps({"cases": cases, "test": kind, "tuples": len(tuples), "minimax_TD": val, "status": st, "secs": round(time.time() - t0)}), flush=True)
