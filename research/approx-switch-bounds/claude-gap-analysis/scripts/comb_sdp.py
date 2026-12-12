"""Minimax SDP for definite-order QC-CC combs simulating the fixed-control
switch S_+ (control |+>) on qubits, over a finite test set of channel pairs.
Error metric: trace distance between normalized Choi states (a lower bound on
the half-diamond error). Ordering of the comb: P, I1, O1, ..., Iq, Oq, F (F = C x T).
"""
import numpy as np, cvxpy as cp, itertools, sys, json, time

I2 = np.eye(2); X = np.array([[0,1],[1,0]],complex); Y = np.array([[0,-1j],[1j,0]]); Z = np.diag([1.,-1]).astype(complex)
plus = np.array([1,1])/np.sqrt(2); ket0=np.array([1,0.]); ket1=np.array([0,1.])

def choi(kraus):           # unnormalized Choi on (in, out), J = sum |i><j| (x) K|i><j|K^+
    J = np.zeros((4,4),complex)
    for K in kraus:
        v = np.zeros(4,complex)
        for i in range(2): v += np.kron(np.eye(2)[i], K[:,i])
        J += np.outer(v, v.conj())
    return J

def switch_choi(KA, KB):   # Choi of S_+ : P(2) -> C(2) x T(2)
    J = np.zeros((8,8),complex)
    for A in KA:
        for B in KB:
            W = (np.kron(ket0[:,None], B@A) + np.kron(ket1[:,None], A@B))/np.sqrt(2)   # (C T) x T_in
            v = np.zeros(8,complex)
            for i in range(2): v += np.kron(np.eye(2)[i], W[:,i])
            J += np.outer(v, v.conj())
    return J

# ---- channel families (Kraus lists) ----
def xschur(a):   # multiplies X-basis off-diagonal by a (|a|<=1): mixture of rotations about X
    H = np.array([[1,1],[1,-1]])/np.sqrt(2)
    r, th = abs(a), np.angle(a)
    D = lambda ph: np.diag([1, np.exp(1j*ph)])
    # a = r e^{i th} = p e^{i(th+al)} + (1-p) e^{i(th-al)} with p=1/2, cos(al)=r
    al = np.arccos(np.clip(r,-1,1))
    return [np.sqrt(.5)*H@D(th+al)@H, np.sqrt(.5)*H@D(th-al)@H]
def zschur(b):
    r, th = abs(b), np.angle(b); al = np.arccos(np.clip(r,-1,1))
    return [np.sqrt(.5)*np.diag([1,np.exp(1j*(th+al))]), np.sqrt(.5)*np.diag([1,np.exp(1j*(th-al))])]
def ampdamp(g, U=I2):
    K0 = np.array([[1,0],[0,np.sqrt(1-g)]]); K1 = np.array([[0,np.sqrt(g)],[0,0]])
    return [U@K0@U.conj().T, U@K1@U.conj().T]
def rot(axis, th): return [np.cos(th/2)*I2 - 1j*np.sin(th/2)*axis]
def randchan(rng, r=2):
    G = rng.normal(size=(2*r,2))+1j*rng.normal(size=(2*r,2)); Q,_ = np.linalg.qr(G)
    return [Q[2*k:2*k+2,:] for k in range(r)]

def comb_constraints(W, q, sched_dims=None):
    cons = [W >> 0]
    dims = [2] + [2]*(2*q) + [4]
    cur = W; curdims = dims
    # trace F: Tr_F W = W_q (x) I_{Oq}
    for k in range(q, 0, -1):
        red = cp.partial_trace(cur, curdims, axis=len(curdims)-1)      # trace last (F or I_{k+1} level)
        n = int(np.prod(curdims[:-2]))
        Wk = cp.Variable((n, n), hermitian=True)
        cons.append(red == cp.kron(Wk, np.eye(2)))
        cur = Wk; curdims = curdims[:-2]
    cons.append(cp.partial_trace(cur, curdims, axis=1) == np.eye(2))   # Tr_{I1} W1 = I_P
    return cons

def link(W, q, chans):   # chans: list of q Choi matrices (in,out) for slots in order
    Xs = chans[0].T
    for J in chans[1:]: Xs = np.kron(Xs, J.T)
    M = np.kron(np.eye(2), np.kron(Xs, np.eye(4)))
    return cp.partial_trace(W @ M, [2, 4**q, 4], axis=1)

def solve(sched, pairs, solver="SCS", verbose=False):
    q = len(sched); D = 2*4**q*4
    W = cp.Variable((D, D), hermitian=True)
    cons = comb_constraints(W, q); t = cp.Variable()
    for KA, KB in pairs:
        JA, JB = choi(KA), choi(KB)
        out = link(W, q, [JA if s=='A' else JB for s in sched]) / 2
        tgt = switch_choi(KA, KB) / 2
        Yv = cp.Variable((8,8), hermitian=True)
        cons += [Yv >> 0, Yv - (out - tgt) >> 0, cp.real(cp.trace(Yv)) <= t]
    prob = cp.Problem(cp.Minimize(t), cons)
    prob.solve(solver=solver, verbose=verbose, **({"eps": 1e-6, "max_iters": 20000} if solver=="SCS" else {}))
    return t.value, W.value

def d2_pairs(nr=3, nth=6):
    pts = [0j]
    for r in np.linspace(1/nr, 1, nr):
        for th in np.linspace(0, 2*np.pi, nth, endpoint=False): pts.append(r*np.exp(1j*th))
    return [(xschur(a), zschur(b)) for a in pts for b in pts]

def general_pairs(seed=0, n=40):
    rng = np.random.default_rng(seed)
    H = np.array([[1,1],[1,-1]])/np.sqrt(2); S = np.diag([1,1j])
    fam = [ampdamp(1.0), ampdamp(0.5), ampdamp(1.0,H), ampdamp(0.5,H@S), rot(X,np.pi/2), rot(Z,np.pi/2), rot(Y,np.pi/3),
           xschur(0.5j), zschur(-0.5j), [I2]]
    fam += [randchan(rng) for _ in range(6)]
    pairs = [(A,B) for A in fam for B in fam]
    idx = rng.choice(len(pairs), size=min(n, len(pairs)), replace=False)
    return [pairs[i] for i in idx]

if __name__ == "__main__":
    which = sys.argv[1]; sched = sys.argv[2]
    pairs = d2_pairs() if which == "d2" else general_pairs()
    t0 = time.time(); val, _ = solve(sched, pairs)
    print(json.dumps({"family": which, "schedule": sched, "pairs": len(pairs), "minimax_choi_TD": val, "secs": round(time.time()-t0,1)}))
