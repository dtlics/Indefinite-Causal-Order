"""Per-(X,Y) reduction of the axis-exactness test (section 10.7).
If a 4-op comb (stores a,b; fresh A before fresh B) were axis-exact, then plugging
unitaries X into store a and Y into store b gives a fixed-order comb Z->T that is
exact for the switch on the cross {(Z,Y): Z unitary} u {(X,T): T unitary}.
This script minimizes the worst error of a fixed-order comb on such a cross."""
import numpy as np, sys, json
from scipy.stats import unitary_group
sys.path.insert(0, '.')
import comb_sdp as C

def rotU(axis, th): return np.cos(th/2)*C.I2 - 1j*np.sin(th/2)*axis
def cross_pairs(Xu, Yu, n=8, seed=1):
    rng = np.random.default_rng(seed)
    Us = [C.I2, C.X, C.Y, C.Z, rotU(C.X, 1.0), rotU(C.Z, 0.7)] + \
         [unitary_group.rvs(2, random_state=int(rng.integers(1e9))) for _ in range(n)]
    return [([U], [Yu]) for U in Us] + [([Xu], [U]) for U in Us]

if __name__ == "__main__":
    out = {}
    tests = {"I,I": (C.I2, C.I2), "I,Z": (C.I2, C.Z), "X,Z": (C.X, C.Z),
             "Rx(1),Rz(0.7)": (rotU(C.X,1.0), rotU(C.Z,0.7)),
             "Rx(0.3),I": (rotU(C.X,0.3), C.I2)}
    for name, (Xu, Yu) in tests.items():
        v, _ = C.solve(['A','B'], cross_pairs(Xu, Yu))
        out[name] = float(v); print(name, v, flush=True)
    json.dump(out, open('cross_fo.out','w'), indent=1)
