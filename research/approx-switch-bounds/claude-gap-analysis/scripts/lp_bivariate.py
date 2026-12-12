"""Bivariate check: max d^2 r/dxdy at (0,0) for bidegree (n,n) polynomials with
Bernstein coefficients |c_ab|<=1 and |r|<=eta on [0,1]^2 (grid). Compare with
Markov^2 (4 n^4 eta) and the lemma's n^2 eta log^2(1/eta)."""
import numpy as np
from scipy.optimize import linprog
from lp_bernstein_markov import bern_matrix

def max_mixed(n, eta, g=120):
    xs = np.unique(np.concatenate([np.linspace(0, 1, g), np.geomspace(1e-5, 1, g)]))
    B = bern_matrix(n, xs)
    A = np.kron(B, B)                      # rows: (x_i, y_j), cols: (a, b)
    m = n + 1
    c = np.zeros(m * m)
    c[1 * m + 1] = -1; c[1 * m + 0] = 1; c[0 * m + 1] = 1; c[0] = -1
    res = linprog(c, A_ub=np.vstack([A, -A]), b_ub=np.ones(2 * A.shape[0]),
                  bounds=[(-1 / eta, 1 / eta)] * (m * m), method="highs")
    assert res.status == 0, res.message
    return -res.fun * n * n * eta

if __name__ == "__main__":
    print(f"{'n':>4} {'eta':>7} {'max':>11} {'/(n^2 eta L)':>13} {'/(n^2 eta L^2)':>15} {'4n^4 eta':>10}")
    for eta in [1e-3, 1e-5]:
        L = np.log(1 / eta)
        for n in [6, 12, 24, 36]:
            s = max_mixed(n, eta)
            print(f"{n:4d} {eta:7.0e} {s:11.4e} {s/(n*n*eta*L):13.3f} {s/(n*n*eta*L*L):15.3f} {4*n**4*eta:10.2e}", flush=True)
