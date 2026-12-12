"""Numerical check of the bounded-Bernstein Markov lemma.

For p(x) = sum_k b_k B_{n,k}(x) with |b_k| <= 1 and |p(x)| <= eta on [0,1],
maximize p'(0) = n (b_1 - b_0) by linear programming on a dense grid.
Plain Markov allows 2 n^2 eta; the lemma claims C n eta log(1/eta).
"""
import numpy as np
from scipy.optimize import linprog
from scipy.special import gammaln

def bern_matrix(n, xs):
    k = np.arange(n + 1)
    logc = gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)
    xs = np.clip(xs, 1e-300, 1 - 1e-16)
    L = logc[None, :] + k[None, :] * np.log(xs)[:, None] + (n - k)[None, :] * np.log1p(-xs)[:, None]
    return np.exp(L)

def max_slope(n, eta, grid=4000):
    # grid dense near 0 where the action is (x ~ 1/n scale), plus uniform
    xs = np.unique(np.concatenate([np.linspace(0, 1, grid),
                                   np.geomspace(1e-6, 1, grid) ]))
    B = bern_matrix(n, xs)
    c = np.zeros(n + 1); c[1] = -1.0; c[0] = 1.0       # minimize -(b1-b0)
    # rescale b = eta * y so the LP is well conditioned: |B y| <= 1, |y| <= 1/eta
    A_ub = np.vstack([B, -B]); b_ub = np.ones(2 * len(xs))
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(-1 / eta, 1 / eta)] * (n + 1), method="highs")
    assert res.status == 0, res.message
    return -res.fun * n * eta

if __name__ == "__main__":
    print(f"{'n':>5} {'eta':>8} {'max p0':>12} {'/(n eta)':>10} {'/(n eta L)':>11} {'Markov 2n^2eta':>15}")
    for eta in [1e-2, 1e-3, 1e-4, 1e-6, 1e-8, 1e-10]:
        L = np.log(1 / eta)
        for n in [10, 20, 40, 80, 160]:
            s = max_slope(n, eta)
            print(f"{n:5d} {eta:8.0e} {s:12.4e} {s/(n*eta):10.3f} {s/(n*eta*L):11.3f} {2*n*n*eta:15.3e}")
