"""Finite sign discrimination for the extracted rotation channel. Requires NumPy.

Floating SVD proposes a measurement. Rational/integer arithmetic certifies its
feasibility, its score, and the precision of the physical constants.
"""
from fractions import Fraction as F
from math import comb, exp, isqrt, pi, sin, sqrt

import numpy as np


MATRIX_SCALE = 10**13
WITNESS_SCALE = 10**10
R = F(455938127766, 10**12)


def atan_interval(x, terms):
    partial = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(terms))
    other = partial + (-1)**terms * x**(2*terms+1) / (2*terms+1)
    return min(partial, other), max(partial, other)


def certified_r():
    # Machin's identity and alternating Taylor enclosures for exp(-pi/4).
    a, b = atan_interval(F(1, 5), 13)
    c, d = atan_interval(F(1, 239), 4)
    lo, hi = 4*a-d, 4*b-c
    def series(x, terms):
        term = F(1)
        total = term
        for j in range(1, terms+1):
            term *= -x/j
            total += term
        return total
    assert 0 < lo < hi < 1
    lower, upper = series(hi, 19), series(lo, 20)
    assert R - F(1, 10**12) < lower <= upper < R + F(1, 10**12)


def amplitudes(n, design):
    if design == "balanced":
        return [F(1)]*(n+1)
    if design == "three products":
        assert n == 23
        q = F(3, 2)
        return [F(15, 2) + q**(w-11) + q**(12-w) for w in range(n+1)]
    assert design == "Gaussian"
    grid = 10**10
    result = []
    for w in range(n+1):
        x = F(9, 20)*F((2*w-n)**2, 4*n)
        term = F(1)
        total = term
        for j in range(1, 37):
            term *= x/j
            total += term
        # Positive tail starting at j=37, with successive ratios <=x/38.
        tail = term*x/37/(1-x/38)
        entry = F((total*grid).__floor__(), grid)
        assert 1 <= entry <= total and total + tail - entry < F(2, grid)
        result.append(entry)
    return result


def block_integers(n, weights):
    # Output is the imaginary part of rho_+ - rho_-, including multiplicity.
    # Each exact entry differs from this integer / MATRIX_SCALE by < 1/SCALE.
    powers = [R**k for k in range(n+1)]
    denom = sum(comb(n, w)*x*x for w, x in enumerate(weights))
    for ell in range(n//2+1):
        length = n-2*ell
        size = length+1
        multiplicity = comb(n, ell) - (comb(n, ell-1) if ell else 0)
        prefix = 2*multiplicity*(1-R*R)**ell / denom
        mat = [[0]*size for _ in range(size)]
        for u in range(size):
            for v in range(u):
                phase = (u-v) % 8
                if phase in (0, 4):
                    continue
                kernel = sum(comb(u, h)*comb(length-u, v-h)*powers[u+v-2*h]
                             for h in range(max(0, u+v-length), v+1))
                coefficient = prefix * weights[ell+u]*weights[ell+v]*kernel
                sine_squared = F(1, 2) if phase % 2 else F(1)
                square = (coefficient*MATRIX_SCALE)**2 * sine_squared * F(
                    comb(length, u), comb(length, v))
                entry = isqrt(square.numerator // square.denominator)
                mat[u][v] = entry if phase < 4 else -entry
                mat[v][u] = -mat[u][v]
        yield mat


def trace_witness(mat):
    # With Delta=iA, the Hermitian observable iW gives score <W,A>_F.
    a = np.asarray(mat, dtype=float)/MATRIX_SCALE
    left, singular, right = np.linalg.svd(a)
    polar = left @ right
    proposed = np.rint(polar*WITNESS_SCALE).astype(np.int64).tolist()
    size = len(proposed)
    gram = [[sum(proposed[k][i]*proposed[k][j] for k in range(size)) for j in range(size)]
            for i in range(size)]
    row_bound = max(sum(map(abs, row)) for row in gram)
    root = max(1, isqrt(row_bound)+1)
    assert root**2 >= row_bound  # proposed/root is a contraction.
    # Its real skew part is also a contraction, including in odd dimensions.
    q = [[proposed[i][j]-proposed[j][i] for j in range(size)] for i in range(size)]
    den = 2*root
    value = sum(q[i][j]*mat[i][j] for i in range(size) for j in range(size))
    rounding = sum(abs(x) for row in q for x in row)
    lower = F(value-rounding, den*MATRIX_SCALE)
    # Conversely, split a rational approximation into rank-one matrices. The
    # sum of their nuclear norms plus the entrywise residual bounds ||A||_1.
    scale = WITNESS_SCALE
    ul = np.rint(left.T*scale).astype(np.int64).tolist()
    vr = np.rint(right*scale).astype(np.int64).tolist()
    s = np.rint(singular*scale).astype(np.int64).tolist()
    rank_cost = sum(abs(s[k])*(1+isqrt(sum(x*x for x in ul[k])))*
                    (1+isqrt(sum(x*x for x in vr[k]))) for k in range(size))
    residual = 0
    for i in range(size):
        for j in range(size):
            approx = sum(s[k]*ul[k][i]*vr[k][j] for k in range(size))
            residual += abs(mat[i][j]*scale**3-approx*MATRIX_SCALE)
    upper = (F(rank_cost, scale**3) + F(residual, MATRIX_SCALE*scale**3)
             + F(size**2, MATRIX_SCALE))
    return float(singular.sum()), lower, upper


def helstrom(n, design):
    norm = 0.
    lower = F(0)
    upper = F(0)
    for mat in block_integers(n, amplitudes(n, design)):
        numerical, score, cap = trace_witness(mat)
        norm += numerical
        lower += score
        upper += cap
    # n-slot hybrid for |r-R|<1e-12 and Gaussian normalized-input distance
    # <= 2*(2e-10) (each original unnormalized vector has norm at least one).
    allowance = F(n, 10**12) + (F(4, 10**10) if design == "Gaussian" else 0)
    upper_error = F(1, 2)-lower/4 + allowance
    lower_error = F(1, 2)-upper/4 - allowance
    return .5-norm/4, lower_error, upper_error


def majority_error(n, bias):
    p = (1+bias)/2
    prob = sum(comb(n,k)*p**k*(1-p)**(n-k) for k in range((n+1)//2))
    if n % 2 == 0:
        prob += comb(n, n//2)*(p*(1-p))**(n//2)/2
    return prob


def main():
    certified_r()
    # At chi=pi/4 the squared extremal-coin bias is r^2/(2-r^2).
    # .341 is an exact upper bound, so it gives the observer extra information.
    r_upper = R+F(1, 10**12)
    bias_upper = F(341, 1000)
    assert r_upper**2 / (2-r_upper**2) < bias_upper**2
    assert majority_error(22, bias_upper) > F(1, 20)
    r = exp(-pi/4)
    contrast = r*sin(pi/4)
    assert majority_error(24, contrast) > .05 > majority_error(25, contrast)
    print(f"22 adaptive uses, latent-coin error floor: "
          f"{majority_error(22, contrast/sqrt(1-contrast**2)):.11f}")
    for n, design in [(23, "balanced"), (24, "balanced"), (23, "Gaussian"),
                      (23, "three products")]:
        err, lower, upper = helstrom(n, design)
        print(f"{n:2d} {design:14s} joint error {err:.11f}, "
              f"certified interval [{float(lower):.11f}, {float(upper):.11f}]")
        if design != "balanced":
            assert upper < F(1, 20)
        if n == 24:
            assert upper < F(49, 1000)
        if n == 23 and design == "balanced":
            assert lower > F(1, 20)
    print(f"25 single Y readouts, majority error: {majority_error(25, contrast):.11f}")


if __name__ == "__main__":
    main()
