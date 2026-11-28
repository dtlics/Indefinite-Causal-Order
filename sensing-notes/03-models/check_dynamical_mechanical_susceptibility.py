"""Check the rotated oscillator, a causal classical simulator and finite budgets."""

from fractions import Fraction as F
from itertools import permutations
from math import comb, cos, exp, factorial, isqrt, pi, sin, sqrt

import numpy as np


def sqrt_bounds(x, digits=18):
    unit = 10**digits
    lower = isqrt(x.numerator*unit**2 // x.denominator)
    return F(lower, unit), F(lower+1, unit)


def operator_check():
    # Rotating isotropic oscillator in units (hbar, m, omega)=(1,1,1).
    chi = pi/4
    k = sqrt(chi)
    dimension = 30
    a = np.diag(np.sqrt(np.arange(1,dimension)), 1)
    x, p = (a+a.T)/sqrt(2), (a-a.T)/(1j*sqrt(2))
    vacuum = np.eye(dimension)[:, 0]
    def kick(op):
        values, vectors = np.linalg.eigh(op)
        return (vectors*np.exp(1j*k*values)) @ vectors.conj().T
    early = kick(x)
    labels = [(n,m) for m in (0,1) for n in (0,1)]
    for sign in (-1,1):
        # At this delay positive rotation maps X_A(tau) to p_y, X_B(tau) to -p_x.
        late_ab, late_ba = kick(-sign*p), kick(sign*p)
        branch_ab = late_ab @ early @ vacuum
        branch_ba = late_ba @ early @ vacuum
        fringe = np.vdot(vacuum,branch_ab) * np.vdot(branch_ba,vacuum)
        np.testing.assert_allclose(fringe,exp(-chi)*np.exp(-1j*sign*chi),atol=3e-13)
        vectors = np.array([np.linalg.matrix_power(late_ab,m) @
                            np.linalg.matrix_power(early,n) @ vacuum for n,m in labels])
        measured = vectors @ vectors.conj().T
        for i,(n,m) in enumerate(labels):
            for j,(u,v) in enumerate(labels):
                predicted = (exp(-chi*((n-u)**2+(m-v)**2)/4) *
                             np.exp(-1j*sign*chi*(n+u)*(m-v)/2))
                np.testing.assert_allclose(measured[i,j],predicted,atol=3e-13)
    # Arbitrary finite clock and unequal kick strengths, using explicit canonical brackets.
    J = np.block([[np.zeros((2,2)),np.eye(2)],[-np.eye(2),np.zeros((2,2))]])
    early_q = np.eye(4)[:2]
    for wt,ot,ka,kb in [(1.6,.44,.93,.32),(.2,-.07,.2,1.1),(2.3,1.22,-.66,1.53)]:
        R = np.array([[cos(ot),sin(ot)],[-sin(ot),cos(ot)]])
        late_q = R @ np.c_[cos(wt)*np.eye(2),sin(wt)*np.eye(2)]
        K = early_q @ J @ late_q.T
        ell = [-kb*early_q[1],-ka*late_q[0],kb*late_q[1],ka*early_q[0]]
        pair_sum = sum(v @ J @ w for i,v in enumerate(ell) for w in ell[i+1:])
        formula = ka**2*K[0,0]-kb**2*K[1,1]+ka*kb*(K[1,0]-K[0,1])
        assert np.isclose(pair_sum,formula)


def integer_det(matrix):
    """Real part of the determinant of a Hermitian matrix of Gaussian integers."""
    n = len(matrix)
    total = [0,0]
    for order in permutations(range(n)):
        real, imag = 1,0
        for i,j in enumerate(order):
            x,y = matrix[i][j]
            real,imag = real*x-imag*y,real*y+imag*x
        inversions = sum(a>b for i,a in enumerate(order) for b in order[i+1:])
        s = (-1)**inversions
        total[0] += s*real
        total[1] += s*imag
    assert total[1] == 0
    return total[0]


def program_certificate():
    # Outward rational enclosures for .05 exp(-pi/16), sin/cos(pi/8), and sin(pi/4).
    x0,x1 = F(3141592653589793,10**15*16), F(3141592653589794,10**15*16)
    def exponential_sum(x, degree):
        return sum((-x)**k/factorial(k) for k in range(degree+1))
    lo,hi = exponential_sum(x1,15)/20, exponential_sum(x0,14)/20
    q0,q1 = sqrt_bounds(F(1,2))
    cos1 = sqrt_bounds((1+q0)/2)[0], sqrt_bounds((1+q1)/2)[1]
    sin1 = sqrt_bounds((1-q1)/2)[0], sqrt_bounds((1-q0)/2)[1]
    trig_cos = [(F(1),F(1)),cos1,(q0,q1)]
    trig_sin = [(F(0),F(0)),sin1,(q0,q1)]
    labels = [(n,m) for m in (0,1) for n in (0,1)]
    t,scale = F(2908,100000),10**8
    rounded = []
    for n,m in labels:
        row = []
        for u,v in labels:
            power, index = abs(n-u)+abs(m-v), (n+u)*(m-v)
            cc,ss = trig_cos[abs(index)],trig_sin[abs(index)]
            re = (lo**power*cc[0],hi**power*cc[1])
            im = (lo**power*ss[0]/t,hi**power*ss[1]/t)
            if index < 0:
                im = -im[1],-im[0]
            parts = []
            for left,right in (re,im):
                middle = round(scale*(left+right)/2)
                assert abs(middle-scale*left) < 1 and abs(middle-scale*right) < 1
                parts.append(middle)
            row.append(tuple(parts))
        rounded.append(row)
    # Subtract 10^-6 I. Each row-sum rounding error is below 8e-8.
    for i in range(4):
        z,_ = rounded[i][i]
        rounded[i][i] = (z-scale//10**6,0)
    minors = [integer_det([row[:j] for row in rounded[:j]]) for j in range(1,5)]
    assert all(d > 0 for d in minors)
    margin = float(F(minors[-1],scale**4))
    assert (lo*q0 > F(290523,10**7)
            and hi*q1 < F(290524,10**7))
    return float(t), margin


def majority_error(shots, bias):
    """Exact odd-shot majority error for a rational bias."""
    assert shots % 2 == 1
    p = (1+bias)/2
    a, total = p.numerator,p.denominator
    b = total-a
    term = b**shots
    numerator = term
    for k in range(shots//2):
        term, rem = divmod(term*(shots-k)*a,(k+1)*b)
        assert rem == 0
        numerator += term
    return F(numerator,total**shots)


def finite_checks():
    t,det = program_certificate()
    floor = F(1,20)
    # t is rounded upwards, giving the classical simulator additional information.
    assert majority_error(3197,F(2908,100000)) > floor
    assert majority_error(3199,F(2908,100000)) < floor
    assert majority_error(3205,F(290523,10**7)) < floor
    # Lower bounds on the raw revival contrast, including the optional external losses.
    y = F(3141592653589794,4*10**15)
    exp_lower = sum((-y)**i/factorial(i) for i in range(16))
    bias_lower = exp_lower*sqrt_bounds(F(1,2))[0]
    assert bias_lower > F(3223969,10**7)
    assert majority_error(25,F(3223969,10**7)) < floor
    assert majority_error(43,F(3223969,10**7)*F(85,100)*F(90,100)) < floor
    assert majority_error(7,F(290523,10**7)*20) < floor
    zero_point = sqrt(1.054571817e-34/(2*1e-11*2*pi*100000))
    optical_product = 4*pi*zero_point/1.064e-6
    assert 3.4e-8 < optical_product < 3.5e-8
    print(f"causal simulator bit bias {t:.5f}, rounded shifted determinant {det:.9f}")
    print("95% sign decision: 25 switched (43 with .85 throughput and .90 visibility); "
          "3199 <= optimal fixed-clock ordinary packets <= 3205 at .05 local reference visibility")
    print(f"ordinary simulator error at 3197/3198 shots: {float(majority_error(3197,F(2908,100000))):.9f}")


if __name__ == "__main__":
    operator_check()
    finite_checks()
