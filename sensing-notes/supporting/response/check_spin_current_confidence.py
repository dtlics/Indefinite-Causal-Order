"""Verify a three-outcome chronological spin-one receiver. Requires NumPy."""
from fractions import Fraction as F
from itertools import product
from math import factorial
from pathlib import Path

import numpy as np
from check_spin_current_axis import certify_positive


DEN = 18_000_000
ROOT = (F("1.7320508075688"), F("1.7320508075690"))
PI = (F("3.1415926535897"), F("3.1415926535899"))
ZEROS = (F(0), F(0))


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def minus(a, b):
    return a[0]-b[1], a[1]-b[0]


def times(a, b):
    candidates = [x*y for x in a for y in b]
    return min(candidates), max(candidates)


def point(x):
    return F(x), F(x)


def rounded(interval):
    scale = 10**12
    return F((interval[0]*scale).__floor__(), scale), F((interval[1]*scale).__ceil__(), scale)


def exponential_decay(x):
    assert 0 <= x <= 1
    lo = sum((-x)**n/factorial(n) for n in range(12))
    return rounded((lo, lo+x**12/factorial(12)))


def trig(x, start):
    assert 0 <= x <= 1
    hi = sum((-1)**j*x**(2*j+start)/factorial(2*j+start) for j in range(7))
    return hi-x**(14+start)/factorial(14+start), hi


def sin_interval(a):
    return rounded((trig(a[0], 1)[0], trig(a[1], 1)[1]))


def cos_interval(a):
    return rounded((trig(a[1], 0)[0], trig(a[0], 0)[1]))


def causal_and_covariant(x, re, im):
    assert x.shape == (27, 27) and re.shape == im.shape == (81, 81)
    assert np.array_equal(x.reshape(9, 3, 9, 3).trace(axis1=1, axis2=3), np.eye(9)*int(DEN//3))
    certify_positive(re, im)
    certify_positive(np.kron(x, np.eye(3, dtype=np.int64))-2*re)
    # Physical rotations are real in Cartesian coordinates. Lie generators
    # commute with every outcome, so every axis has the same probabilities.
    for i, j in ((0, 1), (0, 2), (1, 2)):
        gen = np.zeros((3, 3), dtype=np.int64)
        gen[i, j], gen[j, i] = 1, -1
        for a in (x, re, im):
            n = 3 if len(a) == 27 else 4
            g = np.zeros_like(a)
            for leg in range(n):
                g += np.kron(np.kron(np.eye(3**leg, dtype=np.int64), gen), np.eye(3**(n-leg-1), dtype=np.int64))
            assert np.array_equal(g@a, a@g)


def choi_components():
    # Each triple encodes 4J=A+sqrt(3)B+iC for a z-axis channel.
    cross = np.array([[0,-1,0],[1,0,0],[0,0,0]], dtype=np.int64)
    ell = np.diag([-1,-1,2])
    zero = np.zeros((9,9), dtype=np.int64)
    clock = (np.outer(ell,ell)+3*np.outer(cross,cross),
             np.outer(ell,cross)+np.outer(cross,ell), zero)
    proj = [(np.diag([1,1,0]), -cross), (np.diag([0,0,2]), 0*cross), (np.diag([1,1,0]), cross)]
    result = [clock]
    for n in range(3):
        rr, ii = zero.copy(), zero.copy()
        for j, (a,b) in enumerate(proj):
            c,d = proj[(j+n)%3]
            rr += np.kron(a,c)+np.kron(b,d)
            ii += np.kron(a,d)-np.kron(b,c)
        result.append((rr,zero,ii))
    return result


def payoff_tables(re, im):
    channels = choi_components()
    tables = []
    for sign in (1, -1):
        table = []
        for (a,b,c),(d,e,f) in product(channels, repeat=2):
            rat_real = np.kron(a,d)+3*np.kron(b,e)-np.kron(c,f)
            rat_imag = np.kron(a,f)+np.kron(c,d)
            root_real = np.kron(a,e)+np.kron(b,d)
            root_imag = np.kron(b,f)+np.kron(c,e)
            rat = int(np.sum(re*rat_real+sign*im*rat_imag))
            rad = int(np.sum(re*root_real+sign*im*root_imag))
            pair = rounded(plus(point(F(rat,16*DEN)), times(point(F(rad,16*DEN)), ROOT)))
            assert 0 <= pair[0] <= pair[1] <= 1
            table.append(pair)
        tables.append(table)
    return tables


def probabilities(t, cos_phi, direction):
    # A window with s*t=.30 has angular half-width pi/18.
    angle = times(PI, point(t/F("5.4")))
    sinc = times(sin_interval(angle), (1/angle[1],1/angle[0]))
    phase = rounded(times(times(ROOT,point(F(".4")*t)),times(sinc,cos_phi)))
    co, si = cos_interval(phase), sin_interval(phase)
    decay, empty = exponential_decay(3*t/2), exponential_decay(t)
    middle = minus(point(1),times(decay,co))
    odd = times(decay,times(ROOT,si))
    p0 = times(point(F(1,3)), plus(point(1), times(point(2),times(decay,co))))
    pp, pm = (times(point(F(1,3)), val) for val in (plus(middle,odd),minus(middle,odd)))
    weights = [empty,minus(p0,empty),pp,pm] if direction==1 else [empty,minus(p0,empty),pm,pp]
    return [rounded((max(F(0),lo),min(F(1),hi))) for lo,hi in weights]


def counts_success(n, right, wrong):
    scale = 1_000_000
    a,b = int(right*scale), (wrong*scale).__ceil__()
    weights = {0:1}
    for _ in range(n):
        nxt = {}
        for count, mass in weights.items():
            for step, p in ((1,a),(-1,b),(0,scale-a-b)):
                nxt[count+step] = nxt.get(count+step,0)+mass*p
        weights = nxt
    return F(sum(v*(2 if k>0 else int(k==0)) for k,v in weights.items()),2*scale**n)


def main():
    assert ROOT[0]**2 < 3 < ROOT[1]**2
    with np.load(Path(__file__).with_name("spin-current-confidence-tester.npz"),allow_pickle=False) as data:
        x,re,im = (data[k].astype(np.int64) for k in ("X","Ere","Eim"))
    causal_and_covariant(x,re,im)
    tables = payoff_tables(re,im)
    endpoint = cos_interval(times(PI,point(F(1,18))))[0]
    passes = []
    intervals = 24
    for k in range(intervals):
        phase = (endpoint+(1-endpoint)*k/intervals, endpoint+(1-endpoint)*(k+1)/intervals)
        site_a,site_b = probabilities(F(".38"),phase,1), probabilities(F(".002"),phase,-1)
        weights = [times(a,b) for a,b in product(site_a,site_b)]
        p = [tuple(sum(v) for v in zip(*(times(w,g) for w,g in zip(weights,t)))) for t in tables]
        passes.append([counts_success(n,p[0][0],p[1][1]) for n in (34,55)])
    low90,low95 = (min(v) for v in zip(*passes))
    print("Worst-phase ordinary lower at 34 and 55 packets:",float(low90),float(low95))
    assert low90 > F(".90") and low95 > F(".95")


if __name__ == "__main__":
    main()
