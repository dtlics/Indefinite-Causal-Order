"""Check parity-correlation information bounds, gauges and ordinary readout with NumPy.

Run this file with Python 3.10+ and NumPy. The two-output toy strategy
validates the block algebra. The single-Weyl-cell gauge is derived in the
linked phase_mixture.tex.
"""
from itertools import product
from math import asin, ceil, comb, pi, sqrt

import numpy as np


def one_cell(d):
    lam = 2 / ((d-2)**2-2)
    gamma = (d-1)/((d-2)**2*(d+1)) + lam**2/(2*(1+sqrt(1-lam**2)))
    cap = (4*d*(d+1) + d*d*sqrt(d*d-1))/((d*d-1)*(d*d-4))
    return gamma, min(1.0, cap)


def paired_strings(r):
    for value in range(2**r):
        other = (2**r - 1) ^ value
        if value < other:
            hi, lo = sorted([value, other], key=lambda x: (-x.bit_count(), x))
            yield hi, lo


def cost(d, r, theta):
    gamma, cap = one_cell(d)
    coefficient = sum(gamma**hi.bit_count() for hi, _ in paired_strings(r))
    closed = sum(comb(r, h)*gamma**h for h in range(r//2+1, r+1))
    if r % 2 == 0:
        closed += .5*comb(r, r//2)*gamma**(r//2)
    assert abs(coefficient-closed) < 1e-12*max(1,closed)
    info_lower = ceil(asin(1/3)**2/(closed*asin(abs(theta))**2))
    norm_lower = ceil(2/(3*abs(theta)*cap**r))
    return info_lower, norm_lower


def tensor_word(zero, one, value, r):
    out = np.ones(1)
    for j in range(r):
        out = np.kron(out, one if value & (1 << j) else zero)
    return out


def outer(u, v=None):
    if v is None:
        v = u
    return np.outer(u, v.conj())


def toy_purification(r, theta):
    # Two messages, each one qubit. Both one-output partial traces of
    # |11><00| vanish. Sign-dependent preparations remain normalized.
    g = .024
    zero = sqrt(1-g)*np.array([1, 0, 0, 0])
    one = 1j*sqrt(g)*np.array([0, 0, 0, 1])
    avg = outer(zero)+outer(one)
    contrast = outer(zero,one)+outer(one,zero)
    words = [tensor_word(zero, one, b, r) for b in range(2**r)]
    shape = (4**r,4**r)
    state, deriv, cross, metric, metric_direct = [np.zeros(shape, dtype=complex) for _ in range(5)]
    expected = np.ones((1,1))
    signal = np.ones((1,1))
    for _ in range(r):
        expected = np.kron(expected, avg)
        signal = np.kron(signal, contrast)
    for hi, lo in paired_strings(r):
        high, low = words[hi], words[lo]
        l1, l2 = low+theta*high, sqrt(1-theta**2)*high
        d1, d2 = high, -theta*high/sqrt(1-theta**2)
        state += outer(l1)+outer(l2)
        deriv += outer(d1,l1)+outer(l1,d1)+outer(d2,l2)+outer(l2,d2)
        cross += outer(d1,l1)+outer(d2,l2)
        metric += outer(d1)+outer(d2)
        metric_direct += outer(high)/(1-theta**2)
    np.testing.assert_allclose(state, expected+theta*signal, atol=1e-14)
    np.testing.assert_allclose(deriv, signal, atol=1e-14)
    np.testing.assert_allclose(metric, metric_direct, atol=1e-14)
    nlegs = 2*r
    for port in range(nlegs):
        contraction = np.trace(cross.reshape([2]*(2*nlegs)), axis1=port, axis2=nlegs+port)
        np.testing.assert_allclose(contraction, 0, atol=1e-14)
    bound = sum(g**hi.bit_count() for hi,_ in paired_strings(r))/(1-theta**2)
    assert .999999*metric.trace().real <= bound


def test_readout(r, d, theta):
    tau, c = 1/(2*d*d), 1/(2*d)
    D = np.diag([1-tau, tau])
    X = np.array([[0,1],[1,0]])
    null = np.ones((1,1))
    parity = np.ones((1,1))
    for _ in range(r):
        null, parity = np.kron(null,D), np.kron(parity,X)
    alternatives = np.zeros_like(null)
    for signs in product((-1,1),repeat=r):
        op = np.ones((1,1))
        for s in signs:
            op = np.kron(op,D+s*c*X)
        alternatives += ((1+theta*np.prod(signs))/2**r)*op
    np.testing.assert_allclose(alternatives, null+theta*c**r*parity, atol=5e-14)
    m = r//2
    p = lambda j: (1-tau)**(r-j)*tau**j
    weights = {m, r-m}
    indices = [i for i in range(2**r) if i.bit_count() in weights]
    pred_accept = comb(r,m)*sum(p(j) for j in weights)
    pred_mean = theta*c**r*(1 if r%2==0 else 2)/sum(p(j) for j in weights)
    accepted = alternatives[np.ix_(indices,indices)]
    proj = parity[np.ix_(indices,indices)]
    np.testing.assert_allclose(accepted.trace(), pred_accept, rtol=1e-11)
    np.testing.assert_allclose((proj@accepted).trace().real/pred_accept, pred_mean, rtol=1e-10)
    f_all = sum(4*c**(2*r)/(p(hi.bit_count())+p(lo.bit_count())) for hi,lo in paired_strings(r))
    f_middle = pred_accept*(pred_mean/theta)**2
    assert f_all >= f_middle*(1-1e-12)


def general_mixture_check():
    from fractions import Fraction as F
    from math import prod

    r = 5
    terms = {(0,1,2):F(1,2), (1,2,3):F(-3,4), (0,1,2,3,4):F(1,8)}
    scale = sum(abs(v) for v in terms.values())
    kept = (0,1,2)
    for theta in [F(1,9), -1/scale, 1/scale]:
        marginal = {}
        for s in product((-1,1), repeat=r):
            parity = lambda indices: prod(s[i] for i in indices)
            density = (1 + theta*sum(v*parity(t) for t,v in terms.items())) / 2**r
            mixture = sum(abs(v)/scale * (1+theta*scale*(1 if v>0 else -1)*parity(t))
                          for t,v in terms.items()) / 2**r
            assert density == mixture and density >= 0
            label = tuple(s[i] for i in kept)
            marginal[label] = marginal.get(label, 0) + density
        assert sum(marginal.values()) == 1
        for label, mass in marginal.items():
            assert mass == (1+theta*terms[kept]*prod(label))/2**len(kept)



if __name__ == "__main__":
    general_mixture_check()
    for order in range(1,5):
        toy_purification(order, .39)
        test_readout(order, 8, .72)
    for dimension, order in [(8,3),(16,3),(16,4),(64,3),(64,4)]:
        first, second = cost(dimension,order,1)
        print(f"d={dimension:2d}, r={order}: information >= {first:,} blocks; sign norm >= {second:,} blocks")
    assert cost(64,3,1)[0] == 245258
    assert cost(16,4,1)[1] == 15838
    print("Kraus reconstruction, both output traces, metric and weight-readout checks passed.")

