"""Stationary two-device search. Exact numerical decisions and Pauli-twirl checks."""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt

import numpy as np


def paulis(k):
    base = [np.eye(2), np.array([[0,1],[1,0]]), np.array([[0,-1j],[1j,0]]), np.diag([1,-1])]
    group = []
    for word in product(base, repeat=k):
        mat = np.array([[1.+0j]])
        for bit in word:
            mat = np.kron(mat, bit)
        group.append(mat)
    return group


def check_maps():
    rng = np.random.default_rng(8604)
    ps = paulis(2)
    d, mem = 4, 3
    one, eye = np.eye(d), np.eye(mem)
    z, g = ps[4], ps[12]
    v = 1j*z@g
    C = [c for c in ps if np.allclose(z@c,c@z)]
    assert len(C) == d*d//2
    K = rng.standard_normal((d*mem,d*mem))+1j*rng.standard_normal((d*mem,d*mem))
    K /= np.linalg.norm(K, 2)
    def kcoef(t):
        block = (np.kron(t,eye)@K).reshape(d,mem,d,mem)
        return np.trace(block,axis1=0,axis2=2)/d
    k0 = kcoef(one)
    total = sum(kcoef(t).conj().T@kcoef(t) for t in ps[1:])/(d*d-1)
    assert np.linalg.eigvalsh(np.eye(mem)/(d*d-1)-total).min() >= -1e-13
    for sign in (-1,1):
        u = sign*0.79
        r = np.cos(u/2)*one+1j*np.sin(u/2)*g
        w = z@(r@r)
        wm = z@w@z
        data = [(r@z@c@r, r.conj().T@c.conj().T@r.conj().T) for c in C]
        for a,b in data:
            assert np.allclose(b@a,w) and np.allclose(a@b,wm)
        for rev, adj in product((False,True),repeat=2):
            maps = []
            for a,b in data:
                first, second = (b,a) if rev else (a,b)
                if adj:
                    first,second = first.conj().T,second.conj().T
                maps.append(np.kron(second,eye)@K@np.kron(first,eye))
            W, Wbar = (wm,w) if rev != adj else (w,wm)
            pred = np.kron(W,k0)+np.kron(one,kcoef(Wbar))
            assert np.allclose(sum(maps)/len(C),pred,atol=1e-12)
    # The common generator and its sign-information partner have the same marginal
    # law when sampled as an ordered, signed, anticommuting Pauli pair.
    hist = np.zeros(len(ps)-1, dtype=int)
    for a,b in product(ps[1:],repeat=2):
        if np.allclose(a@b,-b@a):
            v_id = np.argmax([abs(np.trace(t@((1j*a@b)))) for t in ps[1:]])
            hist[v_id] += 1
    assert np.all(hist == hist[0]) and hist[0] > 0


def q_bounds():
    term = total = F(1)
    for j in range(1,22):
        term *= -F(64,25)/(j*j)
        total += term
    tail = -term*F(64,25)/(22*22)
    return (1-total-tail)/2,(1-total)/2


def fixed_length_success(M,N,lo,hi):
    # Binomial weights bounded below separately; Grover amplitudes exactly rational.
    amp, future = F(1), 3-F(4,M)
    success = F(0)
    for t in range(N+1):
        success += comb(N,t)*lo**t*(1-hi)**(N-t)*amp**2/M
        amp,future = future,2*(1-F(2,M))*future-amp
    return success


def sqrt_lower(r):
    scale=10**12
    return F(isqrt(r.numerator*scale**2//r.denominator),scale)


def first_budget(M,d,lo,hi):
    # At fixed 95% confidence, simulate the actual marked channel for a specified
    # complete-packet tester by a trace-preserving hybrid with tiny per-step error.
    eps=4*hi*(1-lo)/sqrt_lower(F(d*d-1))
    first=sqrt_lower(1-F(1,M))
    N=0
    while True:
        noise_upper=sqrt_lower(F(1,20)+N*eps)+F(1,10**12)
        if 2*N >= M*max(F(0),first-noise_upper)**2:
            return N
        N+=1


def test():
    check_maps()
    lo,hi=q_bounds()
    assert F(66,100)<lo<hi<F(2,3)
    for m,n,expected in [(1024,34,{64:36,128:57,256:86,2048:202}),
                         (4096,67,{128:84,256:141,512:226,8192:808})]:
        success=fixed_length_success(m,n,lo,hi)
        assert success>F(95,100)
        actual={d:first_budget(m,d,lo,hi) for d in expected}
        assert actual==expected
        print(f"M={m}: routed {n} packets, success >= {float(success):.9f}, "
              f"ordinary floors by internal dimension {actual}")


if __name__=="__main__":
    test()
