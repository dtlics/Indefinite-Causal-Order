"""Check the fixed-mask oracle threshold, optimal subset channel and temporal controls."""

from itertools import combinations, product
from math import ceil, comb, degrees, log, pi, sqrt

import numpy as np


def outer(v):
    return np.outer(v,v.conj())


def trace_distance(a,b):
    return np.sum(abs(np.linalg.eigvalsh(a-b)))/2


def roots(q):
    return np.exp(2j*pi*np.arange(q)/q)


def subset_receiver(blocks, length):
    count = max(blocks)+1
    weight = comb(count-1,length-1)
    overlap = np.zeros((len(blocks),len(blocks)))
    for subset in combinations(range(count),length):
        keep = np.array([c in subset for c in blocks],float)/sqrt(weight)
        overlap += outer(keep)
    expected = np.where(np.equal.outer(blocks,blocks),1,(length-1)/(count-1))
    np.testing.assert_allclose(overlap,expected,atol=1e-12)
    representatives = [blocks.index(c) for c in range(count)]
    f = np.exp(1j*np.arange(count))
    ideal = outer(f)/count
    actual = ideal*overlap[np.ix_(representatives,representatives)]
    assert np.isclose(trace_distance(actual,ideal),1-length/count)


def test_slices():
    # Deliberately unequal region sizes, with different signs inside a region.
    blocks = [0,0,1,2,2]
    for signs in product((1,-1),repeat=len(blocks)):
        for selected in combinations(range(3),2):
            fixed = {c:blocks.index(c) for c in selected}
            for j,cj in enumerate(blocks):
                if cj not in selected:
                    continue
                for b in (0,1):
                    field, common = 1,1
                    for c in selected:
                        z = np.exp(1j*(1.07+c/3))
                        physical, response = (j,b) if c==cj else (fixed[c],0)
                        assert blocks[physical]==c
                        field *= z*signs[physical]**response
                        common *= z
                    assert np.isclose(field/common,signs[j]**b)


def test_adaptive_fourier():
    # Purified processing, including coherent routing between protected bypass
    # and both values of the response bit at each address.
    count,length,q = 3,2,3
    dim = 2*(count+1)
    rng = np.random.default_rng(197)
    controls = [np.linalg.qr(rng.normal(size=(dim,dim))+1j*rng.normal(size=(dim,dim)))[0]
                for _ in range(length+1)]
    initial = np.zeros(dim)
    initial[1:2*count:2] = 1/sqrt(count)
    start = controls[0]@initial
    data = {}
    for signs in product((1,-1),repeat=count):
        responses = np.ones(dim)
        responses[1:2*count:2] = signs
        hist = {(0,)*count:start}
        for step in range(length):
            expanded = {}
            for counts,state in hist.items():
                for c in range(count+1):
                    mask = np.zeros(dim)
                    mask[2*c:2*c+2]=1
                    key = tuple(a+int(i==c) for i,a in enumerate(counts))
                    expanded[key] = expanded.get(key,0)+controls[step+1]@(mask*responses*state)
            hist = expanded
        direct = np.zeros((dim,dim),complex)
        for zs in product(roots(q),repeat=count):
            phase = np.repeat([*zs,1],2)
            state = start
            for step in range(length):
                state = controls[step+1]@(phase*responses*state)
            polynomial = sum(np.prod(np.array(zs)**m)*v for m,v in hist.items())
            np.testing.assert_allclose(state,polynomial,atol=1e-12)
            direct += outer(state)/q**count
        spectral = sum(outer(v) for v in hist.values())
        np.testing.assert_allclose(direct,spectral,atol=1e-12)
        assert np.isclose(np.trace(spectral),1)
        data[signs] = hist
    for signs,hist in data.items():
        for m,state in hist.items():
            for c in range(count):
                if m[c]==0:
                    flip = list(signs)
                    flip[c] *= -1
                    np.testing.assert_allclose(state,data[tuple(flip)][m],atol=1e-12)
    for size in range(length+1):
        samples = [np.array(s)/sqrt(count) for s in product((1,-1),repeat=count)
                   if all(t==1 for t in s[:size])]
        avg = sum(outer(v) for v in samples)/len(samples)
        assert np.isclose(np.max(np.linalg.eigvalsh(avg)),max(1,size)/count)


def router(private_mode, phase, modes):
    swap = np.eye(modes,dtype=complex)
    swap[[0,private_mode]] = swap[[private_mode,0]]
    swap[:,private_mode] *= phase
    return swap


def test_physical_ports():
    ps = [.5,.3,.2]
    alpha = np.exp(.79j)
    for z in roots(3):
        for j in (1,2,3):
            for sign in (1,-1):
                a,b = router(j,alpha*z,4),router(j,alpha*z*sign,4)
                hub = np.eye(4)[:,0]
                assert np.allclose(a@b@hub,alpha*z*hub)
                assert np.allclose(b@a@hub,alpha*z*sign*hub)
                assert np.allclose((z*sign)*z**2,sign)
        for a_first in (True,False):
            overlap = np.zeros((4,4),complex)
            for j,p in enumerate(ps,1):
                # Shift the scalar phase under the constant-one hypothesis
                # for A-first so the disclosed second gates coincide exactly.
                alpha1 = -alpha if a_first else alpha
                a0,b0 = router(j,alpha*z,4),router(j,alpha*z,4)
                a1,b1 = router(j,alpha1*z,4),router(j,-alpha1*z,4)
                first0,first1,second0,second1 = (a0,a1,b0,b1) if a_first else (b0,b1,a0,a1)
                np.testing.assert_allclose(second0,second1,atol=1e-12)
                overlap += p*first0.conj().T@first1
            assert np.isclose(np.linalg.norm(np.eye(4)-overlap,2),2*max(ps))


def test_memory():
    for q in (2,3,4,5):
        phase = roots(q)
        for cuts in product((0,1),repeat=q-1):
            lengths=[1]
            for cut in cuts:
                if cut:
                    lengths.append(1)
                else:
                    lengths[-1]+=1
            cross = np.prod([abs(np.mean(phase**n))**2 for n in lengths])
            assert np.isclose(cross,int(not any(cuts)),atol=2e-12)
    for length in range(2,9):
        r=.15
        p_short=0
        for changes in product((0,1),repeat=length-1):
            if all(changes):
                p_short += r**sum(changes)*(1-r)**(len(changes)-sum(changes))
        assert np.isclose(p_short,r**(length-1))
    count,q=64,2
    phase_variance = -log(1-.01/(1-1/count))
    white,held = degrees(sqrt(phase_variance/q)),degrees(sqrt(phase_variance)/q)
    print(f"1% averaged-channel tolerance: white {white:.5f} deg or held {held:.5f} deg.")
    assert round(white,2)==4.09 and round(held,2)==2.89
    ordinary = ceil((1-2*sqrt(.05*.95))*256/2)
    assert ordinary==73 and ceil(.95*count)==61
    print("64 regions, 256 routes: 2 held-mask switched calls, >=61 refreshed, >=73 ordinary.")


def test_defect_references():
    for bits in product((0,1),repeat=7):
        number = sum(bits)
        signs = [(-1)**b for b in bits]
        for j,sign in enumerate(signs):
            for a,anchor_sign in enumerate(signs):
                for response in (0,1):
                    acquired = signs[j if response else a]
                    expected = anchor_sign*sign**response*(-1)**(bits[a]*response)
                    assert acquired==expected
        if number<=1:
            anchor = 0 if signs[0]==signs[1] else 2
            assert bits[anchor]==0
        if number<=3:
            group = [s*signs[0] for s in signs[:2*number+1]]
            majority = 1 if sum(group)>0 else -1
            assert bits[group.index(majority)]==0
        plus = np.array([1,1])/sqrt(2)
        minus = np.array([1,-1])/sqrt(2)
        residual = (1-number/7)*outer(plus)+number/7*outer(minus)
        assert np.isclose(trace_distance(residual,outer(plus)),number/7)


if __name__=="__main__":
    for blocks in ([0,1],[0,0,1,2,2],[0,1,2,3,4],[0,1,1,2,3,3,4,5]):
        for size in range(1,max(blocks)+2):
            subset_receiver(blocks,size)
    test_slices()
    test_adaptive_fourier()
    test_physical_ports()
    test_memory()
    test_defect_references()
    print("Passed subset, phase-history, adaptive, physical-port and temporal checks.")
