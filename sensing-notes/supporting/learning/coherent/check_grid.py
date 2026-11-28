"""Checks for chronological integer-count learning on a Walsh clock.

Requires NumPy. Full statevector experiments here are deliberately small.
The hash example checks the controllable phase law on sampled address
branches and the exact classical syndrome recovery separately.
"""

from itertools import product
from fractions import Fraction
from math import factorial

import numpy as np


def walsh(m):
    return np.array([[1 - 2 * ((a & t).bit_count() % 2) for t in range(m)]
                     for a in range(m)], dtype=np.int64)


def clipped_full(rng):
    m, q = 8, 3
    d = m * q
    w = walsh(m)
    # Spectrum order follows residues 0,1,2 and their centered representatives.
    residues = np.arange(q)
    centered = (residues + q//2) % q - q//2
    u = centered[np.array(list(product(range(q), repeat=m)))]
    coeff = rng.integers(-1, 2, size=m)
    samples = (coeff @ w) % d
    c = u @ w
    ideal = np.exp(2j*np.pi * (u @ coeff)/q)
    for horizon in (3, 4, 5, 6, 8):
        counts = horizon + c.clip(-horizon, horizon)
        logical = np.ones(len(u), dtype=complex)
        # Sequential route evaluation, one visit per time slot.
        for level in range(1, 2*horizon + 1):
            for t in range(m):
                logical *= np.where(level <= counts[:, t], np.exp(2j*np.pi*samples[t]/d), 1.)
        logical /= np.exp(2j*np.pi*horizon*samples.sum()/d)
        good = (np.max(np.abs(c), axis=1) <= horizon)
        discrepancy = np.max(np.abs(logical[good]-ideal[good]))
        assert discrepancy < 1e-12
        output = np.fft.fftn(logical.reshape((q,)*m)) / q**m
        success = abs(output[tuple(coeff % q)])**2
        lower = max(0, 2*good.mean()-1)**2
        assert success >= lower - 1e-12
        print(f'full M={m} Q={q} L={horizon} good={good.mean():.6f}'
              f' true-vector probability={success:.6f} overlap bound={lower:.6f}')
    # Certify each correct-output amplitude directly for all 3^8 waveforms.
    # The error exponents have a symmetric distribution on the address grid.
    # cos(2*pi*j/24) >= its 14th-order lower Taylor sum at pi_upper*h/12
    # for 0<=h=min(j,24-j)<12; at h=12 the cosine is exactly -1.
    scale = 10**8
    cosine_lower = []
    for j in range(d):
        h = min(j,d-j)
        x = Fraction(355*h,113*12)
        lower = sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(8))
        if h == 12:
            lower = Fraction(-1)
        cosine_lower.append(int((scale*lower).__floor__()))
    cosine_lower = np.array(cosine_lower, dtype=np.int64)
    for horizon in (4,5,6):
        phase_errors = ((c.clip(-horizon,horizon)-c) @ w.T) % d
        exponents, counts = np.unique(phase_errors, axis=0,return_counts=True)
        minimum = int((counts @ cosine_lower[(exponents @ u.T) % d]).min())
        certified = Fraction(minimum,scale*len(u))**2
        assert minimum>0 and certified>Fraction(2,3)
        print(f'all 6,561 spectra: {2*m*horizon} packets, rigorous success >='
              f' {float(certified):.9f}; amplitude lower numerator={minimum}')


def compressed(rng):
    m, q, k = 64, 5, 4
    d = m*q
    w = walsh(m)
    rounds, buckets = 17, 8*k
    indices = rng.choice(m, k, replace=False)
    coeff = np.zeros(m, dtype=np.int64)
    coeff[indices] = [2, -1, 1, -2]
    slot = (coeff @ w) % d
    hashes = rng.integers(0, buckets, size=(rounds,m))
    signs = rng.choice([-1,1],size=(rounds,m))
    syndrome = np.zeros((rounds,buckets), dtype=np.int64)
    clock_masks = np.zeros((rounds,buckets,m), dtype=np.int64)
    for r in range(rounds):
        np.add.at(syndrome[r], hashes[r], signs[r]*coeff)
        np.add.at(clock_masks[r],hashes[r],signs[r,:,None]*w)
    recovered = np.zeros(m, dtype=np.int64)
    for a in range(m):
        votes = (signs[:,a]*syndrome[np.arange(rounds),hashes[:,a]]) % q
        recovered[a] = np.argmax(np.bincount(votes, minlength=q))
    assert np.array_equal(recovered, coeff % q)
    u = rng.integers(-(q//2),q//2+1,size=(300,rounds,buckets))
    controls = np.tensordot(u, clock_masks, axes=((1,2),(0,1)))
    grid_phase = np.sum(u*syndrome[None], axis=(1,2))
    assert np.all((controls @ slot - m*grid_phase) % d == 0)
    print(f'hash M={m} Q={q} active={k} R={rounds} J={buckets}: all signed residues recovered;'
          f' {len(u)} chronological phase identities exact modulo d')


def parked_bin(rng):
    m, q = 64, 9
    d, length = m*q, 150
    w = walsh(m)
    truth = rng.integers(-(q//2),q//2+1,size=m)
    freq = (truth@w) % d
    weights = np.zeros(d)
    weights[:length] = np.sqrt(2/(length+1))*np.sin(np.pi*np.arange(1,length+1)/(length+1))
    distribution = np.abs(np.fft.fft(weights))**2/d
    assert abs(np.sum(distribution)-1) < 1e-12
    j = np.arange(d)
    exact = np.sum(distribution*np.cos(2*np.pi*j/d))
    assert abs(exact-np.cos(np.pi/(length+1))) < 1e-12
    signed_err = ((j+d//2)%d-d//2) * (2*np.pi/d)
    assert np.sum(distribution*signed_err**2) <= np.pi**4/(4*(length+1)**2)
    offsets = rng.choice(d,size=(3000,m),p=distribution)
    clock_read = (freq+offsets+d//2)%d-d//2
    found = np.rint(clock_read @ w.T /m).astype(int)
    marginal = np.mean(found==truth)
    whole = np.mean(np.all(found==truth,axis=1))
    print(f'parked-bin M={m} Q={q} R={length}: mean coefficient success={marginal:.6f};'
          f' entire vector in one run={whole:.6f}')


def noisy_bins(rng):
    m,q,v,n0 = 8,3,.6,240
    w = walsh(m)
    coeff = np.array([1,-1,1,0,-1,0,1,1])
    phase = (2*np.pi/(m*q))*(w.T @ coeff)
    correct = []
    for _ in range(100):
        alpha = rng.uniform(0,2*np.pi,size=(n0,m))
        p = (1+v*np.cos(phase[None]-alpha))/2
        bit = 2*(rng.uniform(size=p.shape)<p)-1
        estimate = np.angle(np.mean(bit*np.exp(1j*alpha),axis=0))
        decoded = np.rint((q/(2*np.pi))*w @ estimate).astype(int)
        correct.append(decoded==coeff)
    print(f'noisy local readouts M={m} Q={q} visibility={v} visits/bin={n0}:'
          f' full success={np.mean(np.all(correct,axis=1)):.3f} over 100 runs')


if __name__ == '__main__':
    seed = np.random.default_rng(721)
    clipped_full(seed)
    compressed(seed)
    parked_bin(seed)
    noisy_bins(seed)
