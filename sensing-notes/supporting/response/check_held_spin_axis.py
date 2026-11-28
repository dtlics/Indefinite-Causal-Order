"""Numerical replay of four chronological contacts on one common magnetic axis.

Requires NumPy and SciPy. The largest state operations use total-spin blocks.
No fitted tester, stored fixture or semidefinite solver is needed.
"""
import os
for _name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[_name] = "1"

from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import exp, sin, sqrt

import numpy as np
import scipy.linalg as la
import scipy.sparse as sp


@lru_cache(None)
def clebsch(parent, total):
    """Couple spin 'parent' and spin 1 to 'total' by raising and lowering."""
    coeff = np.zeros((2*parent+1, 3, 2*total+1))
    pairs = [(m,q) for m in range(-parent,parent+1) for q in (-1,0,1)]
    top = [(m,q) for m,q in pairs if m+q == total]
    higher = [(m,q) for m,q in pairs if m+q == total+1]
    raising = np.zeros((len(higher), len(top)))
    for col,(m,q) in enumerate(top):
        if m < parent:
            raising[higher.index((m+1,q)), col] = sqrt((parent-m)*(parent+m+1))
        if q < 1:
            raising[higher.index((m,q+1)), col] = sqrt((1-q)*(2+q))
    highest = la.null_space(raising)[:,0] if higher else np.ones(1)
    for (m,q),value in zip(top,highest):
        coeff[m+parent,q+1,-1] = value
    for M in range(total,-total,-1):
        norm = sqrt((total+M)*(total-M+1))
        for m,q in pairs:
            value = coeff[m+parent,q+1,M+total]/norm
            if m > -parent:
                coeff[m+parent-1,q+1,M+total-1] += value*sqrt((parent+m)*(parent-m+1))
            if q > -1:
                coeff[m+parent,q,M+total-1] += value*sqrt((1+q)*(2-q))
    return coeff


def spin_basis(nspins):
    """Return multiplicity bases within each fixed magnetic component."""
    basis = {(0,0):np.ones((1,1))}
    for n in range(1,nspins+1):
        digits = np.indices((3,)*n).reshape(n,-1)
        total_m = digits.sum(axis=0)-n
        groups = {m:np.flatnonzero(total_m == m) for m in range(-n,n+1)}
        step = {}
        for j in range(n+1):
            for m in range(-j,j+1):
                parents = []
                for k in range(n):
                    if (k,0) not in basis or not abs(k-1) <= j <= k+1:
                        continue
                    v = np.zeros((len(groups[m]),basis[k,0].shape[1]))
                    cg = clebsch(k,j)
                    for q in (-1,0,1):
                        if (k,m-q) in basis:
                            rows = digits[-1,groups[m]] == q+1
                            v[rows] = cg[m-q+k,q+1,m+j]*basis[k,m-q]
                    parents.append(v)
                if parents:
                    step[j,m] = np.column_stack(parents)
        basis = step
    assert sum((2*j+1)*basis[j,0].shape[1] for j in range(nspins+1)) == 3**nspins
    return basis, groups


def choi(t, drive):
    root = np.exp(2j*np.pi/3)
    clock = np.diag(root**np.arange(3))
    shift = np.roll(np.eye(3),1,axis=0)
    reversal = np.array([[0,0,1],[0,-1,0],[1,0,0]])
    residues = (1+2*np.exp(-1.5*t)*np.cos(sqrt(3)*drive/2-2*np.pi*np.arange(3)/3))/3
    a = exp(-t)
    state = np.zeros((9,9), dtype=complex)
    for m,n in product(range(3), repeat=2):
        weight = (residues[n]-a*(n==0))/3 + a*(m==1 and n==0)
        gate = np.linalg.matrix_power(clock,m) @ np.linalg.matrix_power(shift,n)
        vector = (reversal@gate.T).ravel()/sqrt(3)
        state += weight*np.outer(vector,vector.conj())
    state[abs(state)<1e-14] = 0
    assert abs(np.trace(state)-1) < 1e-12
    return sp.csr_matrix(state)


def twirled_outputs(basis, groups, beta):
    a,b = (choi(.75,sign*.75*beta) for sign in (1,-1))
    outputs = []
    for first,second in ((a,b),(b,a)):
        packet = sp.kron(first,second,format="csr")
        block = sp.kron(packet,packet,format="csr")
        by_j = []
        for j in range(9):
            reduced = 0
            for m in range(-j,j+1):
                v,idx = basis[j,m],groups[m]
                reduced += v.T @ (block[idx][:,idx] @ v)
            by_j.append(reduced)
        assert abs(sum(np.trace(r) for r in by_j)-1)<1e-10
        outputs.append(by_j)
    return zip(*outputs)


def positive_root(matrix):
    vals,vec = la.eigh(matrix)
    assert vals.min() > -1e-11
    return (vec*np.sqrt(np.maximum(0,vals)))@vec.conj().T


def ordinary_readout(outputs):
    distance = 0.
    probs = defaultdict(float)
    for plus,minus in outputs:
        assert np.max(abs(minus-plus.conj())) < 1e-11
        vals,vec = la.eigh(plus+minus)
        support = vec[:,vals>1e-12]
        a,b = (support.conj().T@x@support for x in (plus,minus))
        distance += abs(la.eigvalsh(a-b)).sum()/2
        sa = positive_root(a)
        vals,vec = la.eigh(sa)
        assert vals.min() > 1e-11
        inv = (vec*(1/vals))@vec.conj().T
        _,measurement = la.eigh(inv@positive_root(sa@b@sa)@inv)
        p,q = (np.diag(measurement.conj().T@x@measurement).real for x in (a,b))
        for x,y in zip(p,q):
            assert min(x,y)>0
            score = int(np.rint(20*np.log(x/y)))
            # Conjugation interchanges the hypotheses. Randomization between
            # this readout and its conjugate makes the score laws reflections.
            probs[score] += x/2
            probs[-score] += y/2
    assert abs(sum(probs.values())-1) < 1e-10
    return distance, probs


def ordinary_success(probs):
    width = max(map(abs,probs))
    law = np.array([1.])
    success = []
    for n in range(1,76):
        step = np.zeros(len(law)+2*width)
        for k,p in probs.items():
            step[width+k:width+k+len(law)] += p*law
        law = step
        success.append(law[n*width+1:].sum()+law[n*width]/2)
    return np.array(success)


def switched_success(beta):
    t = .75
    p0 = ((1+2*exp(-3*t))/3-exp(-2*t))/3
    p1 = 1/3+exp(-2*t)/6
    d = 2*exp(-5*t/2)*sin(sqrt(3)*t*beta/2)
    moves = [(0,0,p0)]
    for j,p in ((1,p1),(2,1-p0-p1)):
        for sign in (1,-1):
            moves.append((sign*(j==1),sign*(j==2),(p+sign*j*d/3)/2))
    law = np.ones((1,1))
    success = []
    for n in range(1,151):
        step = np.zeros((len(law)+2,len(law)+2))
        for u,v,p in moves:
            step[1+u:1+u+len(law),1+v:1+v+len(law)] += p*law
        law = step
        if n%2 == 0:
            success.append(np.maximum(law,law[::-1,::-1]).sum()/2)
    return np.array(success)


def main():
    basis,groups = spin_basis(8)
    for beta in (.999,1.):
        distance,probs = ordinary_readout(twirled_outputs(basis,groups,beta))
        ordinary = ordinary_success(probs)
        routed = switched_success(beta)
        print(f"Integrated drive ratio {beta:.3f}")
        print(f"Single-block success, ordinary Helstrom {(1+distance)/2:.9f}, switched Y and spin {routed[0]:.9f}")
        for goal in (.90,.95,.99):
            i,j = (int(np.flatnonzero(curve >= goal)[0]) for curve in (ordinary,routed))
            print(f"{goal:.0%}: ordinary {i+1} blocks ({ordinary[i]:.9f}), switched {j+1} ({routed[j]:.9f})")
        assert all(ordinary[i-1]>goal for i,goal in ((20,.90),(32,.95),(64,.99)))
        assert ordinary[21]>routed[21] and ordinary[35]>routed[35] and ordinary[71]>routed[71]


if __name__ == "__main__":
    main()
