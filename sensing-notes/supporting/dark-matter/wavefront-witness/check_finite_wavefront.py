"""Verify a finite ordinary receiver against the switched joint readout.

Usage: python check_finite_wavefront.py [receiver.json]
Requires Python 3.10+ and NumPy with IEEE binary64. The eigenvector/SVD routine
only proposes a measurement. Integer and rational bounds certify its performance.
"""
import json
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys
import numpy as np


def read_receiver(record):
    nmax, extra = record["nmax"], record["extra"]
    scale = record["scale"]
    pairs = [(n, j) for n in range(nmax+1)
             for j in range(n+1+(extra if n else 0))]
    n, j = np.asarray(pairs).T
    norms = [0]*(nmax+1)
    matrices = []
    for parity, key in enumerate(("even","odd")):
        data = record[key]
        locations = {p:i for i,p in enumerate(pair for pair in pairs if pair[0]%2==parity)}
        charge_of_row = {}
        matrix = np.zeros((1+max(v[2] for v in data),len(locations)),dtype=np.int64)
        for a,b,row,weight in data:
            assert (a,b) in locations and abs(weight)<=scale
            assert charge_of_row.setdefault(row,a-b) == a-b
            column = locations[a,b]
            assert matrix[row,column] == 0
            matrix[row,column] = weight
            norms[a] += weight**2
        matrices.append(matrix)
    assert all(weight<=scale**2 for weight in norms)
    return n, j, matrices


def gaussian_kernel(n, j, output_max, extra):
    """Normalized repeated-row-and-column permanent by first-row Laplace recursion."""
    ev, od = n%2==0, n%2==1
    il, ir = np.indices((sum(ev),sum(od)))
    nl, nr = n[ev][il], n[od][ir]
    jl, jr = j[ev][il], j[od][ir]
    cutoff = int(output_max+2*max(j))
    dim = int(max(n))+1
    C = np.zeros((output_max+extra+1,*il.shape))
    a, d, b, prefactor = (v/2073259 for v in (623259,171000,1450000,2000000))
    first = np.arange(dim)
    previous = np.zeros((dim,1,dim,1))
    previous[0,0,0,0]=1
    with np.errstate(under="raise",over="raise",invalid="raise",divide="raise"):
        for t in range(1,cutoff+1):
            P = np.pad(previous,((0,0),(0,1),(0,0),(0,1)))
            last = np.arange(t+1)
            R1, R2 = np.zeros_like(P), np.zeros_like(P)
            R1[:,:,1:,:] = P[:,:,:-1,:] * np.sqrt(first[1:])[None,None,:,None]
            R2[:,:,:,1:] = P[:,:,:,:-1] * np.sqrt(last[1:])[None,None,None,:]
            R3 = P * np.sqrt(np.maximum(0,t-first[:,None]-last[None,:]))[None,None,:,:]
            current = np.empty_like(P)
            current[1:] = (a*R1[:-1]+d*R2[:-1]-d*R3[:-1])/np.sqrt(first[1:])[:,None,None,None]
            current[0,1:] = (d*R1[0,:-1]+a*R2[0,:-1]+b*R3[0,:-1])/np.sqrt(last[1:])[:,None,None]
            current[0,0] = (-d*R1[0,0]+b*R2[0,0]+a*R3[0,0])/np.sqrt(t)
            charge = t-jl-jr
            kl, kr = charge-nl+jl, charge-nr+jr
            valid = (charge>=-extra)&(charge<=output_max)&(kl>=0)&(kr>=0)
            C[charge[valid]+extra,il[valid],ir[valid]] = (
                prefactor * current[nl[valid],kl[valid],nr[valid],kr[valid]])
            previous = current
    return C, cutoff


def certify_contraction(matrix):
    """Rational Q with ||Q||<=1, even if the floating polar decomposition is poor."""
    u, unused, vh = np.linalg.svd(matrix,full_matrices=False)
    scale = 10**8
    q = np.rint((u@vh)*scale).astype(np.int64)
    assert np.abs(q).max()<=scale and max(q.shape)*scale**2 < 2**63
    g = q@q.T if q.shape[0]<=q.shape[1] else q.T@q
    row_bound = max(sum(abs(int(x)) for x in row) for row in g)
    denominator = max(1,isqrt(row_bound)+1)
    return q, denominator


def sparse_columns(matrix):
    """Pack up to two occupied memory labels for each physical (n,j) column."""
    max_count = max(np.count_nonzero(matrix,axis=0))
    rows = np.zeros((max_count,matrix.shape[1]),dtype=np.int64)
    weights = np.zeros_like(rows)
    for i in range(matrix.shape[1]):
        sites = np.flatnonzero(matrix[:,i])
        rows[:len(sites),i] = sites
        weights[:len(sites),i] = matrix[sites,i]
    return list(zip(rows,weights))


def certify_ordinary(record):
    assert np.finfo(np.float64).eps==2**-52
    n,j,(A,B) = read_receiver(record)
    scale=record["scale"]
    assert scale**2 < 2**63
    C, cutoff = gaussian_kernel(n,j,record["output_charge_max"],record["extra"])
    left, right = sparse_columns(A), sparse_columns(B)
    grid = 2**40
    assert np.isfinite(C).all() and np.abs(C).max()<2
    rounded = np.rint(C*grid).astype(np.int64)
    Af, Bf = A.astype(float)/scale, B.astype(float)/scale
    central, amplification = F(0),F(0)
    for raw, integral in zip(C,rounded):
        q, denominator = certify_contraction(Af@raw@Bf.T)
        W = np.zeros(raw.shape,dtype=object)
        for lr,lw in left:
            for rr,rw in right:
                # Single products of isometry entries fit int64. All sums use Python ints.
                pair = (lw[:,None]*rw[None,:]).astype(object)
                W += pair*q[lr[:,None],rr[None,:]]
        den=scale**2*denominator
        central += F(int(np.sum(W*integral)),den*grid)
        amplification += F(int(np.abs(W).sum()),den)

    # ||abs(M)|| < 51/50 by its symmetric two-dimensional Perron block.
    a,d,bound=F(623259,2073259),F(171000,2073259),F(51,50)
    assert (bound-a)*(bound-1)>2*d**2 and bound>1>a
    # Up to 20 binary64 rounding factors per recursion level; see the accompanying note.
    unit=F(1,2**52)
    ops=20*cutoff+4
    assert ops*unit<F(1,100)
    kernel_error=2*ops*unit*bound**cutoff+F(1,2*grid)
    lower=central-amplification*kernel_error
    return lower,central,kernel_error,amplification


def switch_bounds(terms=60):
    s,m=F(9,20),F(171,1000)
    x,y=1+2*s+s*s-m*m,-2*m
    zr,zi=x/(x*x+y*y),-y/(x*x+y*y)
    ar,ai=zr,zi
    total=F(0)
    for unused in range(terms):
        total+=abs(ai)
        ar,ai=2*s*(ar*zr-ai*zi),2*s*(ar*zi+ai*zr)
    ratio=2*s/x
    upper=total+ratio**terms/(x*(1-ratio))
    return total,upper


def energy(record):
    mean, upward = F(0), F(0)
    q=F(9,29)
    for key in ("even","odd"):
        for n,j,unused,weight in record[key]:
            mass=(1-q)*q**n*F(weight,record["scale"])**2
            mean+=mass*j
            upward+=mass*max(0,j-n)
    return mean,upward


if __name__ == "__main__":
    source=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("receiver.json")
    record=json.loads(source.read_text(encoding="ascii"))
    lo,central,kernel_error,amp=certify_ordinary(record)
    sw0,sw1=switch_bounds()
    print(f"Fixed ordinary measurement value on rounded kernel: {float(central):.12f}")
    print(f"Kernel error per entry <= {float(kernel_error):.3e}; total coefficient norm {float(amp):.8f}")
    print(f"Certified ordinary trace distance >= {float(lo):.12f}")
    print(f"Switched trace distance in [{float(sw0):.12f}, {float(sw1):.12f}]")
    print(f"Certified ordinary excess >= {float(lo-sw1):.12f}")
    mean,upward=energy(record)
    print(f"Mean second input photons {float(mean):.8f}, mean positive Fock increment {float(upward):.8f}")
    assert lo>sw1
