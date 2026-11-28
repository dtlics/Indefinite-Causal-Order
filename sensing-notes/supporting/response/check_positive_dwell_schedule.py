"""Verify the three-cell variable-dwell counterexample. Requires Python 3.9+ and NumPy."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
from pathlib import Path
import numpy as np


DEN = 10_800_000_000
MEANS = (F(4746,10_000), F(1200,10_000), F(100,10_000))


def partial_trace(a):
    n = len(a)//3
    return a.reshape(n,3,n,3).trace(axis1=1,axis2=3)


def input_transpose(a):
    return a.reshape((3,)*12).transpose(6,1,8,3,10,5,0,7,2,9,4,11).reshape(729,729)


def certify_measurement(x,s):
    assert x.shape==(243,243) and s.shape==(729,729)
    assert np.array_equal(x,x.T) and np.array_equal(s,-s.T)
    rx=partial_trace(x)
    y=rx[::3,::3]
    ident=np.eye(3,dtype=np.int64)
    assert np.array_equal(rx,np.kron(y,ident))
    assert np.array_equal(partial_trace(y),np.eye(9,dtype=np.int64)*(DEN//3))
    r=np.kron(x,ident)
    sectors={}
    for i,word in enumerate(product(range(3),repeat=6)):
        charge=tuple(sum((-1)**j*(w==v) for j,w in enumerate(word)) for v in range(3))
        sectors.setdefault(charge,[]).append(i)
    covered=np.zeros(r.shape,dtype=bool)
    for indices in sectors.values():
        sel=np.ix_(indices,indices)
        covered[sel]=True
        re,im=r[sel],s[sel]
        block=re.astype(float)+1j*im
        margin=np.linalg.eigvalsh(block)[0]/2
        assert margin>0
        # Cholesky proposes a factor. Only the integer residual certifies the result.
        fac=np.linalg.cholesky(block-margin*np.eye(len(block)))
        factor_scale=1<<28
        u=np.rint(factor_scale*fac.real).astype(np.int64).astype(object)
        v=np.rint(factor_scale*fac.imag).astype(np.int64).astype(object)
        rr=re.astype(object)*factor_scale**2-u@u.T-v@v.T
        ri=im.astype(object)*factor_scale**2-v@u.T+u@v.T
        diagonal=rr.diagonal()
        assert np.all(diagonal>np.abs(rr).sum(1)-np.abs(diagonal)+np.abs(ri).sum(1))
    assert not np.any(r[~covered]) and not np.any(s[~covered])


def cycle_type(p):
    unused=set(range(len(p)))
    lengths=[]
    while unused:
        i=next(iter(unused))
        n=0
        while i in unused:
            unused.remove(i)
            i=p[i]
            n+=1
        lengths.append(n)
    return tuple(sorted(lengths,reverse=True))


def orbit_differences():
    # A candidate inverse Gram kernel on six tensor powers at local dimension 3.
    # The 720 exact moment tests below independently verify its output.
    weights={(1,1,1,1,1,1):7281,(2,1,1,1,1):81,(2,2,1,1):105,(2,2,2):521,
             (3,1,1,1):-747,(3,2,1):-303,(3,3):3,(4,1,1):189,
             (4,2):-235,(5,1):271,(6,):87}
    perms=list(permutations(range(6)))
    kernel={p:weights[cycle_type(p)] for p in perms}
    columns=np.arange(729)
    idx=[columns.reshape((3,)*6).transpose(p).ravel() for p in perms]
    for k in range(4):
        real=np.zeros((729,729),dtype=np.int64)
        imag=np.zeros_like(real)
        for h in (1,-1):
            inds=[]
            phase=[]
            for word in product(range(3),repeat=3):
                if k<3:
                    out=list(word)
                    out[k]=(out[k]+h)%3
                    power=sum(word)-word[k]
                else:
                    out=[(w+a*h)%3 for a,w in enumerate(word)]
                    power=sum(out)
                inds.append(np.ravel_multi_index(tuple(a for pair in zip(word,out) for a in pair),(3,)*6))
                phase.append(power)
            residue=np.subtract.outer(phase,phase)%3
            real[np.ix_(inds,inds)]+=h*np.array([2,-1,-1])[residue]
            imag[np.ix_(inds,inds)]+=h*np.array([0,1,-1])[residue]
        real,imag=input_transpose(real),input_transpose(imag)
        moments=[int(imag[rows,columns].sum()) for rows in idx]
        assert all(real[rows,columns].sum()==0 for rows in idx)
        nonzero=[(p,m) for p,m in zip(perms,moments) if m]
        candidate=np.zeros_like(imag)
        for p,rows in zip(perms,idx):
            inv={v:i for i,v in enumerate(p)}
            coeff=sum(kernel[tuple(inv[v] for v in r)]*m for r,m in nonzero)
            candidate[rows,columns]+=coeff
        assert not np.any(candidate%1920)
        matrix=candidate//1920
        # Membership in the permutation span is guaranteed by its construction.
        # Matching all moments identifies the Haar projection uniquely in that span.
        for rows,m in zip(idx,moments):
            assert matrix[rows,columns].sum()==2520*m
        result=input_transpose(matrix)
        assert np.array_equal(result,-result.T)
        yield result


def orbit_weights():
    probs=[]
    for mean in MEANS:
        assert 0<mean<=1
        terms=[mean**n/factorial(n) for n in range(17)]
        probs.append([sum(terms[j::3])/sum(terms) for j in range(3)])
    weights=[F(0)]*4
    for n in product(range(3),repeat=3):
        prob=probs[0][n[0]]*probs[1][n[1]]*probs[2][n[2]]
        if len(set(n))==2:
            repeated=next(v for v in n if n.count(v)==2)
            k=next(i for i,v in enumerate(n) if v!=repeated)
            weights[k]+=prob*(1 if (n[k]-repeated)%3==1 else -1)
        elif len(set(n))==3:
            parity=sum(n[i]>n[j] for i in range(3) for j in range(i+1,3))%2
            weights[3]+=prob*(-1)**parity
    return weights


def main():
    pad=Path(__file__).with_name("positive-dwell-witness.npz")
    with np.load(pad,allow_pickle=False) as w:
        x,s=w["X"].astype(np.int64),w["S"].astype(np.int64)
    certify_measurement(x,s)
    contractions=[]
    for matrix in orbit_differences():
        assert int(abs(s).max())*int(abs(matrix).max())*s.size<2**63
        contractions.append(F(int(np.sum(s*matrix)),2*5040*DEN))
    combined=sum(a*b for a,b in zip(orbit_weights(),contractions))
    assert combined>0
    # Conditioning each Poisson count on <=16 perturbs its law by <2/17!.
    lower=F(173205,100000)*combined-F(12,factorial(17))
    assert lower>F("0.23559158806")
    # Use pi > 3.14159, 1.73205 < sqrt(3) < 1.73206 and positive Taylor terms.
    z=F(314159,100000)/(2*F(173206,100000))
    upper=1/(F(173205,100000)*sum(z**k/factorial(k) for k in range(9)))
    assert upper<F("0.23312063")
    print("Mean jumps per chronological contact:",*(float(q) for q in MEANS))
    print("Chronological TV lower bound:",float(lower))
    print("Chronological success lower bound:",float((1+lower)/2))
    print("Global cyclic TV upper bound:",float(upper))
    print("Global cyclic success upper bound:",float((1+upper)/2))


if __name__=="__main__":
    main()
