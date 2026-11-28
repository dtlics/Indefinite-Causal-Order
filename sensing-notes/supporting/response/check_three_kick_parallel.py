"""Certify the stationary three-kick trace distance using exact integer identities.

Run with NumPy and SciPy. No numerical optimizer or data file is needed.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import sqrt
import numpy as np
import scipy.sparse as sp

P6 = list(permutations(range(6)))
P3 = list(permutations(range(3)))


def pt(v):
    return v.reshape((3,)*12).transpose(6,1,8,3,10,5,0,7,2,9,4,11).reshape(729,729)


def perm3(p):
    return np.eye(27,dtype='int64')[np.arange(27).reshape((3,)*3).transpose(p).ravel()]


def sparse_zero(v):
    x = v.tocsr()
    x.eliminate_zeros()
    assert x.nnz == 0


def insert_leg(x, pos, n):
    return sp.kron(sp.eye(3**pos,dtype='int64'),sp.kron(sp.csr_matrix(x),sp.eye(3**(n-1-pos),dtype='int64')),format='csr')


def exact_twirl():
    """Integer commutation and polynomial moments characterize the SU(3) twirl."""
    # 2sqrt(3) times imaginary raw Choi difference = signed sum of integer amplitudes.
    grid = list(product(range(3),repeat=3))
    re,im = [np.zeros((729,729),dtype='int64') for _ in range(2)]
    for s in range(3):
        for h in (1,-1):
            indices = []
            phases = []
            for x in grid:
                y=list(x)
                y[s]=(y[s]+h)%3
                indices.append(np.ravel_multi_index(tuple(c for pair in zip(x,y) for c in pair),(3,)*6))
                phases.append(sum(x)-x[s])
            k=(np.subtract.outer(phases,phases))%3
            re[np.ix_(indices,indices)] += h*np.asarray([2,-1,-1])[k]
            im[np.ix_(indices,indices)] += h*np.asarray([0,1,-1])[k]
    raw_re,raw_im = pt(re),pt(im)
    base=np.arange(729).reshape((3,)*6)
    ix=np.arange(729)
    inds=np.stack([base.transpose(p).ravel() for p in P6])
    moments=[]
    for iy in inds:
        assert raw_re[iy,ix].sum()==0
        moments.append(120*int(raw_im[iy,ix].sum()))
    # Reduced Weingarten central kernel for d=3, six fundamental indices,
    # scaled by 4,838,400. The Gram identities below verify it on this input.
    weights={(1,1,1,1,1,1):7281,(2,1,1,1,1):81,(2,2,1,1):105,(2,2,2):521,
             (3,1,1,1):-747,(3,2,1):-303,(3,3):3,(4,1,1):189,
             (4,2):-235,(5,1):271,(6,):87}
    def weight(p):
        rem=set(range(6))
        cycles=[]
        while rem:
            k=next(iter(rem))
            size=0
            while k in rem:
                rem.remove(k)
                k=p[k]
                size+=1
            cycles.append(size)
        return weights[tuple(sorted(cycles,reverse=True))]
    central={p:weight(p) for p in P6}
    mpairs=[(p,n) for p,n in zip(P6,moments) if n]
    twice=np.zeros((729,729),dtype='int64')
    for q,iy in zip(P6,inds):
        iq=[q.index(k) for k in range(6)]
        value=sum(central[tuple(iq[i] for i in p)]*n for p,n in mpairs)
        assert value%2419200==0
        twice[iy,ix]+=value//2419200
    assert np.all(twice%2==0)
    m=twice//2
    assert np.array_equal(m[inds,ix].sum(1),moments)
    # It is already a linear combination of permutations. This gives an independent check.
    u=sp.csr_matrix(m)
    for i,j in product(range(3),repeat=2):
        e=np.zeros((3,3),dtype='int64')
        e[i,j]=1
        generator=sum(insert_leg(e,k,6) for k in range(6))
        sparse_zero(u@generator-generator@u)
    return pt(m)


def verify_filtered(m):
    """For each irrep K, the filtered matrix has a cubic minimal polynomial."""
    mats=np.stack([perm3(p).astype('int64') for p in P3])
    sign=np.array([(-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:]) for p in P3])
    sym=mats.sum(0)
    det=np.einsum('i,ijk->jk',sign,mats)
    mixed=6*np.eye(27,dtype='int64')-sym-det
    inputs=[]
    # R=480*(rho tensor I) in Ai,Ao,Bi,Bo,Ci,Co order.
    for x,rank in zip((sym,mixed,det),(10,16,1)):
        r=np.kron((80//rank)*x,np.eye(27,dtype='int64'))
        r=r.reshape((3,)*12).transpose(0,3,1,4,2,5,6,9,7,10,8,11).reshape(729,729)
        inputs.append(sp.csr_matrix(r))
    m=sp.csr_matrix(m)
    cub=m@m@m
    kl=(cub+6804*m)
    kh=(-cub-144*m)
    for k in (kl,kh):
        assert np.all(k.data%1332==0)
        k.data//=1332
    sparse_zero(kl+kh-5*m)
    for r in inputs:
        sparse_zero(kl@r@kh)
    for q in ((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1)):
        r=sum(x*n for n,x in zip(q,inputs))
        s,b,a=q
        low=F(27*b*(b+2*s),6400)
        high=b*(F(9*b,800)+F(3*s,400)+F(3*a,8))
        for k,f,rank in ((kl,low,54),(kh,high,16)):
            e2=f*(720*5*480)**2/(3*rank**2)
            assert e2.denominator==1
            kr=k@r
            sparse_zero(kr@kr@k+int(e2)*k)
            assert (kr@kr).diagonal().sum()==-2*rank*int(e2)


if __name__=='__main__':
    print('Haar projection',flush=True)
    m=exact_twirl()
    print('Filtered irrep identities',flush=True)
    verify_filtered(m)
    print('All integer identities verified.')
    conditional=5*sqrt(3)*(3+sqrt(785))/776
    print('Conditional parallel distance %.12f' % conditional)
    print('Identical-device parallel success %.12f' % (.5+conditional/(4*sqrt(3))))
