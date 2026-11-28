"""Numerical checks for the stochastic waveform-learning bounds. Requires NumPy."""

import math

import numpy as np


def walsh(m):
    matrix = np.ones((1,1),dtype=int)
    for _ in range(m):
        matrix = np.block([[matrix,matrix],[matrix,-matrix]])
    return matrix


def gamma(d):
    q = 2/((d-2)**2-2)
    return (d-1)/((d-2)**2*(d+1))+q*q/(2*(1+np.sqrt(1-q*q)))


def finite_risk(rng):
    M = 256
    periods = 4
    tones = [1,9,43,148]
    coefficients = np.array([1,-1,1,-1])/8
    design = walsh(8)[:,tones]
    mu = design @ coefficients
    v = .8
    shots = M*periods
    # Independent repetitions of the actual +/- order readout in each clock bin.
    plus = rng.binomial(periods,(1+v*mu)/2,size=(6000,M))
    estimates = (2*plus-periods) @ design/(shots*v)
    mse = np.mean((estimates-coefficients)**2)
    exact_mse = 1/(shots*v*v)-np.sum(coefficients**2)/shots
    assert abs(mse/exact_mse-1)<.04
    d=64
    goal=.04
    a=1/8
    r=.5
    minimum = math.ceil((1-r*r)*math.asin(1-2*(goal/a)**2)**2/(4*gamma(d)*a*a))
    assert minimum==40214
    print(f'K=4, N={shots}; switch RMS per coordinate '
          f'{np.sqrt(mse):.6f} empirical, {np.sqrt(exact_mse):.6f} exact; '
          f'ordinary lower bound N={minimum} for target RMS {goal}')


def verify_late_clock():
    for m in [5,8]:
        M = 2**m
        X = walsh(m)
        for s in range(1,m):
            support = (M//(2**s))*np.arange(2**s)
            even = [j for j in support if int(j).bit_count()%2==0]
            odd = [j for j in support if int(j).bit_count()%2==1]
            f_even = X[:,even].sum(axis=1)
            f_odd = X[:,odd].sum(axis=1)
            first = np.flatnonzero(f_even!=f_odd)[0]
            assert first==M-M//(2**s)
    print('Earliest informative clock bin verified for two sparse parity profiles at M=32,256.')


def sparse_rows(rng):
    X=walsh(10)
    M=len(X)
    tones=np.array([13,329,844])
    theta=np.array([.30,-.26,.23])
    v=.90
    signal=X[:,tones]@theta
    n=640
    correct=0
    for _ in range(300):
        selected=np.sort(rng.choice(M,n,replace=False))
        observed=2*(rng.random(n)<(1+v*signal[selected])/2)-1
        estimates=X[selected].T@observed/(n*v)
        recovered=np.sort(np.argpartition(np.abs(estimates),-3)[-3:])
        correct+=np.array_equal(recovered,tones) and np.array_equal(np.sign(estimates[tones]),np.sign(theta))
    print(f'Illustrative compressed three-mode recovery: {correct}/300, '
          f'{n} actual samples in one {M}-slot period, v={v}; not a uniform guarantee.')


if __name__=='__main__':
    generator=np.random.default_rng(72115)
    finite_risk(generator)
    verify_late_clock()
    sparse_rows(generator)
