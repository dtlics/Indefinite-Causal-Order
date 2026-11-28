"""Finite angular grid, optimal phase-state decision and wrapped camera likelihood."""

from itertools import product
from math import ceil, cos, degrees, exp, log, pi, radians, sqrt
import numpy as np


def trace_distance(a,b):
    return np.abs(np.linalg.eigvalsh(a-b)).sum()/2


def state_programs(n,r):
    avgs=[]
    for h in (0,1):
        density=np.zeros((2**n,2**n),complex)
        for s in range(n):
            z=r*np.exp(1j*pi*(2*s+h)/n)
            local=np.array([[1,z.conjugate()],[z,1]])/2
            joint=np.ones((1,1))
            for _ in range(n):
                joint=np.kron(joint,local)
            density+=joint/n
        avgs.append(density)
    difference=avgs[0]-avgs[1]
    corners=np.zeros_like(difference)
    corners[0,-1]=corners[-1,0]=2*(r/2)**n
    np.testing.assert_allclose(difference,corners,atol=1e-13)
    assert np.isclose(trace_distance(*avgs),2**(1-n)*r**n)


def grid_moments(n):
    theta=(2*np.arange(n)+np.array([[0],[1]]))*pi/n
    for freq in range(-n,n+1):
        moments=np.exp(1j*freq*theta).mean(axis=1)
        if abs(freq)<n:
            assert abs(moments[0]-moments[1])<1e-12
        else:
            np.testing.assert_allclose(moments,[1,-1],atol=1e-12)


def camera(r,n,width,k):
    rc=r*exp(-(k*width)**2)
    return .5+2/pi*sum((-1)**ell*rc**(n*(2*ell+1)**2)/(2*ell+1) for ell in range(70))


def wrapped_density(x,sigma):
    windings=np.arange(-ceil(7*sigma/pi)-3,ceil(7*sigma/pi)+4)
    return np.exp(-.5*((x[...,None]+2*pi*windings)/sigma)**2).sum(axis=-1)/(sqrt(2*pi)*sigma)


def camera_likelihood(n,sigma,rng):
    for _ in range(30):
        x=rng.uniform(-pi,pi,n)
        # Direct likelihood ratio, evaluated independently of sum sufficiency.
        likes=[sum(wrapped_density(x-pi*(2*s+h)/n,sigma).prod() for s in range(n))
               for h in (0,1)]
        score=float(np.cos(x.sum()))
        sum_like=[wrapped_density(np.asarray(x.sum()-h*pi),sqrt(n)*sigma) for h in (0,1)]
        assert np.isclose(likes[0]/sum(likes),sum_like[0]/sum(sum_like),atol=2e-13)
        assert (likes[0]>=likes[1])==(score>=0)
    q=2**14
    # Integrate the better of the two sum likelihoods. Midpoints avoid ties.
    t=2*pi*(np.arange(q)+.5)/q-pi
    density=np.maximum(wrapped_density(t,sqrt(n)*sigma),wrapped_density(t-pi,sqrt(n)*sigma))
    assert abs(pi*density.mean()-camera(exp(-sigma*sigma/2),n,0,4))<1e-8


def cutoff(p,r,n,k):
    lo,hi=0.,.5
    for _ in range(60):
        mid=(lo+hi)/2
        if camera(r,n,mid,k)>p:
            lo=mid
        else:
            hi=mid
    return degrees((lo+hi)/2)


def verify_noisy_bit_simulator(n):
    # A two-point jitter tests the construction without relying on Gaussian integrals.
    angle=.37
    r=cos(angle)
    jitter=np.array(list(product((-angle,angle),repeat=n)))
    physical_noise=jitter
    modified=jitter-jitter.mean(axis=1)[:,None]
    for h in (0,1):
        t=pi*(2*np.arange(n)+h)/n
        for d in product((-1,0,1),repeat=n):
            order=sum(d)
            source=np.exp(1j*(physical_noise@d)).mean()*np.exp(1j*t*order).mean()
            synthetic_noise=np.exp(1j*(modified@d)).mean()
            distribution=[(1+(1 if bit==h else -1)*r**n)/2 for bit in (0,1)]
            grid_avg=sum(distribution[bit]*np.exp(1j*pi*(2*np.arange(n)+bit)*order/n).mean()
                         for bit in (0,1))
            assert np.isclose(source,synthetic_noise*grid_avg,atol=2e-13)


def minimum_blocks(visibility,keep,target):
    flip=(1-visibility)/2
    likelihood=np.array([1.])
    for count in range(1,1000):
        likelihood=np.convolve(likelihood,[keep*flip,1-keep,keep*(1-flip)])
        error=likelihood[:count].sum()+likelihood[count]/2
        if error<=target:
            return count,error
    raise AssertionError("Block budget insufficient")


def main():
    rng=np.random.default_rng(8932)
    r,k,n=.95,4,4
    for size in range(1,8):
        for r_test in (.2,.5,r):
            state_programs(size,r_test)
        grid_moments(size)
    for size in range(1,6):
        verify_noisy_bit_simulator(size)
    coherent_blocks=minimum_blocks(r**n,1,.01)
    saved_blocks=minimum_blocks(r**n,2**(1-n),.01)
    assert coherent_blocks[0]==5 and saved_blocks[0]==53
    print(f"Blocks to 1% gate error: coherent {coherent_blocks}, stored {saved_blocks}.")
    for length in (2,3,4,5):
        for sigma in (.45,.8,1.1):
            camera_likelihood(length,sigma,rng)
    for h,s in product((0,1),range(n)):
        z=r*np.exp(1j*pi*(2*s+h)/n)
        assert np.isclose(z**n,(-1)**h*r**n)
    coherent=(1+r**n)/2
    reset=(1+r**n*2**(1-n))/2
    noisy=(1+(.9*.98*r)**n)/2
    sc=degrees(sqrt(-log(r))/k)
    print(f"Site jitter {sc:.6f} deg. Coherent {coherent:.8f}; stored {reset:.8f}; noisy {noisy:.8f}.")
    for spread in (0,5,7):
        print(f"Camera {spread} deg: {camera(r,n,radians(spread),k):.8f}.")
    thresholds=[cutoff(p,r,n,k) for p in (coherent,noisy)]
    np.testing.assert_allclose(thresholds,[3.4450182,6.1761329],atol=1e-6)
    print("Crossover angles:",[round(x,6) for x in thresholds])


if __name__=="__main__":
    main()
