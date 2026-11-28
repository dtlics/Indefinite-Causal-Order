"""Verify vacuum-input thermal-attenuator comparisons. The finite inequalities use fractions."""

from fractions import Fraction as F
from math import sqrt
import numpy as np


def fisher(rows):
    return [[sum(row[i]*row[j]/row[0] for row in rows) for j in (1,2)] for i in (1,2)]


def profile(matrix):
    return matrix[0][0]-matrix[0][1]**2/matrix[1][1]


def probabilities(w,t,k):
    g=1+w
    mu=w*(1+t*t)
    d=mu**k/(1+mu)**(k+1)
    x=(2*t*w/g**2)**k/g**2
    d_mu=d*(k-mu)/(mu*(1+mu))
    return (d,2*w*t*d_mu,(1+t*t)*d_mu),(x,k*x/t,(k/w-2*(k+1)/g)*x)


def switch_records(w,t,last):
    rows=[]
    for k in range(last+1):
        d,x=probabilities(w,t,k)
        rows.extend([[(di+sign*xi)/2 for di,xi in zip(d,x)] for sign in (-1,1)])
    return rows


def full_known_noise_upper(w,t,last):
    """Sum low counts exactly. Bound each tail denominator by its worst remaining ratio."""
    g=1+w
    mu=w*(1+t*t)
    index=last+1
    d,x=probabilities(w,t,index)
    assert 2*t*w*(1+mu)/(g**2*mu)<1
    low=sum(row[1]**2/row[0] for row in switch_records(w,t,last))
    target_tail=(2*w*t)**2/(mu*(1+mu))
    for k in range(index):
        diag,_=probabilities(w,t,k)
        target_tail -= diag[1]**2/diag[0]
    ratio=(2*t*w/g**2)**2*(1+mu)/mu
    cross_tail=(1+mu)/(g**4*t**2)*(
        ratio*(1+ratio)/(1-ratio)**3 - sum(k*k*ratio**k for k in range(index)))
    return low+(target_tail+cross_tail)/(1-x[0]/d[0])


def single_pair_ceiling(w,t):
    """Bound the one-excitation input for every splitting, then include multi-photon events."""
    g=1+w
    z=w/g
    remaining=1-t*t/g
    coefficient= z+t*t*(1-w)/g**2
    a=4/g+4*t*t*z/(g*g*remaining)
    b=4*t*t*(1+w*g)/g**4
    c=4*t*t/(g**3*remaining)
    limit=F(383,125)
    polynomial=(limit,limit*(coefficient-1)-c-a,a-b+c*(1-coefficient))
    assert polynomial[2]>0 and polynomial[1]**2 < 4*polynomial[0]*polynomial[2]
    p_one=w/g**2
    return p_one*limit+4*(w-p_one)/(g-t*t)


def stored_photon(w,t):
    g=1+w
    y,overlap=F(225,346),F(165,346)
    assert overlap**2 == y*(1-y)
    occupied=1-(1-w/g**2)**5
    dose=occupied*y/3
    total=(1-y+y*(w/g+t*t*(1-w)/g**2))/g
    total_t=2*y*t*(1-w)/g**3
    total_w=y*(1/g**2+t*t*(-1/g**2-2*(1-w)/g**3))/g-total/g
    difference=2*t*overlap/g**2
    rows=[((total+sign*difference)/2,(total_t+sign*difference/t)/2,
           (total_w-2*sign*difference/g)/2) for sign in (-1,1)]
    rows.append((1-total,-total_t,-total_w))
    matrix=[[occupied*a for a in row] for row in fisher(rows)]
    matrix[1][1]+=5/(w*g)
    return dose,profile(matrix)/3


def finite_example():
    w,t=F(1,48),F(1,10)
    rows=switch_records(w,t,2)
    rows.append([int(i==0)-sum(row[i] for row in rows) for i in range(3)])
    sw=profile(fisher(rows))
    ordinary=single_pair_ceiling(w,t)
    sw_ceiling=full_known_noise_upper(w,t,4)
    dose,pooled=stored_photon(w,t)
    local_oscillator=4*w/(1+2*w)
    assert sw > F(11477,10000)*ordinary
    assert sw_ceiling<F(74243,10**6) and pooled>sw_ceiling and dose<w
    assert local_oscillator==F(2,25) and local_oscillator>sw_ceiling
    print(f"Fresh pair: switch nuisance-adjusted FI >= {float(sw):.10f}, "
          f"passive ordinary <= {float(ordinary):.10f}; gain >= {float(sw/ordinary-1):.6%}.")
    print(f"Full switch known-background FI <= {float(sw_ceiling):.10f}. "
          f"Six-contact ordinary FI {float(pooled):.10f} per two contacts, "
          f"dose {float(dose):.10f} vs {float(w):.10f}. Coherent comparator {float(local_oscillator):.8f}.")
    w,t=F(1,10),F(1,2)
    quiet=1/(1+w)**2
    switched=(1/(1+(1+t*t)*w)+quiet)/2
    assert switched>quiet
    print(f"Bath detection (w=0.1, t=0.5): ordinary hit {float(1-quiet):.9f}, "
          f"switched hit {float(1-switched):.9f}.")


def transfer_check():
    rng=np.random.default_rng(4201)
    for _ in range(100):
        t,z,n,b=rng.uniform([0,0,.001,0],[1,1,1.3,1.1])
        u=sqrt(1-t*t)
        first=np.array([[t,u,0],[-u,t,0],[0,0,1]])
        second=np.array([[t,0,u],[0,1,0],[-u,0,t]])
        f,r=second@first,first@second
        factor=np.diag([z,1,1])
        for initial in (0.,b,n):
            covariance=np.diag([initial,n,n])
            diag=1/np.linalg.det(np.eye(3)+covariance@(np.eye(3)-f.T@factor@f))
            cross=1/np.linalg.det(np.eye(3)+covariance@(np.eye(3)-r.T@factor@f))
            w=n*(1-t*t)
            mean=t**4*initial+n*(1-t**4)
            a=(1+w)**2+initial*((1+w)**2-2*t*(w+1-t*t))
            slope=2*t*w+initial*(t**4+2*t*w*(1-t)+w*w)
            np.testing.assert_allclose([diag,cross],[1/(1+mean*(1-z)),1/(a-slope*z)])
        identity=np.eye(3)
        parity=np.diag([-1,1,1])
        parity_echo=first.T@parity@first@parity
        equilibrium=np.linalg.det(identity+n*(identity-r.T@f))
        parity_denominator=np.linalg.det(identity+n*(identity-parity_echo))
        np.testing.assert_allclose(
            [equilibrium,parity_denominator],
            [1+n*(n+1)*(1-t)**2*(4-(1-t)**2),1+4*(1-t*t)*n*(n+1)])
        assert parity_denominator>equilibrium
    print("All 300 thermal-occupation / three-mode passive determinant comparisons passed.")


if __name__ == "__main__":
    finite_example()
    transfer_check()
