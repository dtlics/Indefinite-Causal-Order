"""Finite-aperture information for a power-law horizon mode. Standard library only."""

from cmath import exp as cexp
from math import ceil, cos, cosh, exp, log, pi, sin, sinh, sqrt, tanh


def integrate(f, length, n=2048):
    assert n % 2 == 0
    step = length/n
    return step*(f(0) + f(length) + sum((4 if i % 2 else 2)*f(i*step) for i in range(1,n)))/3


def sign_mean_and_slope(epsilon, length):
    def f(r):
        return (1-r/length)*sin(epsilon*r)/sinh(r/2) if r else 2*epsilon

    def df(r):
        return (1-r/length)*r*cos(epsilon*r)/sinh(r/2) if r else 2.

    return integrate(f,length)/pi, integrate(df,length)/pi


def series_check(epsilon, length, terms=24000):
    # 1/sinh(r/2)=2 sum exp[-(k+1/2)r]. Integrate each exponential with the triangular window.
    total = 0.
    for k in range(terms):
        z = k+.5-1j*epsilon
        total += (1/z - (1-cexp(-z*length))/(length*z*z)).imag
    # |sin(epsilon*r)|<=|epsilon|r gives a bound on the omitted integrals.
    error_bound = 2*abs(epsilon)/(pi*(terms-0.5))
    return 2*total/pi,error_bound


def main():
    epsilon=.25
    length=log(16)
    mean,slope=sign_mean_and_slope(epsilon,length)
    other,bound=series_check(epsilon,length)
    assert abs(mean-other) < bound
    delta=0.000001
    finite_diff=(sign_mean_and_slope(epsilon+delta,length)[0]-sign_mean_and_slope(epsilon-delta,length)[0])/(2*delta)
    assert abs(finite_diff-slope) < 2e-8
    sign_fi=slope*slope/(1-mean*mean)
    assert abs(sign_fi-.68288586328026) < 1e-11
    unfiltered,filtered=length**2/16,4*length**2/27
    for i in range(1001):
        f=i/1000
        assert (length*f*(1-f))**2 <= unfiltered+1e-13
        assert (length*f)**2*(1-f) <= filtered+1e-13
    full=length**2/3
    # For Fourier readout of the log coordinate the parameter derivative's squared norm
    # is the variance of u about its mean; the centered transform is real.
    assert abs(4*integrate(lambda u:(u-length/2)**2,length)/length-full) < 1e-12
    # Direct quadrature of the state overlap, independent of the sinc expression.
    ov=abs(integrate(lambda u:cexp(2j*epsilon*u),length)/length)
    assert abs(ov-sin(epsilon*length)/(epsilon*length)) < 1e-13
    n=ceil(log(.19)/(2*log(ov)))
    p=lambda N:(1+sqrt(1-ov**(2*N)))/2
    assert n==11 and p(10)<.95<p(11)
    # Convergence of the sign law for successively wider windows.
    errors=[abs(sign_mean_and_slope(epsilon,L)[0]-tanh(pi*epsilon)) for L in (12,24,48,96)]
    assert all(a>b for a,b in zip(errors,errors[1:]))
    print(f'log aperture {length:.9f}, momentum sign mean {mean:.9f}, ideal infinite mean {tanh(pi*epsilon):.9f}')
    print(f'FI full log Fourier {full:.9f}, momentum sign {sign_fi:.9f}, dilation timing bit {unfiltered:.9f}, flagged dilation bit {filtered:.9f}')
    print(f'Ideal collective ordinary decision at 10 and 11 packets: {p(10):.9f}, {p(11):.9f}')


if __name__=='__main__':
    main()
