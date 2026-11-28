"""Verify a mis-set bosonic parity contact by independent Fock sums."""

from cmath import exp as cexp
from math import ceil, cosh, factorial, log, pi, sinh, sqrt, tanh


def gaussian_fringe(n, h, loss, a, b):
    delta = a+b
    forward, back = cexp(1j*delta), cexp(-1j*delta)
    no_loss = 1+h*((n+1)**2*(1-forward)+n*n*(1-back))
    increment = loss*(1-cexp(-1j*a))*(n+h*((n+1)**2*forward-n*n))
    return 1/(no_loss+increment)


def fock_fringe(n, squeeze, loss, a, b):
    f, t, c = 1-loss+loss*cexp(-1j*a), tanh(squeeze), 1/cosh(squeeze)
    out, mass = 0j, 0.0
    for i in range(9):
        for j in range(9):
            weight = (n/(n+1))**(i+j)/(1+n)**2
            for g in range(-min(i,j),20):
                scale = sqrt(factorial(i)*factorial(j)*factorial(i+g)*factorial(j+g))
                amp = scale*sum(
                    (-1)**k*t**(2*k+g)*c**(i+j-2*k+1)
                    /(factorial(k)*factorial(k+g)*factorial(i-k)*factorial(j-k))
                    for k in range(max(0,-g), min(i,j)+1)
                )
                mass += weight*amp*amp
                out += weight*amp*amp*cexp(1j*(a+b)*g)*f**(i+g)
    return out, 1-mass


def location_bound(a, b):
    K, eta, v, rho = 64, .8, .9, .75
    healthy = gaussian_fringe(1,.5,0,a,b)
    affected = gaussian_fringe(1,.5,.04,a,b)
    magnitude = abs(healthy)**(K//2)
    t0, t1 = (1-v*magnitude)/2, (1-v*magnitude*(affected/healthy).real)/2
    W = [[eta*t, eta*(1-t), 1-eta] for t in (t0,t1)]
    same, exponent = (K/2-1)/(K-1), 1/(1+rho)
    z = sum(0.5*W[x][y]**exponent * (
        same*W[x][y]**exponent+(1-same)*W[1-x][y]**exponent)**rho
        for x in (0,1) for y in range(3))
    M = ceil((rho*log(K-1)-log(.1))/(-log(z)))
    return magnitude, t0, t1, M


if __name__ == "__main__":
    for n,squeeze in ((.05,.2),(.18,.35)):
        for loss in (0,.1,.4):
            for a,b in ((.3,1.1),(.97*pi,1.03*pi),(.9*pi,1.06*pi)):
                direct, omitted = fock_fringe(n,squeeze,loss,a,b)
                cf = gaussian_fringe(n,sinh(squeeze)**2,loss,a,b)
                assert 0 <= omitted < 1e-6
                assert abs(direct-cf) <= omitted+2e-12
    for summed_error, expected in ((0,1682),(.005,1903),(.0075,2189),(.01,2611),(.03,17911)):
        a = pi*(1+summed_error/2)
        magnitude, t0, t1, M = location_bound(a,a)
        assert M == expected
        print(f"sum error {summed_error:.4f} pi, magnitude {magnitude:.8f}, "
              f"dark {t0:.8f}/{t1:.8f}, M={M}")
    magnitude,t0,t1,M = location_bound(.97*pi,1.03*pi)
    assert abs(magnitude-1) < 2e-12 and M == 1686
    print(f"Opposite errors: magnitude {magnitude:.8f}, dark {t0:.8f}/{t1:.8f}, M={M}")
