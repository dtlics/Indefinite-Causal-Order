"""Two positive temperatures with matched force noise. Python 3, standard library."""

from cmath import exp as cexp
from math import asin, ceil, exp, floor, isclose, log, pi, sin, sqrt


def ordered_angle(H, low, high, cap, attenuation=1.):
    return cap * sqrt(H) * (asin(attenuation * high / H) - asin(attenuation * low / H))


def switch_success(n, low, high, cap, H, attenuation=1., external_visibility=1.):
    visibility = external_visibility * exp(-2*H*(1-attenuation)*cap**2)
    return (1 + visibility**n * abs(sin(n*attenuation*(high-low)*cap**2))) / 2


def check_kernel(H, h, u, up, v, vp):
    # Compare the physical Weyl product to numerical integration of the meter simulator.
    z, zp = sqrt(h)*complex(u, v), sqrt(h)*complex(up, vp)
    phase = h*(u*v-up*vp) + (zp.conjugate()*z).imag
    physical = cexp(1j*phase-H/(2*h)*abs(z-zp)**2)
    jump = sqrt(H-h**2/H)
    initial = exp(-jump**2*(u-up)**2/2)
    dx = sqrt(H)/120
    summed = 0j
    for j in range(-1200, 1201):
        x = j*dx
        density = exp(-((x-2*h*u)**2+(x-2*h*up)**2)/(4*H))/sqrt(2*pi*H)
        summed += dx * density * cexp(1j*x*(v-vp))
    assert abs(initial*summed - physical) < 1e-11


def majority_success(n, mean):
    # Relative binomial masses starting at their mode avoid underflow.
    assert n % 2 == 1
    p = (1 + mean)/2
    mode = floor((n+1)*p)
    total, correct = 1., float(mode > n//2)
    weight = 1.
    for k in range(mode, 0, -1):
        weight *= k*(1-p)/((n-k+1)*p)
        total += weight
        if k-1 > n//2:
            correct += weight
    weight = 1.
    for k in range(mode, n):
        weight *= (n-k)*p/((k+1)*(1-p))
        total += weight
        if k+1 > n//2:
            correct += weight
    return correct / total


if __name__ == '__main__':
    low, high, H, cap = .5, 1., 201., .2
    for h, gamma in ((high, 201.), (low, 402.)):
        assert gamma*h == H
        for strengths in ((.15, -.08, .17, .04), (.2, .2, .025, -.025), (-.04, .07, -.06, .03)):
            check_kernel(H, h, *strengths)
        # The two derivative norms come from the Gaussian record and the first dephasing.
        q = sqrt(H-h*h/H)
        qp = -h/(H*q)
        assert isclose(1/H + qp*qp, H/(H**2-h*h))
        step = 1e-5
        overlap_angle = (asin((h+step)/H)-asin((h-step)/H))*sqrt(H)/(2*step)
        assert isclose(overlap_angle**2, H/(H**2-h*h), rel_tol=5e-10)

    for damping, visibility, n in ((0., 1., 17), (.0002, .99, 24)):
        eta = exp(-damping/2)
        angle = ordered_angle(H, low, high, cap, eta)
        ordinary_floor = ceil((asin(1/3)/angle)**2)
        ordered_upper = (1+sin(min(pi/2, angle*sqrt(n))))/2
        switched = switch_success(n, low, high, cap, H, eta, visibility)
        assert switched > 2/3 > ordered_upper
        if damping == 0:
            assert ordinary_floor == 2322
            assert switch_success(n-1, low, high, cap, H) < 2/3
        print(f'decay product {damping}, external visibility {visibility}, specimens {n}: '
              f'switch {switched:.8f}, ordinary upper {ordered_upper:.8f}, ordinary floor {ordinary_floor}')

    read_difference = 1/sqrt(H)
    mean = exp(-.5)*sin((high-low)*cap*read_difference)
    success = majority_success(12001, mean)
    assert success > 2/3 and read_difference <= 2*cap
    print(f'Ordinary pump-Ramsey, 12001 specimens: mean {mean:.9f}, majority success {success:.8f}')
    print('Temperature ratio:', log((201+1)/(201-1))/log((402+1)/(402-1)))
