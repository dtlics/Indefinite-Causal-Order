"""Ordinary and switched readout of proper Gaussian displacements, with thermal tags.

s = E|alpha|^2 = E|beta|^2, c = E[conj(alpha) beta], H = s^2-|c|^2.
All misses below are probabilities of retaining the specified tags and a bright
control when one is measured. The zero-force source has miss probability one.
"""

import cmath
from math import cos, exp, factorial, isclose, pi, sin, sqrt


def quadrature(a, b, n):
    """Gauss-Legendre nodes and weights for a finite real interval."""
    points = []
    for k in range((n + 1) // 2):
        x = cos(pi * (k + 0.75) / (n + 0.5))
        for _ in range(30):
            older, current = 0., 1.
            for j in range(1, n + 1):
                older, current = current, ((2*j - 1)*x*current - (j-1)*older) / j
            derivative = n * (x * current - older) / (x*x - 1)
            step = current / derivative
            x -= step
            if abs(step) < 2e-16:
                break
        weight = (b-a) / ((1-x*x) * derivative**2)
        for sign in (-1, 1) if abs(x) > 1e-15 else (1,):
            points.append(((b+a + sign*(b-a)*x)/2, weight))
    return sorted(points)


# Exponential radial intensity and standard-normal Cartesian fluctuation.
RADIAL = [(x, w*exp(-x)) for x,w in quadrature(0., 40., 112)]
NORMAL = [(z, w*exp(-z*z/2)/sqrt(2*pi)) for z,w in quadrature(-10., 10., 112)]


def number_kernel(theta, gamma, u):
    return 1 / (1 + gamma*u*(1-cos(theta)) - 1j*u*sin(theta))


def number_miss(gamma, u):
    return 1 / sqrt(1 + 2*gamma*u + u*u)


def parity_joint(gamma, u, first, last):
    return (1 + first/gamma + last/(gamma+2*u) + first*last/(1+2*gamma*u)) / 4


def laguerre(n, k, x):
    """Associated Laguerre polynomial L_n^(k)(x)."""
    if n == 0:
        return 1.
    older, current = 1., 1 + k - x
    for j in range(1, n):
        older, current = current, ((2*j+1+k-x)*current - (j+k)*older)/(j+1)
    return current


def fock_transition(n, m, x):
    small, big = min(n, m), max(n, m)
    gap = big-small
    return (exp(-x) * x**gap * factorial(small)/factorial(big)
            * laguerre(small, gap, x)**2)


def fixed_number_return(mean, x):
    """Sum initial thermal populations times the exact Fock return probabilities."""
    ratio = mean / (1+mean)
    weight = 1-ratio
    older, current = 0., exp(-x/2)
    n, total = 0, 0.
    while weight > 1e-16*(1-ratio):
        total += weight * current*current
        older, current = current, ((2*n+1-x)*current - n*older)/(n+1)
        n += 1
        weight *= ratio
    return total


def gaussian_phase(mean, stdev):
    return sum(w*cmath.exp(1j*(mean+stdev*z)) for z,w in NORMAL)


def check_one_mode_tags():
    assert isclose(sum(w for _,w in NORMAL), 1., abs_tol=2e-14)
    assert isclose(sum(w for _,w in RADIAL), 1., abs_tol=2e-14)
    for mean, u in [(0., 0.7), (0.5, 0.35), (1., 0.936), (10., 0.02)]:
        gamma = 2*mean+1
        moment = sum(number_kernel(2*pi*j/1024, gamma, u) for j in range(1024))/1024
        raw_fock = sum(w * fixed_number_return(mean, u*x) for x,w in RADIAL)
        assert abs(moment - number_miss(gamma, u)) < 2e-13
        assert abs(raw_fock - moment) < 2e-13
        probabilities = [parity_joint(gamma, u, p, q) for p in (-1,1) for q in (-1,1)]
        assert min(probabilities) >= -1e-14
        assert isclose(sum(probabilities), 1., abs_tol=1e-14)

    # Independent fixed-kick number-basis check of the characteristic function
    # and both parity tags. Small thermal occupation keeps the truncation tiny.
    mean, x = 0.35, 0.68
    gamma = 1 + 2*mean
    table = [[mean**n/(1+mean)**(n+1) * fock_transition(n,m,x)
              for m in range(60)] for n in range(30)]
    for t in [-2.1, 0., 0.35, 1.7, pi]:
        characteristic = sum(p*cmath.exp(1j*t*(m-n)) for n,row in enumerate(table)
                             for m,p in enumerate(row))
        theory = cmath.exp(-gamma*x*(1-cos(t))+1j*x*sin(t))
        assert abs(characteristic-theory) < 2e-13
    for first in (-1,1):
        for last in (-1,1):
            direct = sum(p for n,row in enumerate(table) for m,p in enumerate(row)
                         if (-1)**n == first and (-1)**m == last)
            fixed = (1 + first/gamma + last*exp(-2*x/gamma)/gamma
                     + first*last*exp(-2*gamma*x))/4
            assert abs(direct-fixed) < 2e-13
            averaged = sum(w*(1 + first/gamma + last*exp(-2*0.35*y/gamma)/gamma
                              + first*last*exp(-2*gamma*0.35*y))/4 for y,w in RADIAL)
            assert abs(averaged-parity_joint(gamma, 0.35, first, last)) < 2e-13


def check_uniform_rotations():
    phases = [cmath.exp(2j*pi*(k+0.5)/1024) for k in range(1024)]
    cases = 0
    for s in [0., 1e-7, .01, .36, .75, 1., 10., 100.]:
        for r in [0., .3, .95, 1.]:
            for angle in [0., 0.2, pi/2, 2.71, pi]:
                c = s*r*cmath.exp(1j*angle)
                h = max(0., s*s - abs(c)**2)
                switched_dark = (1 - (1/(1+h-2j*c.imag)).real)/2
                for gamma in [1., 3., 21.]:
                    # Var(exp(i phi)*alpha + beta), using c=E[conj(alpha) beta].
                    us = [max(0., 2*s + 2*(phase.conjugate()*c).real) for phase in phases]
                    ordinary_dark = 1-sum(number_miss(gamma, u) for u in us)/len(us)
                    # The zero-temperature expression after uniform phase averaging.
                    lower = 1-1/sqrt(1+4*s+4*h)
                    assert ordinary_dark >= lower-8e-13
                    assert lower >= switched_dark-8e-14
                    if gamma == 1:
                        assert abs(ordinary_dark-lower) < 8e-13
                    cases += 1
    return cases


def check_echo(s, c, mean):
    gamma, h = 2*mean+1, max(0., s*s-abs(c)**2)
    switched = 1/(1+h-2j*c.imag)
    echo = 1/(1+2*gamma*s+4*h-4j*c.imag)
    # Conditional on |beta|^2/s=x, Im(beta*conj(alpha)) is a real Gaussian
    # with mean Im(c)*x and variance H*x/2. Average its phase numerically.
    switch_integral = sum(w*gaussian_phase(2*c.imag*x, sqrt(2*h*x)) for x,w in RADIAL)
    echo_integral = sum(w*exp(-2*gamma*s*x)*gaussian_phase(4*c.imag*x, sqrt(8*h*x))
                        for x,w in RADIAL)
    assert abs(switch_integral-switched) < 2e-12
    assert abs(echo_integral-echo) < 2e-12
    if c.imag == 0:
        assert echo.real <= switched.real+1e-14
    return echo


def check_matched_tags(s, c, mean):
    gamma, u, h = 2*mean+1, 2*(s+c), s*s-c*c
    ordinary_parity = (1 + 1/(1+2*gamma*u))/2
    ordinary_fock = number_miss(gamma, u)
    switch_parity = (1 + 1/(1+h) + 1/(1+2*gamma*u) + 1/(1+2*gamma*u+h))/4
    switch_fock = (ordinary_fock + 1/sqrt((1+h)**2+2*gamma*u*(1+h)+u*u))/2
    # z=alpha+beta and beta-alpha are independent for real c and equal powers.
    # Conditional on |z|^2/u=x, the area phase has variance 2*H*x.
    parity_integral = 0.
    fock_integral = 0.
    for x,w in RADIAL:
        bright = (1+gaussian_phase(0., sqrt(2*h*x)).real)/2
        parity_integral += w*bright*(1+exp(-2*gamma*u*x))/2
        fock_integral += w*bright*fixed_number_return(mean, u*x)
    assert abs(parity_integral-switch_parity) < 2e-13
    assert abs(fock_integral-switch_fock) < 2e-13
    assert switch_fock <= ordinary_fock + 1e-14
    assert switch_parity <= ordinary_parity + 1e-14
    dark = (1-1/(1+h))/2
    echo = check_echo(s, complex(c), mean)
    return [dark, 1-ordinary_parity, 1-switch_parity,
            1-ordinary_fock, 1-switch_fock, (1-echo.real)/2]


if __name__ == '__main__':
    check_one_mode_tags()
    count = check_uniform_rotations()
    for s,c,mean in [(0.36, 0.12+0.22j, 1.), (0.01, -0.009j, 10.), (0.4, 0.4j, 0.)]:
        check_echo(s, c, mean)
    print(f'Passed number-characteristic, parity-joint, conditional Gaussian and {count} uniform-rotation checks.')
    print('click probabilities: switch alone | ordinary parity | switch+parity | ordinary number | switch+number | ordered echo')
    for s, r, mean in [(0.01, 0., 10.), (0.36, 0.3, 1.)]:
        values = check_matched_tags(s, r*s, mean)
        print(f's={s:g}, c/s={r:g}, nbar={mean:g}: ' + ' | '.join(f'{value:.10f}' for value in values))
