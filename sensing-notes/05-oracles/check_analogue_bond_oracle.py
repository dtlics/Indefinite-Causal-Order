"""Checks for an addressed spin-response oracle with unknown rotation areas."""

from fractions import Fraction as F
from math import acos, asin, ceil, comb, cos, exp, expm1, factorial, log, pi, sin, sqrt

import numpy as np


def physical_phases():
    i = np.eye(2)
    x = np.array([[0,1],[1,0]], dtype=complex)
    y = np.array([[0,-1j],[1j,0]], dtype=complex)
    z = np.diag([1,-1])
    a, b = np.kron(x,i), np.kron(i,y)
    p, r = np.kron(x,x), np.kron(z,z)
    c, unit = a@b, np.eye(4)
    tag_free = (unit+c)/2
    for area in (0., .13, pi/2, 1.83, pi, 2*pi-.09):
        for fired in (0,1):
            for noise in (0,1):
                background = r if noise else unit
                gap = background@(cos(fired*area/2)*unit-1j*sin(fired*area/2)*p)@r
                for inverse in (False,True):
                    programmed = b@gap@b if inverse else gap
                    sign = -1 if inverse else 1
                    phase = -(-1)**noise
                    kick = cos(fired*area)*unit+1j*sign*sin(fired*area)*p
                    assert np.allclose(a@programmed@a, phase*programmed)
                    assert np.allclose(b@programmed@b, phase*programmed@kick)
                    assert np.allclose(programmed@p, p@programmed)
                # Two-pulse response with a fresh C=+ specimen, no end correction.
                kick = cos(fired*area)*unit+1j*sin(fired*area)*p
                assert np.allclose(a@gap@b@tag_free, phase*gap@tag_free)
                assert np.allclose(b@gap@a@tag_free, phase*gap@kick@tag_free)
    for theta in (.1, pi/2, 2.7, -4.8):
        packet = np.exp(1j*theta*np.arange(3))/sqrt(3)
        assert abs(abs(sum(packet)/sqrt(3))**2 - (1+2*cos(theta))**2/9) < 1e-13


def upper_tail(k, threshold, probability):
    return sum(comb(k,j)*probability**j*(1-probability)**(k-j)
               for j in range(threshold,k+1))


def count_feedback(search_given_completion):
    phases = np.arange(8)
    decode = np.exp(-2j*np.pi*np.outer(phases, phases)/8)/sqrt(8)
    for count in range(18):
        readout = decode @ (np.exp(2j*np.pi*count*phases/8)/sqrt(8))
        assert abs(abs(readout[count%8])-1) < 1e-12
    for deficit in range(1,30):
        for count in range(61):
            assert deficit-abs(deficit-count) >= 1-abs(1-count)
    n, mu, parameter = 16400, .25, .06
    moment = exp(-mu)+exp(-2*parameter)*(exp(mu*expm1(parameter))-exp(-mu))
    deadline = exp(3000*parameter+n*log(moment))
    overflow = exp(-mu)*mu**8/factorial(8)/(1-mu/9)
    bits = 3*float(upper_tail(7,4,F(1,100)))
    guarantee = search_given_completion*(1-deadline-n*(overflow+bits))
    assert deadline < .00964 and n*overflow < .000005 and guarantee > .96755
    assert ceil((.95*4096-1)/(1-exp(-mu))) == 17587
    print(f"Poisson train: {n} windows, conservative success {guarantee:.9f}, "
          "classical minimum 17587")


def finite_limits():
    off = 1-F(95,96)**2
    false_positive = upper_tail(15,6,off)
    missed = upper_tail(15,10,F(1,9))
    error = max(false_positive, missed)
    assert error < F(506254,10**12)
    m, grover_steps = 4096, 50
    angle = acos(abs(cos((2*grover_steps+1)*asin(1/sqrt(m)))))
    geometry = sin(angle-2*grover_steps*asin(sqrt(float(error))))**2
    assert geometry > .9938434
    total, needed, pulse = 12500, 4*15*grover_steps, F(1,4)
    # Exact probability mass of the first 'needed' binomial outcomes.
    # The recurrence works with integer weights since pulse=1/4.
    term, bad = 3**total, 0
    for j in range(needed):
        bad += term
        numerator = term*(total-j)
        denominator = 3*(j+1)
        assert numerator % denominator == 0
        term = numerator//denominator
    enough = 1-F(bad,4**total)
    failure = upper_tail(7,4,F(1,100))
    # Bernoulli's inequality avoids towering exact rational powers.
    good_readout = 1-total*failure
    exact_lower = float(enough*good_readout)*geometry
    assert exact_lower > .98
    freq = needed/total
    kl = freq*log(freq/float(pulse))+(1-freq)*log((1-freq)/(1-float(pulse)))
    chernoff = (1-exp(-total*kl))*float(good_readout)*geometry
    assert chernoff > .9553
    assert ceil((F(95,100)*m-1)/pulse)==15561
    print(f"phase filter, false/miss <= {float(false_positive):.9g}, {float(missed):.9g}")
    print(f"conditional search >= {geometry:.9f}, sufficient-pulse probability {float(enough):.9f}")
    print(f"12500 launches, seven noisy references: success lower limit {exact_lower:.9f}; "
          f"Chernoff-only lower limit {chernoff:.9f}")
    print(f"one-classical-location lower limit: 15561 launches")
    count_feedback(geometry)
    # Smaller continuous-error window around the two ideal marks.
    m, steps, n = 64, 6, 44
    angle = acos(abs(cos((2*steps+1)*asin(1/sqrt(m)))))
    tolerance = sin(angle-steps*pi/180)**2 * float(upper_tail(n,steps,pulse))
    assert tolerance > .95267
    print(f"one-degree area variation, 44 perfectly heralded attempts: {tolerance:.9f}")


if __name__ == "__main__":
    physical_phases()
    finite_limits()
