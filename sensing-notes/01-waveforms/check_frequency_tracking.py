"""Finite, causal frequency tracking with one photon per captured pair."""

import math


def weights(n):
    return [2*(n-j)/(n*(n+1)) for j in range(n)]


def age_and_weight(n, dwell, reset=0):
    age = dwell/2 + (dwell+reset)*(n-1)/3
    quadratic = 2*(2*n+1)/(3*n*(n+1))
    return age, quadratic


def upper(n, dwell, reset, drift, linewidth, band, eta, visibility):
    age, quadratic = age_and_weight(n, dwell, reset)
    stochastic = math.sqrt(quadratic/eta)*math.exp(linewidth*dwell)/(visibility*dwell)
    return math.hypot(stochastic, drift*age)/math.cos(band*dwell)


def ordinary_lower(d, drift, linewidth, band):
    low, high = 0, math.pi/2
    for _ in range(70):
        w = (low+high)/2
        if w*math.tan(w) < 2/3:
            low = w
        else:
            high = w
    amplitude = min(band, (1.5*d*linewidth*drift*w*w)**(1/3))
    angle = math.sqrt(2*amplitude**3/(3*d*linewidth*drift))
    return amplitude, amplitude*math.cos(angle)


def uncalibrated_upper(n, dwell, drift, band, eta, diffusion_range, visibility_range):
    age, quadratic = age_and_weight(n, dwell)
    lo_d, hi_d = diffusion_range
    lo_v, hi_v = visibility_range
    lo = eta*lo_v*math.exp(-hi_d*dwell)
    hi = eta*hi_v*math.exp(-lo_d*dwell)
    return math.hypot(math.sqrt(4*eta*quadratic), hi*dwell*drift*age) / (lo*dwell*math.cos(band*dwell))


def check_weights_and_ordinary_integral():
    for n in (1, 2, 9, 101):
        w = weights(n)
        t, dead = 0.37, 0.13
        age, squared = age_and_weight(n, t, dead)
        assert abs(sum(w)-1) < 1e-14
        assert abs(sum(a*a for a in w) - squared) < 1e-14
        assert abs(sum(a*(t/2+j*(t+dead)) for j,a in enumerate(w)) - age) < 1e-13
    # Compare the integrated horizontal cost for a partition with its pathwise
    # upper bound, including windows straddling the start of the test ramp.
    h = 11.3
    times = (-16.0, -12.2, -9.7, -7.33, -3.2, -1.7, -.19, 0)
    integrated = lambda s: max(0, s+h)**2/(2*h)
    total = sum(4*(integrated(b)-integrated(a))**2/math.expm1(2*(b-a))
                for a,b in zip(times,times[1:]))
    assert 0 < total < 2*h/3


if __name__ == "__main__":
    check_weights_and_ordinary_integral()
    choice = dict(drift=.001, linewidth=1, band=1, eta=.8, visibility=.9)
    a, lower = ordinary_lower(128, choice["drift"], choice["linewidth"], choice["band"])
    bound = upper(1134, 1/3, 0, **choice)
    dead_bound = upper(517, 1/3, .75, **choice)
    print(f"128 modes: switch RMS <= {bound:.9f}; ordinary RMS >= {lower:.9f}; ramp endpoint {a:.9f}")
    print(f"With dead time .75/D each interval: switch RMS <= {dead_bound:.9f}")
    assert .23108 < bound < .23109 < .34854 < lower
    assert .34206 < dead_bound < .34207 < lower
    p = .075
    effective_modes = 1/((1-p)/128+p/4)
    _, leaked_lower = ordinary_lower(effective_modes, .001, 1, 1)
    assert .23352 < leaked_lower < .23353 and bound < leaked_lower
    print(f"Reference supplied on {p:.1%} of committed captures: ordinary floor {leaked_lower:.9f}")
    uncertain = uncalibrated_upper(1623, 1/3, .001, 1, .8, (.85, 1), (.8, 1))
    _, uncertainty_lower = ordinary_lower(512, .001, 1, 1)
    print(f"Unknown linewidth and visibility: switch <= {uncertain:.9f}; ordinary >= {uncertainty_lower:.9f}")
    assert uncertain < .43462 < .55328 < uncertainty_lower
    for alpha in (.2, .5, .8, 1):
        coefficient = 1-2/(alpha+1)+1/(2*alpha+1)
        assert abs(coefficient-2*alpha**2/((alpha+1)*(2*alpha+1))) < 1e-14
