"""Outward rational bounds for finite false-alarm thresholds of elliptical filters."""
from fractions import Fraction as F
from math import comb, isqrt

GRID = 10**15
GAMMA = F(9,16)
C = F(3,2)
FIRST = F(27,32)
U = F(1,2)


def sqrt_upper(x):
    # An exact integer-square comparison, including irrational square roots.
    scaled = x.numerator * GRID**2
    root = isqrt(scaled//x.denominator)
    if root**2*x.denominator < scaled:
        root += 1
    return F(root,GRID)


def rounded(x, digits=12, upward=True):
    units = 10**digits
    scaled = x*units
    value = -((-scaled.numerator)//scaled.denominator) if upward else int(scaled)
    return f"{value//units}.{value%units:0{digits}d}"


def one_pair(t, flip):
    alpha = flip/4
    switch = alpha + (1-2*flip)*t/16
    upper = alpha + t/16*(F(3,4)+sqrt_upper(alpha))**2
    return alpha, switch, upper


def finite_pairs(n, t, flip):
    d, beta, _ = one_pair(t,flip)
    alpha = 1-(1-d)**n
    power = 1-(1-beta)**n
    rare = t/24
    upper = alpha+n*rare*(sqrt_upper(FIRST)+sqrt_upper(C*alpha))**2
    upper += comb(n,2)*(F(9,4)*rare)**2
    return alpha,power,upper


if __name__ == "__main__":
    for f,loc in ((F(1,100),F(1,4)),(F(1,20),F(1))):
        alpha,power,upper=one_pair(loc,f)
        assert upper < power
        print("One pair, tilt",loc,"flip",f,"false alarm",rounded(alpha),
              "switch >=",rounded(power,upward=False),"ordinary <=",rounded(upper))
    for n,f in ((2,F(1,50)),(4,F(1,100)),(8,F(1,200))):
        alpha,power,upper=finite_pairs(n,F(1,4),f)
        assert alpha < F(1,100) and upper<power
        print(f"{n} pairs at tilt 1/4, flip {f}: false alarm {rounded(alpha)}, "
              f"switch >= {rounded(power,upward=False)}, ordinary <= {rounded(upper)}")
    # RR* costs separating the second active-input and vacuum-input sectors.
    # After dividing by (first + second)-traversal weight this is 9/20.
    b = F(1,2)
    gamma_dose = max(GAMMA/(1+b*b), F(1,4))
    assert gamma_dose == F(9,20)
    t = F(1,4)
    for f, minimum in ((F(1,100),F(129,100)),(F(1,20),F(1033,1000))):
        per_dose = f/3
        ordinary = t/16*(sqrt_upper(gamma_dose/(1-U))+sqrt_upper(per_dose))**2
        switch = (1-2*f)*t/12
        assert switch > minimum*ordinary
        print(f"Flip {f}, single-pair excess detection/dose: switch >=",rounded(switch,upward=False),
              ", ordinary <=",rounded(ordinary),", ratio >=",rounded(switch/ordinary,upward=False))
