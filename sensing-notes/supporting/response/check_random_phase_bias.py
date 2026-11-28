"""Finite bounds for random-phase 12.5/25 Hz discrimination. Python standard library."""
from fractions import Fraction as F
from math import ceil,floor


def fringe_interval():
    # J0(0.6)=sum (-0.09)^n/(n!)^2. Consecutive sums enclose the limit.
    term=total=F(1)
    for n in range(1,12):
        term*=-F(9,100)/(n*n)
        total+=term
    low=total
    high=low-term*F(9,100)/144
    return (1-high)/2,(1-low)/2


def power_lower(x,n):
    # Downward integer arithmetic avoids materializing millions of rational digits.
    scale=10**32
    base=floor(x*scale)
    value=scale
    while n:
        if n%2:
            value=value*base//scale
        base=base*base//scale
        n//=2
    return F(value,scale)


def moving_error(n,p,upper):
    # At k surviving pairs, optimal equal-prior error is binomial majority error.
    # e_(2j)=e_(2j-1); e_(2j+1)=e_(2j)-(p-1/2)*binom(2j,j)[p(1-p)]^j.
    scale=10**22
    term=scale
    current=scale//2
    errors=[current]
    for j in range((n+1)//2):
        slope=(p-F(1,2))*term
        current-=floor(slope) if upper else ceil(slope)
        errors.extend([current,current])
        step=F((2*j+2)*(2*j+1),(j+1)**2)*p*(1-p)
        term=floor(term*step) if upper else ceil(term*step)
    # K~Binomial(n,16/25). Sum its exact integer probability numerators.
    weight=9**n
    numerator=0
    for k in range(n+1):
        numerator+=weight*errors[k]
        if k<n:
            weight=weight*(n-k)*16//((k+1)*9)
    return F(numerator,scale*25**n)


if __name__=="__main__":
    b_lo,b_hi=fringe_interval()
    print("Absolute ideal sign correlation",float(b_lo),float(b_hi))
    assert F(".04399756")<b_lo<b_hi<F(".04399758")
    p_low=F(floor((1+F(81,100)*b_lo)/2*10**13),10**13)
    p_high=F(ceil((1+F(81,100)*b_hi)/2*10**13),10**13)
    for n in (3326,3327):
        lo=moving_error(n,p_high,False)
        hi=moving_error(n,p_low,True)
        print(n,"moving doublets, error in",float(lo),float(hi))
        if n==3326:
            assert lo>F(1,20)
        else:
            assert hi<F(1,20)
    for d,least in ((2,6863),(4,109813),(8,1757001),(16,28112012)):
        affinity=1-b_hi*b_hi/d**4
        assert power_lower(affinity,2*(least-1))>F(19,100)
        print("d =",d,"ideal stationary doublets required at least",least)
