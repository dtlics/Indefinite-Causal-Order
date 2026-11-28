"""Finite checks for the Markov scattering-cell dose bounds. Standard library."""
from fractions import Fraction as F
from math import acos, ceil, sqrt


def allocation(d, persistence, pilot, units):
    remaining = max(0,units-pilot)
    return (min(pilot,units)+persistence*min(1-pilot,remaining)
            +(1-persistence)*min(1-pilot,remaining/d))


def endpoint_floor(d, persistence, pilot, theta0=-0.5, theta1=0.5, dose=1):
    h = (sqrt((1+theta0)*(1+theta1))+sqrt((1-theta0)*(1-theta1)))/2
    opportunities = allocation(d,persistence,pilot,2*(1+h)*dose)
    return ceil((1-sqrt(8/9))/((1-h)*opportunities))


def main():
    p0,p1=F(3,16),F(1,16)
    success0,success1=1-(1-p0)**6,(1-p1)**6
    assert min(success0,success1) > F(2,3)
    print("Six switch specimens, conditional successes:", float(success0), float(success1))
    for d,a,l,expected in [(256,.01,.01,13),(128,.01,.005,10),(64,.01,0,7)]:
        floor=endpoint_floor(d,a,l)
        assert floor == expected
        print("Minimum ordinary specimens:", d,a,l,"=>",floor)

    for a,l,u in [(F(1,20),F(1,50),F(0)),(F(1,100),F(0),F(23,320))]:
        info=allocation(64,a,l,F(4))
        assert info < F(1,7)
        if u:
            assert info == u
        print("Ordinary FI cap:", float(info))

    g=F(3,2)
    coeffs=[]
    for m in (1,2,3):
        a=(1-1/g)**m/g
        b=(m+1)*(1-1/g)**m/g**2
        coeffs.append(2*a*b/(a+b))
    assert coeffs == [F(16,63),F(8,81),F(32,891)]
    addressed = sum(coeffs)**2
    assert addressed > F(1,7)
    print("Same-pulse addressed FI:", addressed,float(addressed))


if __name__ == "__main__":
    main()
