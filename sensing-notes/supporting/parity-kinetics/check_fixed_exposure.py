"""Exact fixed-dwell bounds for endpoint reads on a finite ring. Python 3."""
from fractions import Fraction as F
from math import ceil, comb, isqrt, log


SCALE = 2**112


def lower_sqrt(x):
    return F(isqrt((SCALE*SCALE*x.numerator)//x.denominator),SCALE)


def lower_power(x, power):
    """An exact lower enclosure with fixed-size integers."""
    base = x.numerator*SCALE//x.denominator
    result = SCALE
    while power:
        if power & 1:
            result = result*base//SCALE
        base = base*base//SCALE
        power //= 2
    return F(result,SCALE)


def required_samples(affinity):
    # TV >= .8 requires h^(2N) <= .36. Certify the excluded predecessor.
    n = ceil(log(.36)/(2*log(float(affinity))))
    assert lower_power(affinity,2*(n-1)) > F(9,25)
    return n


def runs(k):
    for w in range(1,k):
        for r in range(1,min(w,k-w)+1):
            multiplicity = k*comb(w-1,r-1)*comb(k-w-1,r-1)//r
            yield w, r, multiplicity


def bound(k,beta,u,s):
    b0,b1 = beta,beta*s
    density_mins = [1-b**k for b in (b0,b1)]
    difference = (b0**k-b1**k)**2
    fisher = k**2*b1**(2*k)
    residual = [F(0),F(0)]
    for w,r,m in runs(k):
        for j,b in enumerate((b0,b1)):
            coeff = b**w*u**(2*r)
            density_mins[j] -= m*coeff
            residual[j] += m*coeff*coeff
        difference += m*u**(4*r)*(b0**w-b1**w)**2
        fisher += m*w*w*b1**(2*w)*u**(4*r)
    a0,a1 = density_mins
    assert min(a0,a1) > 0
    affinity = 1-difference/(2*(lower_sqrt(a0)+lower_sqrt(a1))**2)
    # gamma is total rate; F/t^2 for local differentiation of gamma.
    ordinary_fisher = 4*fisher/(k*k*a1)
    switched_fisher = 4*s**(2*k)/(1-s**(2*k))
    return affinity,ordinary_fisher,switched_fisher,residual


def endpoint(k,b,u):
    mask = (1<<k)-1
    denominator = (1<<k)*b.denominator**k*u.denominator**k
    values = []
    for x in range(1<<k):
        w = x.bit_count()
        shifted = ((x<<1)&mask) | (x>>(k-1))
        boundary = (x^shifted).bit_count()
        values.append(b.numerator**w*b.denominator**(k-w)*
                      u.numerator**boundary*u.denominator**(k-boundary))
    stride = 1
    while stride<len(values):
        for block in range(0,len(values),2*stride):
            for i in range(block,block+stride):
                a,bval = values[i],values[i+stride]
                values[i],values[i+stride] = a+bval,a-bval
        stride *= 2
    assert min(values)>=0 and sum(values)==denominator
    return values,denominator


def enumeration_affinity(k,beta,u,s):
    p,d0 = endpoint(k,beta,u)
    q,d1 = endpoint(k,beta*s,u)
    denominator = d0*d1
    return F(sum(isqrt(a*b*SCALE*SCALE//denominator) for a,b in zip(p,q)),SCALE)


def check_convolution():
    # A forward evolution independent of the inverse Fourier transform.
    k,beta,u,s = 4,F(3,4),F(1,16),F(9,10)
    p = [F(int(x==0)) for x in range(1<<k)]
    for i in range(k):
        single = 1<<i
        bond = single | 1<<((i+1)%k)
        for flip,bias in [(single,beta),(single,s),(bond,u)]:
            p = [(1+bias)*p[y]/2+(1-bias)*p[y^flip]/2 for y in range(1<<k)]
    values,den = endpoint(k,beta*s,u)
    assert p==[F(x,den) for x in values]


if __name__ == "__main__":
    check_convolution()
    for k in [12,16]:
        beta,u,s = F(3,4),F(1,16),F(9,10)
        h,fo,fs,residual = bound(k,beta,u,s)
        h_direct = enumeration_affinity(k,beta,u,s)
        assert h_direct>=h
        sw = 1-((1+s**k)/2)**4/2
        print(f"K={k}: four switched pairs {float(sw):.9f}; "
              f"ordinary pairs >= {required_samples(h):,} by run bound "
              f"and >= {required_samples(h_direct):,} by direct affinity.")
        print(f"  F_ord/t^2 <= {float(fo):.10f}, F_sw/t^2 = {float(fs):.10f}, "
              f"ratio >= {float(fs/fo):.6f}.")
        print("  Nonparity squared Fourier mass:",
              *(f"{float(v):.8g}" for v in residual))
