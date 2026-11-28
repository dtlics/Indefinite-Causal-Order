"""Interval checks for the three-band held-phase receiver. Standard library."""

from fractions import Fraction as F
from math import comb, factorial, isqrt


S = 10**12
K = 256
M = 16
PI_LO = F(3141592653589793238,10**18)
PI_HI = PI_LO+F(1,10**18)


def grid_value(lo,hi):
    point = round((lo+hi)*S/2)
    assert F(point-1,S) <= lo <= hi <= F(point+1,S)
    return point


def trig_taylor(x, terms, parity):
    return sum((-1)**j*x**(2*j+parity)/factorial(2*j+parity) for j in range(terms))


def cosine_grid():
    quarter = [S]
    for j in range(1,K//4):
        lo,hi = (2*j*t/K for t in (PI_LO,PI_HI))
        quarter.append(grid_value(trig_taylor(hi,12,0),trig_taylor(lo,13,0)))
    quarter.append(0)
    half = quarter + [-x for x in reversed(quarter[:-1])]
    return half + list(reversed(half[1:-1]))


def rounded_positive(approx_cos):
    lo,hi = (F(7*(approx_cos+k),10*S) for k in (-1,1))
    def sine_bounds(x):
        y = abs(x)
        lower,upper = trig_taylor(y,10,1),trig_taylor(y,11,1)
        return (lower,upper) if x>=0 else (-upper,-lower)
    sig_lo,sig_hi = sine_bounds(lo)[0],sine_bounds(hi)[1]
    return grid_value(F(2,5)*(1+F(9,10)*sig_lo),F(2,5)*(1+F(9,10)*sig_hi))


def local_readout(positive):
    # Signed sum of 16 three-outcome reads. Keep |sum|>=3.
    negative = 4*S//5-positive
    counts = [1]
    for _ in range(M):
        nxt = [0]*(len(counts)+2)
        for i,x in enumerate(counts):
            nxt[i] += negative*x
            nxt[i+1] += (S//5)*x
            nxt[i+2] += positive*x
        counts = nxt
    assert sum(counts)==S**M
    right,left = sum(counts[M+3:]),sum(counts[:M-2])
    return [round(F(v,S**(M-1))) for v in (right-left,right+left)]


def gaussian_weight(n):
    # Evaluate exp(-n² .35²/2) using an alternating series at x/128 < .5.
    x = F(n*n*49,2*400*128)
    lower = sum((-x)**k/factorial(k) for k in range(18))
    upper = lower+x**18/factorial(18)
    return grid_value(lower**128,upper**128)


def cubic_mean(samples, grid):
    total = F(0)
    for n in range(33):
        coeff = F(sum(f*grid[n*j % K] for j,f in enumerate(samples)),K*S*S)
        assert abs(coeff)<=1
        total += (2 if n else 1)*coeff**3*F(gaussian_weight(n),S)
    # One positive-probability rounding changes m samples in TV by <=m/S.
    # Score means move by <=2m/S. Local rounding, cosine lookup and discrete
    # Fourier alias each add <=1/S. For n<=32 the alias is <2^-77: on
    # |Im t|=.5 the absolute polynomial mass is <4^16, and K=256.
    # Beyond harmonic 32 both sides of the Gaussian tail sum to <1/S.
    coeff_err = F(2*M+3,S)
    error = 65*(3*coeff_err+F(1,S))+F(1,S)
    return total-error,total+error


def vote_error(n,p,c):
    err = F(0)
    for k in range(n+1):
        weight = comb(n,k)*p**k*(1-p)**(n-k)
        good = (1+c)/2
        err += weight*sum(comb(k,j)*good**j*(1-good)**(k-j)
                          * (F(1,2) if 2*j==k else 1) for j in range(k//2+1))
    return err


def excludes(n,d,mean_square):
    # Compare sin of the upper Bures angle directly against the necessary .9.
    v=F(4*49*n,100*(d+1)**2)*mean_square
    angle=F(isqrt(v.numerator*S*S//v.denominator)+1,S)
    assert angle < F(6,5)
    return trig_taylor(angle,7,1) < F(9,10)


if __name__=="__main__":
    grid=cosine_grid()
    assert len(grid)==K
    b,a = zip(*(local_readout(rounded_positive(x)) for x in grid))
    num_lo,num_hi=cubic_mean(b,grid)
    p_lo,p_hi=cubic_mean(a,grid)
    c_lo,c_hi=num_lo/p_hi,num_hi/p_lo
    assert p_lo>F(4614518,10**7) and c_lo>F(5715958,10**7)
    for n in (15,16,17):
        err_lo,err_hi=vote_error(n,p_hi,c_hi),vote_error(n,p_lo,c_lo)
        print(f"{n} blocks, {16*n} triplets: error [{float(err_lo):.10f},{float(err_hi):.10f}]")
        assert (err_hi<F(1,20))==(n>=16) and (err_lo>F(1,20))==(n==15)
    for d,n,mean_square in [(16,369,F(1,2)),(24,399,F(1))]:
        assert excludes(n,d,mean_square)
        print(f"d={d}, ideal definite order needs at least {n+1} equal-time opportunities")
