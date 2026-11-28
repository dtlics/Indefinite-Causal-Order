"""Certify the optimal vacuum-input receiver for a fixed pair of Gaussian forces.

Run with no arguments to reproduce the examples. For a custom point, use
--s 1/5 --r 7/10 --degree 16. Decimal strings and fractions are exact inputs.
Only the search for a candidate uses floating point. The printed miss bounds
are calculated and rounded outwards using rational arithmetic.
"""

import argparse
from fractions import Fraction as F
from math import floor


def gram_matrix(s, r, rows, columns):
    c = s*r
    h = s*s-c*c
    b = 1+2*s+h
    matrix = [[0]*(columns+1) for _ in range(rows+1)]
    matrix[0][0] = 1/b
    for n in range(rows+1):
        for m in range(columns+1):
            if n == m == 0:
                continue
            above = matrix[n-1][m] if n else 0
            left = matrix[n][m-1] if m else 0
            diagonal = matrix[n-1][m-1] if n and m else 0
            matrix[n][m] = (-c*(above+left)+h*diagonal)/b
    return matrix


def candidate(s, r, degree):
    matrix = gram_matrix(float(s),float(r),degree,degree)
    z = [1.]*(degree+1)
    for _ in range(240):
        largest_change = 0.
        for n in range(1,degree+1):
            row = matrix[n]
            if row[n] == 0.:
                continue
            updated = max(-1.,min(1.,z[n]-sum(g*v for g,v in zip(row,z))/row[n]))
            largest_change = max(largest_change,abs(updated-z[n]))
            z[n] = updated
        if largest_change < 1e-12:
            break
    return [F(round(x*10**11),10**11) for x in z]


def certificate(s, r, degree):
    c = s*r
    h = s*s-c*c
    b = 1+2*s+h
    z = candidate(s,r,degree)
    rows = 3*degree
    matrix = gram_matrix(s,r,rows,degree)
    gradient = [sum(g*v for g,v in zip(row,z)) for row in matrix]
    upper = sum(v*g for v,g in zip(z,gradient))
    ratio = (c+h)/(b-c)
    tail = ratio**(rows+1)/(1+2*s-2*c)
    lower = 2*(gradient[0]-sum(abs(g) for g in gradient[1:])-tail)-upper
    # The radial Cauchy bound is valid also when the unconstrained optimizer
    # q=c/h cannot be implemented by a beamsplitter.
    d = b+c*c/h
    lower = max(lower,1/d + h*max(F(0),c/h-1)**2/d**2)
    switched = (1/(1+2*(s+c)) + 1/(1+2*(s+c)+h))/2
    assert 0 <= lower <= upper <= 1
    if c <= h:
        exact = 1/(b+c*c/h)
        assert lower <= exact <= upper
        lower = upper = exact
    return lower, upper, switched, z


def decimal_bound(x, digits, upper=False):
    scaled = x * 10**digits
    integer = -floor(-scaled) if upper else floor(scaled)
    whole, frac = divmod(integer,10**digits)
    return f"{whole}.{frac:0{digits}d}"


def report(s, r, degree):
    lower, upper, switched, z = certificate(s,r,degree)
    winner = ("switch" if lower > switched else
              "ordinary" if upper < switched else "unresolved at this degree")
    print(f"s={s}, r={r}  ordinary miss [{decimal_bound(lower,10)}, "
          f"{decimal_bound(upper,10,True)}]; switch {float(switched):.10f}; {winner}.")
    return lower, upper, switched, z


def examples():
    rows = [
        (F(".225"),F(".23"),"switch"),
        (F(".2"),F(".50"),"switch"),
        (F(".2"),F(".56540"),"switch"),
        (F(".2"),F(".56541"),"ordinary"),
        (F(".2"),F(".70"),"ordinary"),
        (F(".1"),F(".44774"),"switch"),
        (F(".1"),F(".44777"),"ordinary"),
        (F(".01"),F(1,3),"switch"),
        (F(".36"),F(".30"),"switch"),
    ]
    for s, r, winner in rows:
        lower, upper, switched, _ = report(s,r,16)
        assert lower > switched if winner == "switch" else upper < switched
        assert upper-lower < F(1,10**9)
    # Independent weak-s receiver with a parity and a vacuum-selective phase.
    for s in (F(1,500),F(1,1000)):
        r=F(1,3)
        c=s*r
        h=s*s-c*c
        b=1+2*s+h
        parity=4/b-4/(b-c)+1/(1+2*(s-c))
        lower, upper, switched, _=certificate(s,r,8)
        assert lower <= parity and upper-lower < s**4
        assert abs((parity-switched)/s**3-F(28,9)) < 20*s
    print("Weak-s cubic coefficient at r=1/3 and finite crossover sides verified.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--s",type=F,help="mean displacement energy per contact")
    parser.add_argument("--r",type=F,help="real correlation coefficient")
    parser.add_argument("--degree",type=int,default=16)
    args=parser.parse_args()
    if args.s is None and args.r is None:
        examples()
    elif args.s is None or args.r is None or args.s<=0 or not 0<=args.r<1 or args.degree<1:
        parser.error("Supply s>0, 0≤r<1, and degree≥1.")
    else:
        report(args.s,args.r,args.degree)
