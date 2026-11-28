"""Bound an ordinary receiver with any lag at omega/Gamma = pi/log(2)."""
import json
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from check_lag import log_interval,round_out


@lru_cache(maxsize=None)
def cosine_upper(distance):
    # For z at distance d from its nearest integer, |cos(pi*z)|=cos(pi*d).
    # On [0,pi/2] cos is decreasing. Use Archimedes' 223/71 < pi,
    # and the alternating-series upper polynomial of degree 12.
    x=F(223,71)*distance
    p=F(1)
    total=p
    for n in range(1,7):
        p *= -x*x/((2*n-1)*(2*n))
        total+=p
    return min(1,round_out(total,True))


def exponential_upper(z,ln2low):
    # Reciprocal of a truncated positive series gives exp(-z*ln2) upper.
    x=z*ln2low
    p=F(1)
    total=p
    for n in range(1,16):
        p*=x/n
        total+=p
    return round_out(1/total,True)


def check():
    data=json.loads(Path(__file__).with_name("lag-cover.json").read_text(encoding="utf8"))
    edges=[(log_interval(F(row["lo"]))[0],F(row["upper_millionths"],10**6))
           for row in data["intervals"]]
    ln2low,ln2hi=log_interval(F(2))
    vhigh=2*ln2hi
    gridsize=800
    end=8
    max_info=F(0)
    for i in range(end*gridsize):
        zl,zr=F(i,gridsize), F(i+1,gridsize)
        # Distances to the two integers bounding this grid cell.
        d=min(zl-int(zl),int(zl)+1-zr)
        w=vhigh*exponential_upper(zl,ln2low)*cosine_upper(d)
        cov_bound=max(bound for edge,bound in edges if edge<=w)
        info=(zr*ln2hi*w)**2*cov_bound
        max_info=max(max_info,info)
    # At z>=end, (z*ln2)^2 exp(-2 z ln2) is decreasing.
    tail=(end*ln2hi*vhigh/2**end)**2*max(bound for _,bound in edges)
    max_info=max(max_info,tail)
    print("original fixed real carrier, any ordinary delay:",float(max_info))
    assert max_info < F(".0342")


if __name__=="__main__":
    check()
