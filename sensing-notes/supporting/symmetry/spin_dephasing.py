"""Unambiguous angular-momentum parity test on two spin-dephaser Choi samples."""
import numpy as np
from scipy.linalg import eigh_tridiagonal


def forbidden_weight(a,b):
    """Forbidden-parity probability for |a,0>|b,1> (infinitesimal tilt tangent)."""
    if a*b == 0: return 0.
    m = np.arange(max(-a,1-b),min(a,1+b)+1)
    n = 1-m
    diag = a*(a+1)+b*(b+1)+2*m*n
    off = np.sqrt((a-m[:-1])*(a+m[:-1]+1)*(b+n[:-1])*(b-n[:-1]+1))
    vals, u = eigh_tridiagonal(diag,off)
    ks = np.rint((np.sqrt(1+4*vals)-1)/2).astype(int)
    good = (a+b-ks)%2==1
    return np.sum(u[m.tolist().index(0),good]**2)


if __name__=="__main__":
    for a,b in [(1,1),(2,3),(3,2),(5,10),(10,8),(10,10),(11,10),(30,20),(20,30),(100,60),(51,99)]:
        print(a,b,forbidden_weight(a,b),flush=True)
    for d in [4,8,16,32,64]:
        coeff=sum(b*(b+1)/2*forbidden_weight(a,b) for a in range(d) for b in range(d))/d**2
        sw_coeff=(d**2-1)/12
        print(f"d={d}: ordinary={coeff:g}, switch={sw_coeff:g}, ratio={coeff/sw_coeff:g}")
