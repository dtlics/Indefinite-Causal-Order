"""Uniform upper bounds over three preselected, unequal Poisson dwells."""

from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations

from check_poisson_qutrit_noise import D_HI, residue_intervals


GRID = 10**10


@lru_cache(None)
def residue_grid(t):
    intervals = residue_intervals(t)
    a,b = [int(GRID*lo) for lo,hi in intervals[:2]]
    p=(a,b,GRID-a-b)
    assert min(p)>=0
    for v,(lo,hi) in zip(p,intervals):
        assert max(abs(v/ F(GRID)-lo),abs(v/F(GRID)-hi))<F(3,GRID)
    return p


def orbit_upper_numerator(laws):
    signed = []
    for j,p in enumerate(laws):
        q,r = laws[(j+1)%3],laws[(j+2)%3]
        signed.append(sum(q[k]*r[k]*(p[(k+1)%3]-p[(k-1)%3]) for k in range(3)))
    det = 0
    for i,j,k in permutations(range(3)):
        perm_sign=1 if (j-i)%3==1 else -1
        det += perm_sign*laws[0][i]*laws[1][j]*laws[2][k]
    den=D_HI.denominator
    return min(3*D_HI.numerator*abs(t)+den*(sum(abs(v-t) for v in signed)+abs(det))
               for t in [0]+signed)


def duration_bound(nominal_steps, permitted_steps):
    # Work in Poisson means. The nominal mean of one exposure is exactly .20.
    step=F(1,5*nominal_steps)
    total=3*nominal_steps
    low,high=nominal_steps-permitted_steps-1,nominal_steps+permitted_steps+1
    peak,count=0,0
    for i in range(low,high+1):
        for j in range(i,high+1):
            k=total-i-j
            if k<j or k>high:
                continue
            values=[residue_grid(idx*step) for idx in (i,j,k)]
            peak=max(peak,orbit_upper_numerator(values))
            count+=1
    # The rounded probability vectors have per-cell TV < 4.5/GRID.
    # Three independent cells on two hypotheses contribute <27/GRID in D.
    # Rounding the first two durations to nearest grid and compensating in
    # the third incurs <=2*step L1, hence mismatch <=step per hypothesis.
    bound=F(peak,D_HI.denominator*GRID**3)+2*step+F(27,GRID)
    print(f"+/-{100*permitted_steps/nominal_steps:g}% duration, {count} sorted grid points, "
          f"ideal ordered success <= {float((1+bound)/2):.9f}")
    return bound


if __name__=="__main__":
    five=duration_bound(1000,50)
    half=duration_bound(200,100)
    intervals=residue_intervals(F(3,5))
    contrast_lo=intervals[1][0]-intervals[2][1]
    assert five<F(81,100)*contrast_lo
    assert half<contrast_lo
