"""Finite decisions for a noncentral gauge holonomy and finite mixer libraries."""

from collections import deque
from fractions import Fraction as F
from math import comb, cos, exp, pi, radians

import numpy as np


ROOT3_LO = F(1732050807568877, 10**15)
ROOT3_HI = ROOT3_LO + F(1, 10**15)
assert ROOT3_LO**2 < 3 < ROOT3_HI**2


def distribution(n, p):
    return [comb(n,j) * p**j * (1-p)**(n-j) for j in range(n+1)]


def worst_readout(d, launches, threshold, contrast=F(1)):
    # w_0 at pi/6 and w_1 at 5*pi/6. Enclose in the adverse direction.
    weak = (d%2 + (d//2)*ROOT3_LO) / d
    strong = (d%2 - (d//2)*ROOT3_LO) / d
    eta, visibility = F(4,5), F(9,10)*contrast
    p_weak, p_strong = [eta*(1-visibility*w)/2 for w in (weak,strong)]
    false = sum(distribution(launches, p_weak)[threshold:])
    missed = sum(distribution(launches, p_strong)[:threshold])
    print(f"d={d} routed {launches} launches: false {float(false):.8f}, "
          f"miss {float(missed):.8f}, closure contrast >= {float(contrast):.8f}")
    assert max(false,missed) < F(1,20)


def consecutive_requirement():
    # B = -1/2 at the closest endpoints for d=16. Compare the squared overlap
    # directly to 1 - .9^2 to avoid any rounding at the threshold.
    factor = 1 - F(3, 4*16**2)
    for n in (112,113):
        overlap = 2*factor**n - 1
        assert overlap > 0
        assert (overlap**2 > F(19,100)) == (n == 112)
    print("d=16 consecutive-packet lower bound: 113 ideal launches")


def marked_retention():
    def excluded(n, probability):
        # Even if a single repeated mixer setting reveals the answer for free,
        # the no-repeat component must itself have sufficiently large distance.
        fresh = (1-probability)**(n-1)
        overlap = max(0, 2*(F(1021,1024)**n)-1)
        needed = 1 - F(1,10)/fresh if fresh else -1
        return needed > 0 and 1-overlap**2 < needed**2

    for probability, lower in [(F(1,100),74), (F(1,20),31), (F(1,10),18),
                               (F(1,5),10), (F(1,4),8), (F(1,2),4)]:
        assert excluded(lower-1,probability) and not excluded(lower,probability)
        print(f"retain {float(probability):.0%}: consecutive packets >= {lower}")
    for probability, pairs in [(F(1,4),57), (F(1,2),13), (F(3,4),5), (F(1),3)]:
        target = F(19,20)
        p_lo = (1+probability*ROOT3_LO/2)/2
        p_hi = (1+probability*ROOT3_HI/2)/2
        assert sum(distribution(pairs,p_lo)[pairs//2+1:]) > target
        assert sum(distribution(pairs-2,p_hi)[(pairs-2)//2+1:]) < target
        print(f"retain {float(probability):.0%}: {2*pairs} ideal packets suffice via delayed route")


def stationary_bounds(n, d):
    # For each accepted-packet count, get the exact equal-prior likelihood error
    # at two enclosing pairs of parameters. Wider parameter separation is more
    # informative: each narrower Bernoulli experiment is its noisy postprocessing.
    # Tail bins omitted here can add at most their total probability to success.
    hit = F(1,d*d)
    weight = (1-hit)**n
    total, lower, upper = F(0), F(0), F(0)
    for m in range(min(22,n)+1):
        results = []
        for root3 in (ROOT3_LO,ROOT3_HI):
            w0, w1 = [(d%2+sign*(d//2)*root3)/d for sign in (1,-1)]
            p0, p1 = (1-w0)/2, (1-w1)/2
            l0, l1 = distribution(m, p0), distribution(m, p1)
            results.append(sum(max(a,b) for a,b in zip(l0,l1))/2)
        lower += weight*results[0]
        upper += weight*results[1]
        total += weight
        weight *= F(n-m,m+1)*hit/(1-hit)
    return lower, upper + (1-total)


def projective_key(u):
    first = next(t for t in u.flat if abs(t) > .01)
    v = u * first.conjugate()/abs(first)
    return tuple(np.round(v.real*10**8).astype(int).flat), tuple(np.round(v.imag*10**8).astype(int).flat)


def qutrit_library():
    w = np.exp(2j*pi/3)
    shift = np.roll(np.eye(3, dtype=complex),1,axis=0)
    phase = np.diag([1,w,w**2])
    fourier = np.array([[w**(j*k) for k in range(3)] for j in range(3)])/np.sqrt(3)
    shear = np.diag([1,1,w])
    generators = [shift, phase, fourier, shear]
    group = {}
    pending = deque([np.eye(3,dtype=complex)])
    while pending:
        u = pending.popleft()
        key = projective_key(u)
        if key in group:
            continue
        group[key] = u
        pending.extend(g @ u for g in generators)
    assert len(group) == 216
    # Projective group frame potential at order two: Haar value 2.
    frame = sum(abs(np.trace(u))**4 for u in group.values())/len(group)
    assert abs(frame-2) < 1e-10
    for net_charge in (-4,-3,-2,-1,1,2,3,4):
        assert abs(sum(np.exp(2j*pi*j*net_charge/5) for j in range(5))) < 1e-12
    gates = list(group.values())
    x,y,z = gates[13],gates[48],gates[97]
    for theta in (pi/12,pi/6,2.,5*pi/6,pi):
        h0 = np.diag([np.exp(1j*theta),1,np.exp(-1j*theta)])
        w_mean = (1+2*cos(theta))/3
        twirl = sum(v @ h0 @ v.conj().T for v in group.values())/216
        assert np.allclose(twirl,w_mean*np.eye(3))
        h = gates[77]@h0@gates[77].conj().T
        late_a,late_b = z@y.conj().T, z@h@x.conj().T
        assert np.allclose(late_b@x,z@h) and np.allclose(late_a@y,z)
        assert abs(np.trace((late_a@y).conj().T@(late_b@x))/3-w_mean) < 1e-10
    print(f"qutrit mixer representatives {len(group)}, second frame potential {frame:.9f}")


if __name__ == "__main__":
    worst_readout(3,11,3)
    worst_readout(16,7,3)
    # pi < 355/113. The third-order alternating Taylor polynomial for
    # exp(-x) with 0<x<1 is a lower bound, evaluated at an upper bound for x.
    variance_upper = (F(355,113)/9)**2
    closure_lower = 1 - variance_upper + variance_upper**2/2 - variance_upper**3/6
    assert F(88527,100000) < closure_lower < exp(-radians(20)**2)
    worst_readout(16,7,3,closure_lower)
    consecutive_requirement()
    marked_retention()
    for d, n in [(3,52),(16,808)]:
        below = stationary_bounds(n-1,d)[1]
        above = stationary_bounds(n,d)[0]
        assert below < F(95,100) < above
        print(f"d={d} stationary, n={n-1} success <= {float(below):.9f}; "
              f"n={n} success >= {float(above):.9f}")
    qutrit_library()
