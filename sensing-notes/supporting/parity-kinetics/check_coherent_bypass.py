"""All-lag audit of a coherently bypassable Poisson Pauli source, using integers.

Run with Python 3.10+ beside check_optimized_lag.py. All numerical inequalities
use rational or outward-rounded integer bounds. The runtime is reported at end.

The first ordinary genie reports whether the Pauli word returns to identity,
and otherwise gives the noisy terminal string. The second genie discloses the
entire Poisson trajectory on every such return. Both genies cover an ordinary
fixed-order strategy with arbitrary extra quantum memory, a fresh hidden
product mask per specimen, and one diagonal phase contact. The physical
classes of coherent extensions covered by each genie are described in the
accompanying note.
"""
from fractions import Fraction as F
from math import ceil, factorial
from time import perf_counter

from check_optimized_lag import (
    K, KAPPA, SIZE, UNIT, INDICES, bounded_power, expneg, ceildiv, fwht,
)

# Initial probability of y is 3^(K-|y|)/4^K for the half-biased product mask.
MASK_DEN = 4**K
MASK_NUM = [3**(K-w) for w, _ in INDICES]
TICKS = 10**9


def process_intervals(t):
    """Walsh intervals for the terminal law and its signed generator actions."""
    x_lo, x_hi = expneg(2*t/K)
    powers = {}
    raw_modes = []
    masked_modes = []
    for weight, boundary in INDICES:
        exponent = weight + K*KAPPA*boundary
        if exponent not in powers:
            powers[exponent] = bounded_power(x_lo, x_hi, exponent)
        lo, hi = powers[exponent]
        raw_modes.append((lo, hi))
        masked_modes.append((lo // 2**weight, ceildiv(hi, 2**weight)))

    def transform(modes, return_only):
        centers = [(lo + hi)//2 for lo, hi in modes]
        radii = [hi - center for (_, hi), center in zip(modes, centers)]
        features = ([1]*SIZE, [-2*w for w, _ in INDICES],
                    [-2*boundary for _, boundary in INDICES])
        arrays = []
        for weights in features:
            values = [w*c for w, c in zip(weights, centers)]
            error = sum(abs(w)*r for w, r in zip(weights, radii))
            if return_only:
                total = sum(values)
                arrays.append((total-error, total+error))
            else:
                arrays.append([(v-error, v+error) for v in fwht(values)])
        return arrays

    identity = transform(raw_modes, True)
    terminal = transform(masked_modes, False)
    # All flagged rows share a denominator UNIT * SIZE * MASK_DEN.
    rows = [[(lo*MASK_DEN, hi*MASK_DEN) for lo, hi in identity]]
    for i, mask_i in enumerate(MASK_NUM):
        rows.append([(terminal[k][i][0]*MASK_DEN-identity[k][1]*mask_i,
                      terminal[k][i][1]*MASK_DEN-identity[k][0]*mask_i)
                     for k in range(3)])
    return raw_modes, rows


def full_return_score(modes, ticks, step, j):
    """Upper for E[full Poisson score^2 * 1_{net=0}]/t on this time interval."""
    upper = 0
    # j=0 gives known kappa, j=1 uses the common tangent gamma-kappa/K.
    denominator = K*K*KAPPA
    for (lo, hi), (w, boundary) in zip(modes, INDICES):
        constant = K*KAPPA*(K-2*w) + j*j*(K-2*boundary)
        linear = 4*KAPPA*(w-j*boundary)**2
        coefficient = constant*TICKS + linear*(ticks+step)
        if coefficient < 0:
            # For the opposite sign, bound f_A(right) from below using e^-x >= 1-x.
            decrement = 2*(w+K*KAPPA*boundary)*step
            endpoint = max(0, lo*(K*TICKS-decrement)//(K*TICKS))
        else:
            endpoint = hi
        upper += endpoint*coefficient
    return F(upper, UNIT*SIZE*denominator*TICKS)


def intermediate(ticks, right_ticks):
    """Uniform Fisher upper on one cell for both flags and both tangents."""
    t, right = F(ticks,TICKS), F(right_ticks,TICKS)
    modes, rows = process_intervals(t)
    # The log-time slopes of all 2K primitive parity probabilities are <=1.
    # For edge clocks at t>=1/4 this improves to 5/(exp(5)-1)<1/16.
    # The measured output likelihood ratio is <=(1+1/scale) in either direction.
    scale = 100 if t >= F(1,4) else 50
    ratio = 1 + F(1,scale)
    return_flag = [0, 0]
    nonreturn = [0, 0]
    for index, ((plo, phi), (glo, ghi), (klo, khi)) in enumerate(rows):
        assert plo > 0
        for j in (0,1):
            derivative = max(abs(glo-j*khi), abs(ghi-j*klo))
            # C_v = sum_i |v_i|(T_i+I), with |v_i|=1/K for sites, j/K for edges.
            absolute = 2*K*(1+j)*phi + ghi+j*khi
            assert absolute >= 0
            term = ceildiv((scale*derivative+absolute)**2, plo)
            if index == 0:
                return_flag[j] = term
            else:
                nonreturn[j] += term
    factor = right*ratio / (scale**2*K**2*UNIT*SIZE*MASK_DEN)
    simple, full = [], []
    for j in (0,1):
        simple.append(factor*(nonreturn[j]+return_flag[j]))
        full.append(factor*nonreturn[j]+full_return_score(modes,ticks,right_ticks-ticks,j))
    return simple, full


def short_time(t, j):
    """Reveal all elementary marks on specimens containing at least two events."""
    total_rate = 1+K*KAPPA
    one_event = F(0)
    for y in range(SIZE):
        sites = sum(MASK_NUM[y^(1<<i)] for i in range(K))
        edges = sum(MASK_NUM[y^(1<<i)^(1<<((i+1)%K))] for i in range(K))
        probability = F(sites,K) + KAPPA*edges
        derivative = F(sites-j*edges,K)
        one_event += derivative**2/(probability*MASK_DEN)
    full = 1 + F(j*j,K*KAPPA)
    assert one_event <= full
    # Rate <= R0 + (1-exp(-total_rate*t))*(full-R0).
    return one_event+total_rate*t*(full-one_event)


def long_time(t, j):
    """Bounds on the entire t>=2 tail. Non-global modes damp at least as e^-4kt."""
    bias = F(1,2)
    global_mode = F(1,2)**int(2*t)
    residual = F(1,2)**int(4*KAPPA*t)
    max_return = (1+global_mode+SIZE*residual)/SIZE
    max_mask = (1+bias)**K
    denominator = 1-bias**K-SIZE*residual-max_return*max_mask
    assert denominator > 0
    nonreturn = 4*t*((bias**K+max_mask/SIZE)*global_mode
                     +(SIZE+max_mask)*residual)**2/denominator
    flag = 4*t*(global_mode+SIZE*residual)**2/SIZE
    raw = 1+F(j*j,K*KAPPA)
    # exp(4)>50. The maxima of exp(-ct)*(raw+4t) occur at the left endpoint.
    full = raw/SIZE + (raw+4*t)/(50*SIZE)+(raw+4*t)*residual
    return nonreturn+flag, nonreturn+full


def verify():
    start = perf_counter()
    assert F(1001,1000)**(2*K)<F(51,50) and F(1001,1000)**9<F(101,100)
    assert sum(F(5**i,factorial(i)) for i in range(7)) > 81
    assert sum(F(4**i,factorial(i)) for i in range(11)) > 50
    ticks, last = 1000, 2*TICKS
    ceilings = [[F(0),F(0)], [F(0),F(0)]]
    for j in (0,1):
        early = short_time(F(ticks,TICKS),j)
        for k,late in enumerate(long_time(F(last,TICKS),j)):
            ceilings[k][j] = max(early,late)
    count = 0
    while ticks < last:
        right = min(last,(1001*ticks)//1000)
        assert right > ticks
        for k,bounds in enumerate(intermediate(ticks,right)):
            ceilings[k] = [max(x,y) for x,y in zip(ceilings[k],bounds)]
        ticks = right
        count += 1
    assert count == 15093
    # Checked switch lower at v=.9, eta=.8 and gamma*t=1/8.
    z = F(expneg(F(1,2))[0], UNIT)
    switch = F(1,2)*F(4,5)*F(81,100)*z/(1-F(81,100)*z)
    for k,label in enumerate(("Zero-net flag", "Complete return trajectory")):
        known, free = ceilings[k]
        uppers = [ceil(value*10**11)/10**11 for value in (known,free)]
        ratios = [(switch/value*10**4).__floor__()/10**4 for value in (known,free)]
        print(label, "upper rates (known, unknown kappa)", uppers,
              "lower switch ratios", ratios)
    assert switch/ceilings[0][0] > F(22279,1000)
    assert switch/ceilings[0][1] > F(8139,100)
    assert switch/ceilings[1][0] > F(22279,1000)
    assert switch/ceilings[1][1] > F(5007,100)
    print(f"Checked {count:,} time intervals and both tails in {perf_counter()-start:.1f}s.")


if __name__=="__main__":
    verify()
