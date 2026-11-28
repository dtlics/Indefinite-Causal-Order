"""Stationary spin pairs with coherent time bins. Python 3, NumPy, no SDP solver."""

from fractions import Fraction as F
from itertools import product
from math import pi

import numpy as np

from check_feedback_clock import exp_bounds
from check_lag import information_weights, log_interval, round_out


LABELS = list(product((0, 1), repeat=2))
SIGNS = list(product((-1, 1), repeat=2))
SINGLET = np.array([0, 1, -1, 0])
S0 = np.outer(SINGLET, SINGLET) / 2
S1 = np.eye(4) - S0
DEN = 1920


def moment(i, j, k, l):
    """120 E[n_i m_j n_k m_l], with zero index denoting the constant one."""
    n = [x for x in (i, k) if x]
    m = [x for x in (j, l) if x]
    indices = n + m
    if not indices:
        return 120
    if len(indices) == 2:
        return (20 if len(n) == 1 else 40) * (indices[0] == indices[1])
    if len(indices) == 4:
        return 14*(i == k)*(j == l) - (i == j)*(k == l) - (i == l)*(k == j)
    return 0


def coefficients(polarity):
    pauli = [np.eye(2), [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]
    labels = list(product(range(4), repeat=2))
    pv = np.array([np.kron(pauli[i], pauli[j]).reshape(16) for i, j in labels])
    moments = np.array([[moment(i, j, k, l) for k, l in labels] for i, j in labels])
    signs = np.array([[s**bool(i)*t**bool(j) for i, j in labels] for s, t in SIGNS])
    gram = {}
    for g, h in product(range(4), repeat=2):
        # All factors have integer real and imaginary parts; sums are exact.
        matrix = pv.T @ (signs[g, :, None]*moments*signs[h, None, :]) @ pv.conj()
        assert np.all(matrix.imag == 0) and np.array_equal(matrix.real, matrix.real.astype(int))
        gram[g, h] = matrix.real.astype(np.int64)

    charges = np.zeros((4, 4, 2), int)
    for i, (a, b) in enumerate(LABELS):
        for j, (s, t) in enumerate(SIGNS):
            charges[i, j, a] += s*polarity[a]
            charges[i, j, b] += t*polarity[2+b]
    result = {}
    for i, j, s, t in product(range(4), repeat=4):
        p, q = charges[i, s] - charges[j, t]
        key = (int(p*p+q*q), int(p*q))
        if key not in result:
            result[key] = np.zeros((64, 64), np.int64)
        result[key][16*i:16*(i+1), 16*j:16*(j+1)] += gram[s, t]
    return result, sorted(set(map(tuple, charges.reshape(-1, 2).tolist())))


def multiply_intervals(a, b):
    terms = [x*y for x, y in product(a, b)]
    return min(terms), max(terms)


V = log_interval(F(4))
U = F("0.3141592653589793"), F("0.3141592653589794")
Z = V[0]/exp_bounds(U[1])[1], V[1]/exp_bounds(U[0])[0]


def weights(key):
    a, b = key
    zterm = multiply_intervals((F(-b, 4),)*2, Z)
    exponent = [max(F(0), a*V[i]/8 + zterm[i]) for i in range(2)]
    low = 1/exp_bounds(round_out(exponent[1]/2, True))[1]**2
    high = 1/exp_bounds(round_out(exponent[0]/2, False))[0]**2
    value = low, high
    slope = multiply_intervals((F(-b, 4),)*2, multiply_intervals(U, multiply_intervals(Z, value)))
    return value, slope


def state_and_sld(j, dj, sector_weights):
    filters = []
    for i in (0, 2, 2, 0):
        s, t = sector_weights[i:i+2]
        filters.append(np.kron(np.eye(4), np.sqrt(s/2)*S0 + np.sqrt(t/6)*S1))
    filt = np.zeros((64, 64))
    for i, f in enumerate(filters):
        filt[i*16:(i+1)*16, i*16:(i+1)*16] = f
    rho, drho = filt @ j @ filt, filt @ dj @ filt
    l, v = np.linalg.eigh(rho)
    z = l[:, None] + l[None, :]
    tangent = v.T @ drho @ v
    sld = v @ np.divide(2*tangent, z, out=np.zeros_like(z), where=z>1e-12) @ v.T
    return float(np.trace(drho@sld)), sld, filt


def process(polarity):
    nums, charges = coefficients(polarity)
    values = {key: weights(key) for key in nums}
    j, dj = [sum(matrix*float(sum(values[key][i])/2)/DEN for key, matrix in nums.items())
             for i in (0, 1)]
    return nums, charges, values, j, dj


def lower_bound():
    nums, _, values, j, dj = process((1, 1, -1, -1))
    qfi, sld, _ = state_and_sld(j, dj, [.375, .125, .375, .125])
    # A fixed integer observable: its mean slope and second moment imply an
    # attainable information bound without any claim about the computed SLD.
    obs = np.round(sld*1024).astype(np.int64)
    obs = (obs + obs.T)//2
    assert np.max(abs(obs)) < 10000
    spins = np.eye(4, dtype=int) + np.outer(SINGLET, SINGLET)
    filt = np.kron(np.eye(16, dtype=int), spins)
    # Exact state coefficient is filt J filt / 48.
    slope_lower, variance_upper = F(0), F(0)
    obs_squared = obs.astype(object) @ obs.astype(object)
    for key, g in nums.items():
        matrix = filt @ g @ filt
        x = F(int(np.sum(matrix*obs.T)), 48*DEN)
        y = F(int(np.sum(matrix*obs_squared.T)), 48*DEN)
        slope_lower += min(x*w for w in values[key][1])
        variance_upper += max(y*w for w in values[key][0])
    assert slope_lower > 0
    floor = slope_lower**2/variance_upper
    assert floor > F(".06715")
    print(f"One constant site inversion, independent clocks: SLD {qfi:.9f}, "
          f"certified measurement >{float(floor):.9f}")


def positive_definite(matrix, allow_null=False):
    """Exact rational Schur elimination including structural zero pivots."""
    a = [[F(x) for x in row] for row in matrix]
    assert a == list(map(list, zip(*a)))
    while a:
        if a[0][0] == 0 and allow_null:
            assert all(x == 0 for x in a[0])
            a = [r[1:] for r in a[1:]]
            continue
        p = a[0][0]
        assert p > 0
        scale = [a[i][0]/p for i in range(1, len(a))]
        a = [[x-s*y if s and y else x for x, y in zip(row[1:], a[0][1:])]
             for row, s in zip(a[1:], scale)]


def support_gap(nums, charges):
    scale = 10**10
    g = []
    for k, l in charges:
        row = []
        for m, n in charges:
            p, q = k-m, l-n
            lo, hi = weights((p*p+q*q, p*q))[0]
            floor = F((lo*scale)//1, scale)
            assert hi-floor < F(2, scale)
            row.append(floor)
        g.append(row)
    gram_gap = F(1, 10000)
    for i in range(len(g)):
        g[i][i] -= gram_gap + F(2*len(g), scale)
    positive_definite(g)
    uniform = nums[0, 0]
    uniform_gap = F(1, 1000)
    positive_definite((1000*uniform@uniform-DEN*uniform).tolist(), allow_null=True)
    return gram_gap*uniform_gap


def upper_bound(polarity, candidate, target, label):
    nums, charges, values, j, dj = process(polarity)
    qfi, sld, filt = state_and_sld(j, dj, candidate)
    groups = [(0, 3), (0, 3), (1, 2), (1, 2)]
    occupied = sorted({i for c, group in zip(candidate, groups) if c for i in group})
    keep = np.hstack([np.arange(16*i,16*(i+1)) for i in occupied])
    nums = {k: g[np.ix_(keep, keep)] for k, g in nums.items()}
    filt, sld = filt[np.ix_(keep, keep)], sld[np.ix_(keep, keep)]
    scale = 10**12
    k = np.round(np.linalg.solve(filt, sld @ filt)*scale).astype(np.int64)
    assert np.max(abs(k)) < 10*scale
    # Verify a purification tangent from integer K, correcting its small
    # residual on the constant support. Arrays of Python integers avoid overflow.
    cap = [F(0)]*4
    residual_mid = np.zeros((len(keep), len(keep)), dtype=object)
    precision = 10**16
    residual_error = F(0)
    ko = k.astype(object)
    for key, g in nums.items():
        v, slope = values[key]
        coef = [F((a[0]*precision)//1, precision) for a in (v, slope)]
        dc, de = [a[1]-c for a, c in zip((v, slope), coef)]
        kg = ko @ g.astype(object)
        harm = kg + kg.T
        residual_mid += (2*scale*int(coef[1]*precision)*g.astype(object) -
                         int(coef[0]*precision)*harm)
        residual_error += (de*int(abs(g).max()) + dc*F(int(abs(harm).max()), 2*scale))/DEN
        h = kg @ ko.T
        for index, group in enumerate(groups):
            # Trace against the sector filter at unit weight (two equiprobable clocks).
            clock = [occupied.index(i) for i in group if i in occupied]
            proj = np.outer(SINGLET, SINGLET) if index % 2 == 0 else 2*np.eye(4, dtype=int)-np.outer(SINGLET, SINGLET)
            tester = np.kron(np.eye(4, dtype=int), proj)
            z = sum(int(np.sum(tester*h[16*i:16*(i+1),16*i:16*(i+1)])) for i in clock)
            coefficient = F(z, 4*(1 if index % 2 == 0 else 3)*DEN*scale**2)
            cap[index] += max(coefficient*w for w in v)
    entry_error = F(int(abs(residual_mid).max()), 2*scale*precision*DEN) + residual_error
    gap = support_gap(nums, charges)
    # ||E|| <= 64*entry_error; sqrt(gap)>1/4000, Tr(filt^2)=4.
    assert gap > F(1, 4000)**2
    correction = 4*64*entry_error*4000
    assert F(target) > max(cap) + 2*correction + correction**2
    assert max(cap) < 1
    print(f"{label}: candidate {qfi:.9f}, certified arbitrary-input upper {target}")


def native_examples():
    _, _, _, j, dj = process((1, 1, 1, 1))
    for label, w in [("Separate local Bell probes and independent clocks", [.125,.375,.125,.375]),
                     ("Balanced independent clocks, singlet weight 1/23", [1/46,11/23]*2)]:
        fi, _, _ = state_and_sld(j, dj, w)
        print(f"{label}: {fi:.9f}")


def scale_interval(k, x):
    return tuple(sorted((k*x[0], k*x[1])))


def interval_sum(*intervals):
    return tuple(sum(items) for items in zip(*intervals, strict=True))


def mobile_global_bound():
    upper = F(0)
    n = 256
    for i in range(3*n):
        lo, hi = 1+F(i, n), 1+F(i+1, n)
        weight = information_weights(lo,hi)[0]
        co = (lo+1/lo)/2, (hi+1/hi)/2
        for sign, x in product((-1,1),(F(-1,2),F(1,2))):
            sh = scale_interval(sign, ((lo-1/lo)/2,(hi-1/hi)/2))
            e = (lo/4, hi/4) if sign == -1 else (1/(4*hi),1/(4*lo))
            k = (1+x)/4
            p0 = interval_sum((F(1,2),)*2, scale_interval((1+x*x)/16,co),
                              scale_interval(-x/8,sh))
            p1 = (k*(1-e[1]),k*(1-e[0]))
            p2_min = 1-p0[1]-p1[1]
            d0 = interval_sum(scale_interval((1+x*x)/16,sh),scale_interval(-x/8,co))
            d1 = scale_interval(k,e)
            d2 = interval_sum(d0,d1) # its sign is immaterial
            assert p0[0] > 0 and p2_min > 0
            contribution = weight * (max(a*a for a in d0)/p0[0] +
                                     max(a*a for a in d2)/p2_min)
            if sign == -1:
                # (w log(v/w))^2 <= (v-w)^2 <= ((4-q)/q)^2.
                extra = k*(4-lo)/4
                if p1[0] > 0:
                    extra = min(extra,weight*d1[1]**2/p1[0])
            else:
                extra = weight*d1[1]**2/p1[0]
            upper = max(upper, contribution+extra)
    print(f"Any mobile lag, relaxed capture phase and either fixed polarity: J<"
          f"{float(upper):.7f}")
    assert upper < F(".068")


def local_count_bound():
    # Counts for S=(alpha+beta)/4 and D=(alpha-beta)/4 at the full period.
    u = scale_interval(2,U)
    z = V[0]/exp_bounds(u[1])[1], V[1]/exp_bounds(u[0])[0]
    result = F(0)
    for sign in (-1,1):
        h = interval_sum(V, scale_interval(sign,z))
        r = 1/exp_bounds(round_out(h[1]/4,True))[1], 1/exp_bounds(round_out(h[0]/4,False))[0]
        r4 = r[0]**4, r[1]**4
        prob_max = [3+4*r[1]+r4[1], 2-2*r4[0], 3-4*r[0]+r4[1]]
        abs_slope_min = [r[0]+r4[0], 2*r4[0], r[0]-r4[1]]
        assert min(prob_max)>0 and min(abs_slope_min)>0
        result += sum(d*d/p/8 for d,p in zip(abs_slope_min,prob_max))
    info = (u[0]*z[0])**2*result
    assert info > F(".0733687")
    print(f"Independent positive-polarity clocks and local readout, double lag: "
          f"J>{float(info):.8f}")


def check_simulator():
    rng = np.random.default_rng(107)
    sigmas = np.array([[[0,1],[1,0]], [[0,-1j],[1j,0]], [[1,0],[0,-1]]])
    for _ in range(80):
        n, m = rng.normal(size=(2,3))
        n, m = n/np.linalg.norm(n), m/np.linalg.norm(m)
        alpha, beta = rng.normal(size=2)
        def r(direction, area):
            return np.cos(area/2)*np.eye(2) - 1j*np.sin(area/2)*np.einsum(
                "i,ijk->jk", direction, sigmas)
        live0, live1 = r(m,beta)@r(n,alpha), r(n,beta)@r(m,alpha)
        p_live = [abs(np.trace(live0)/2)**2,
                  np.linalg.norm((live0+live1)/2 - np.trace(live0)*np.eye(2)/2)**2/2]
        state = SINGLET / np.sqrt(2)
        first = np.kron(r(n,alpha),r(m,-beta)) @ state
        second = np.kron(r(n,-beta),r(m,alpha)) @ state
        p_parallel = [abs(np.vdot(state,(first+second)/2))**2,
                      np.linalg.norm((first-second)/2)**2]
        np.testing.assert_allclose(p_live,p_parallel,atol=1e-13)


if __name__ == "__main__":
    lower_bound()
    upper_bound((1,1,1,1), [.02175,.47529,.02141,.48155], ".06504", "All native timing bins")
    upper_bound((1,1,1,1), [0,0,.12125,.87875], ".04762", "Opposite native time bins")
    upper_bound((1,1,-1,-1), [.38810,.12723,.33464,.15003], ".06739", "One permanent inversion")
    native_examples()
    local_count_bound()
    mobile_global_bound()
    check_simulator()
    print("Pointwise singlet-and-clock simulation passed.")
