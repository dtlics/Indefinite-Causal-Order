"""Check the addressed relative-pump gate instrument and its heralding budget.

Run with Python 3.10+ using only the standard library. Orders for the program
rows are d=0,+1,-1. Route kets are columns on j=0,1,2. An outcome with bra
coordinates b_j acts on the data by the diagonal amplitudes (U b)_d.
"""

from cmath import exp
from itertools import product
from math import acos, ceil, comb, cos, fsum, log, log1p, pi, sin, sqrt
from random import Random


def close(left, right, tolerance=2e-9):
    assert abs(left - right) <= tolerance, (left, right, tolerance)


def outer(vector):
    return [[x * y.conjugate() for y in vector] for x in vector]


def gram(rows):
    return [[sum(x * y.conjugate() for x, y in zip(u, v)) for v in rows] for u in rows]


def solve(matrix, rhs):
    a = [list(row) + [value] for row, value in zip(matrix, rhs)]
    for j in range(3):
        pivot = max(range(j, 3), key=lambda i: abs(a[i][j]))
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        assert abs(scale) > 1e-12
        a[j] = [v / scale for v in a[j]]
        for i in range(3):
            if i != j:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[j])]
    return [row[-1] for row in a]


def min_eigenvalue(x, y, z):
    # Hermitian Gram with unit diagonal and upper triangle x, y, z.
    scale = sqrt((abs(x)**2 + abs(y)**2 + abs(z)**2) / 3)
    if scale < 1e-15:
        return 1.0
    cubic = (x * z * y.conjugate()).real / scale**3
    angle = acos(min(1.0, max(-1.0, cubic))) / 3
    return max(0.0, 1 + 2 * scale * cos(angle + 2 * pi / 3))


def cross(x, y):
    return [x[(j+1) % 3] * y[(j+2) % 3] - x[(j+2) % 3] * y[(j+1) % 3]
            for j in range(3)]


def rank_two_phases(matrix):
    # Factor R as a Gram of normalized qubit vectors, choosing a stable pivot.
    i, j = min(((0, 1), (0, 2), (1, 2)), key=lambda ij: abs(matrix[ij[0]][ij[1]]))
    if 1 - abs(matrix[i][j]) < 1e-13:
        return [(1.0, [matrix[a][i] for a in range(3)])]
    width = sqrt(1 - abs(matrix[j][i])**2)
    vectors = [(matrix[a][i], (matrix[a][j] - matrix[a][i] * matrix[i][j]) / width)
               for a in range(3)]
    reconstructed = gram(vectors)
    for a, b in product(range(3), repeat=2):
        close(reconstructed[a][b], matrix[a][b])

    # Choose an axis with the same projection on all three Bloch vectors.
    bloch = [(2*(u.conjugate()*v).real, 2*(u.conjugate()*v).imag, abs(u)**2-abs(v)**2)
             for u, v in vectors]
    diffs = [[v-w for v, w in zip(point, bloch[0])] for point in bloch[1:]]
    axis = cross(*diffs)
    if sum(x*x for x in axis) < 1e-24:
        delta = max(diffs, key=lambda v: sum(x*x for x in v))
        direction = min(range(3), key=lambda b: abs(delta[b]))
        axis = cross(delta, [int(b == direction) for b in range(3)])
    length = sqrt(sum(x*x for x in axis))
    hx, hy, hz = [x / length for x in axis]
    if hz < 0:
        hx, hy, hz = -hx, -hy, -hz
    u = sqrt((1+hz)/2)
    v = (hx+1j*hy)/(2*u)
    basis = [(u, v), (-v.conjugate(), u)]
    pieces = []
    for ket in basis:
        column = [sum(c.conjugate() * y for c, y in zip(ket, row)) for row in vectors]
        weight = abs(column[0])**2
        if weight > 1e-14:
            pieces.append((weight, [entry / sqrt(weight) for entry in column]))
    return pieces


def decompose(matrix):
    # At fixed y=R02, z=R12, the admissible x=R01 form a disk. Moving x to
    # either end of its diameter makes det R vanish while preserving the mean.
    x, y, z = matrix[0][1], matrix[0][2], matrix[1][2]
    center = y*z.conjugate()
    radius = sqrt(max(0.0, (1-abs(y)**2)*(1-abs(z)**2)))
    delta = x-center
    if radius < 1e-12:
        return rank_two_phases(matrix)
    direction = delta/abs(delta) if abs(delta) > 1e-14 else 1.0
    position = abs(delta)/radius
    assert position <= 1 + 2e-10
    pieces = []
    for sign in (1, -1):
        weight = (1+sign*min(1.0, position))/2
        if weight < 1e-14:
            continue
        endpoint = [row[:] for row in matrix]
        endpoint[0][1] = center + sign*radius*direction
        endpoint[1][0] = endpoint[0][1].conjugate()
        pieces.extend((weight*p, phase) for p, phase in rank_two_phases(endpoint))
    return pieces


def instrument(k1, k2, eps, target):
    angles = [0.0, 2*eps*k1, 2*eps*(k1+k2)]
    programs = [[exp(1j*d*a)/sqrt(3) for a in angles] for d in (0, 1, -1)]
    K = gram(programs)
    p = min_eigenvalue(K[0][1], K[0][2], K[1][2]) / 3
    separation = min(abs(exp(1j*a)-exp(1j*b)) for a, b in
                     ((angles[0], angles[1]), (angles[1], angles[2]), (angles[0], angles[2])))
    # Coincident route phases make U singular. A route readout then leaves
    # known unit-modulus phases and no success. Test cases avoid ill-conditioned inverses.
    if separation < 1e-13:
        close(p, 0, 2e-8)
        effects = [(False, 1/3, [exp(1j*d*a) for d in (0, 1, -1)],
                    [int(r == j) for r in range(3)]) for j, a in enumerate(angles)]
    else:
        target_gram = outer(target)
        residual = [[(K[i][j]-p*target_gram[i][j])/(1-p) for j in range(3)] for i in range(3)]
        tagged = [(True, p, target)] + [(False, (1-p)*q, phases) for q, phases in decompose(residual)]
        effects = [(yes, q, phases, solve(programs, [sqrt(q)*v for v in phases]))
                   for yes, q, phases in tagged]

    close(sum(q for _, q, _, _ in effects), 1)
    for i, j in product(range(3), repeat=2):
        close(sum(b[i]*b[j].conjugate() for _, _, _, b in effects), int(i == j))
    for _, q, phases, b in effects:
        for phase, row in zip(phases, programs):
            close(abs(phase), 1)
            close(sum(u*v for u, v in zip(row, b)), sqrt(q)*phase)
    return programs, effects


def check_optical_program():
    # Start with both number-resolved two-mode squeezer factors. Check the
    # routed output against a common scalar times the complete program row.
    gain, eps = 2., .01
    def squeezed(n, k, phase):
        radial = sqrt(comb(n+k, k) * gain**(-n-1) * ((gain-1)/gain)**k)
        return radial * exp(1j*k*phase)
    for n1, n2, k1, k2 in ((1, 3, 0, 2), (2, 6, 4, 5), (0, 0, 6, 7)):
        for s, anchor, response in product((-1, 1), (-1, 1), (0, 1)):
            d = response*(s-anchor)//2
            common = squeezed(n1, k1, .45+pi+eps*anchor) * squeezed(n2, k2, 2.2+pi+eps*anchor)
            for j, count in enumerate((0, k1, k1+k2)):
                sign1 = s if response and j >= 1 else anchor
                sign2 = s if response and j == 2 else anchor
                direct = squeezed(n1, k1, .45+pi+eps*sign1) * squeezed(n2, k2, 2.2+pi+eps*sign2)
                close(direct/common, exp(2j*eps*d*count))
    # Sum the incident thermal number law independently of the geometric
    # output formula at a moderate occupation (the large example is below).
    nbar = 2.5
    mean = (gain-1)*(nbar+1)
    for k in range(15):
        value = fsum((nbar/(1+nbar))**n/(1+nbar)*abs(squeezed(n,k,0))**2 for n in range(200))
        close(value, (mean/(1+mean))**k/(1+mean), 1e-13)


def check_adapted_protocol():
    eps = .01
    rng = Random(924)
    psi = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(24)]
    norm = sqrt(sum(abs(v)**2 for v in psi))
    psi = [v/norm for v in psi]
    # Three protected reference levels for each data address. Repeated row
    # classes exercise within-class and between-class entanglement coherences.
    target = [1, -1, -1]
    for anchor in (0, 1):
        rows = [[0, 1, -1].index(b*(anchor-label)) for label in (0, 1, 1, 0)
                for b in (0, 1) for _ in range(3)]
        goal = [target[d]*v for d, v in zip(rows, psi)]
        weights = [0., 0., 0.]
        def branch(depth, state, phases, weight):
            if depth == 3:
                return
            counts = ((41, 96), (0, 39), (73, 112))[depth]
            desired = [v/u for v, u in zip(target, phases)]
            programs, effects = instrument(*counts, eps, desired)
            for yes, prob, byproduct, bra in effects:
                amps = [sum(a*b for a, b in zip(row, bra)) for row in programs]
                new_state = [v*amps[d] for v, d in zip(state, rows)]
                new_weight = weight*prob
                close(sum(abs(v)**2 for v in new_state), new_weight)
                if yes:
                    weights[depth] += new_weight
                    for v, t in zip(new_state, goal):
                        close(v, sqrt(new_weight)*t)
                else:
                    branch(depth+1, new_state, [a*b for a, b in zip(phases, byproduct)], new_weight)
        branch(0, psi, [1, 1, 1], 1.0)
        p1, _, p3 = [sum(q for yes, q, _, _ in instrument(*ks, eps, target)[1] if yes)
                     for ks in ((41, 96), (0, 39), (73, 112))]
        for got, want in zip(weights, [p1, 0, (1-p1)*p3]):
            close(got, want)
    # The full instrument must work simultaneously on all three formal row
    # classes, even if a particular binary anchor realizes just two of them.
    for k1, k2 in ((21, 125), (100, 112), (0, 0), (3, 0), (170, 84)):
        for _ in range(4):
            instrument(k1, k2, eps, [exp(2j*pi*rng.random()) for _ in range(3)])


def budgets():
    mean = 101.0  # (G-1)(nbar+1) at G=2, nbar=100
    eps, cutoff = .01, 1500
    coeff = {-1: -.25, 0: .5, 1: -.25}
    phi = lambda t: 1/(1+mean*(1-exp(2j*eps*t)))
    moments = sum(coeff[i]*coeff[j]*coeff[l]*phi(i+l)*phi(j+l)
                  for i, j, l in product(coeff, repeat=3))
    close(moments.imag, 0)
    bound = 256/729*moments.real

    # Numerically integrate the actual p on the finite square. For k1,k2
    # outside it, 0<=p<=1/3, yielding the stated truncation allowance.
    ratio = mean/(mean+1)
    prob = [ratio**k/(1+mean) for k in range(cutoff+1)]
    phase = [exp(2j*eps*k) for k in range(2*cutoff+1)]
    sine2 = [sin(eps*k)**2 for k in range(2*cutoff+1)]
    pterms, dterms = [], []
    for i in range(1, cutoff+1):
        row, detrow = [], []
        for j in range(1, i+1):
            a, b = phase[i], phase[i+j]
            v, w = (1+a+b)/3, (1+a*a+b*b)/3
            p = min_eigenvalue(v.conjugate(), v, w) / 3
            detproduct = sine2[i]*sine2[j]*sine2[i+j]
            lower = 256/729*detproduct
            assert p+2e-8 >= lower
            # Exchanging the two increments reflects the unordered three
            # angles up to a common shift, preserving the Gram spectrum.
            weight = (1 if i == j else 2)*prob[j]
            row.append(weight*p)
            detrow.append(weight*detproduct)
        pterms.append(prob[i]*fsum(row))
        dterms.append(prob[i]*fsum(detrow))
    p_lo, det_lo = fsum(pterms), fsum(dterms)
    tail = ratio**(cutoff+1)*(2-ratio**(cutoff+1))
    assert det_lo-1e-12 <= moments.real <= det_lo+tail+1e-12
    assert 0 < bound < p_lo < p_lo+tail/3 < 1/3
    known_anchor = (1-phi(1).real)/8
    close(known_anchor, .10009601300568, 1e-12)
    assert 1/known_anchor < 10 and ceil(log(.05)/log1p(-known_anchor)) == 29
    print(f"Known anchor: p >= {known_anchor:.10f}; mean <= {1/known_anchor:.6f} packets; 95% by 29")
    print(f"Closed geometric-moment bound: p >= {bound:.10f}; "
          f"mean packets <= {2/bound:.6f}; 95% deadline {2*ceil(log(.05)/log1p(-bound))} packets")
    print(f"Numerically integrated p: {p_lo:.10f} to {p_lo+tail/3:.10f} "
          f"(tail allowance {tail/3:.2g}; floating-point evaluation)")
    print(f"Mean packets {2/(p_lo+tail/3):.6f} to {2/p_lo:.6f}; "
          f"95% deadline {2*ceil(log(.05)/log1p(-p_lo))} packets")


def check_shared_address_search():
    # Each count sector changes just one amplitude of the uniform address.
    for modes, mark in ((4, 0), (8, 5)):
        for k, eps in ((1, .37), (7, .42), (3, -.81)):
            state = [(exp(1j*k*eps) if j == mark else 1)/sqrt(modes)
                     for j in range(modes)]
            average = sum(state)/modes
            dark = [value-average for value in state]
            probability = sum(abs(value)**2 for value in dark)
            close(probability, 2*(modes-1)*(1-cos(k*eps))/modes**2)
            close(abs(dark[mark])**2/probability, 1-1/modes)

    modes, mean, eps = 64, 1001., .001
    characteristic = 1/(1+mean*(1-exp(1j*eps)))
    probability = 2*(modes-1)*(1-characteristic.real)/modes**2
    presence = ceil(log(.05)/log1p(-probability))
    location = ceil(log(1-.95/(1-1/modes))/log1p(-probability))
    assert (presence, location) == (194, 217)
    print(f"Shared 64-address dark-outcome test: p={probability:.10f}, "
          f"{presence} presence packets, {location} location packets at 95%.")

    # Check the conditional-variance identity against explicit binomial loss
    # on geometric photon counts small enough for direct double summation.
    for mean, efficiency in ((.8, .35), (1.2, .8)):
        second = 0.
        excess = (1-efficiency)*mean/(1+efficiency*mean)
        for k in range(85):
            prior = (mean/(1+mean))**k/(1+mean)
            for ell in range(k+1):
                weight = comb(k, ell)*efficiency**ell*(1-efficiency)**(k-ell)
                estimate = ell+(ell+1)*excess
                second += prior*weight*(k-estimate)**2
        close(second, mean*(1-efficiency)*(1+mean)/(1+efficiency*mean))


if __name__ == '__main__':
    check_optical_program()
    check_adapted_protocol()
    budgets()
    check_shared_address_search()
    print('Physical POVMs, all formal labels, both anchors, and adapted entangled-data branches passed.')
