"""Two-time director memory, forward histories, scalar visibilities and statistics."""

import cmath
import itertools
import math


# The coordinates are A0, A1, B0, B1 (early or late at each site).
SIGNS = tuple(itertools.product((-1, 1), repeat=4))


def close(x, y, tol=2e-11):
    assert abs(x-y) < tol*max(1, abs(x), abs(y)), (x, y)


def proper_marginals(p, q):
    for skipped in range(4):
        a, b = {}, {}
        for row in SIGNS:
            tag = row[:skipped] + row[skipped+1:]
            a[tag] = a.get(tag, 0.) + p[row]
            b[tag] = b.get(tag, 0.) + q[row]
        for tag in a:
            close(a[tag], b[tag])


def endpoint_law(local, common, dwell):
    # Independently enumerate the common and each private Poisson parity.
    averages = [math.exp(-2*common*dwell)] + [math.exp(-2*(local-common)*dwell)]*2
    law = dict.fromkeys(SIGNS, 0.)
    for a, b in itertools.product((-1, 1), repeat=2):
        for f, x, y in itertools.product((-1, 1), repeat=3):
            prob = math.prod((1+m*s)/2 for m, s in zip(averages, (f, x, y)))
            law[a, a*f*x, b, b*f*y] += .25*prob
    close(sum(law.values()), 1)
    return law


def check_laws():
    perfect = [{s: float(math.prod(s)==h)/8 for s in SIGNS} for h in (1, -1)]
    proper_marginals(*perfect)
    for dwell in (.11, math.log(2)/2, 1.73):
        ref = endpoint_law(1, 0, dwell)
        for kappa in (.07, .4, .91, 1):
            p = endpoint_law(1, kappa, dwell)
            proper_marginals(ref, p)
            c = math.exp(-4*(1-kappa)*dwell)
            close(sum(math.prod(s)*p[s] for s in SIGNS), c)
            for s in SIGNS:
                close(p[s]-ref[s], .5*(c-math.exp(-4*dwell))*(perfect[0][s]-perfect[1][s]))
    dwell = math.log(2)/2
    laws = [endpoint_law(1, k, dwell) for k in (1, 0)]
    # Full calibrated endpoint likelihood for four independent draws.
    inc = [{f: sum(p[s] for s in SIGNS if (s[0]*s[1], s[2]*s[3])==f)
            for f in itertools.product((-1, 1), repeat=2)} for p in laws]
    all_data = sum(max(math.prod(dist[x] for x in obs) for dist in inc)
                   for obs in itertools.product(inc[0], repeat=4))/2
    close(all_data, 1-.5*(5/8)**4)
    return all_data, perfect


def check_rotations():
    phases = (.24, -.39, .67, 1.28)
    alpha, beta = (.16, .70), (.53, -1.1)
    scalar = tuple(u+v for u in alpha for v in beta)
    def path(labels, start, middle=False):
        m = start
        amp = 1+0j
        for position, label in enumerate(labels):
            if position == 1 and middle:
                m = -m
            amp *= cmath.exp(1j*(2*m*phases[label]+scalar[label]))
            m = -m
        return amp
    for j in (1, 2, 3):
        target = 2*j*(phases[0]+phases[1]-phases[2]-phases[3])
        close(path((0, 3), j)/path((2, 1), j), cmath.exp(1j*target))
        same_site = path((0, 1), j, True)/path((2, 3), j, True)
        same_time = path((0, 2), j)/path((1, 3), -j)
        close(same_site, cmath.exp(1j*(target+2*(alpha[0]-alpha[1]))))
        close(same_time, cmath.exp(1j*(target+2*(beta[0]-beta[1]))))


def check_histories():
    def margins(table):
        a, b, c, d = table
        return a+b, c+d, a+c, b+d
    for early_site, late_site in ((1, 2), (0, 3)):
        # Each fixed-order history must avoid its two temporally forbidden cells.
        tables = [h for h in itertools.product(range(5), repeat=4)
                  if sum(h)<=6 and not (h[early_site] and h[late_site])]
        assert len(set(map(margins, tables))) == len(tables)
        words = [s for s in tables if sum(s)<=2]
        complements = [(s,t) for s,t in itertools.combinations(words, 2)
                       if all(x+y for x,y in zip(s,t))]
        assert len(complements) == 2
        assert len(set(itertools.chain.from_iterable(complements))) == 4


def check_partial_visibility(perfect):
    # Routing across four disjoint words, followed by arbitrary choice of output basis.
    # Sign dependence on the selected words is a scalar on a stretched spin.
    words = ((0,1),(2,3),(0,2),(1,3))
    for vs, vt in ((0., 0.), (.4, .7), (.88, .1), (1., 1.)):
        for weights in ((.1, .2, .4, .3), (.5,.5,0.,0.), (0.,0.,.5,.5)):
            matrices = []
            for law in perfect:
                rho = [[0j]*4 for _ in range(4)]
                for h, q in law.items():
                    for u,v in itertools.product((0, 1), repeat=2):
                        mass = q*(1+vs*(-1)**u)*(1+vt*(-1)**v)/4
                        site = u*math.pi/2
                        clock = v*math.pi/2
                        phase = (site+clock, site, clock, 0.)
                        vector = [math.sqrt(w)*h[i]*h[j]*cmath.exp(1j*(phase[i]+phase[j]))
                                  for w,(i,j) in zip(weights, words)]
                        for i in range(4):
                            for j in range(4):
                                rho[i][j] += mass*vector[i]*vector[j].conjugate()
                matrices.append(rho)
            diff = [[matrices[0][i][j]-matrices[1][i][j] for j in range(4)] for i in range(4)]
            for i in range(4):
                for j in range(4):
                    if i//2 != j//2 or i==j:
                        close(diff[i][j], 0)
            distance = abs(diff[0][1])+abs(diff[2][3]) # two off-diagonal Hermitian blocks
            close(distance, 2*(vs*math.sqrt(weights[0]*weights[1])+vt*math.sqrt(weights[2]*weights[3])))
            assert distance <= max(vs,vt)+1e-10


def check_parseval():
    # Two multiport sample encounters with coherent Fourier mixing in between.
    size = 4
    coeffs = {}
    for i,j in itertools.product(range(size), repeat=2):
        table = tuple(int(q==i)+int(q==j) for q in range(size))
        vector = coeffs.setdefault(table, [0j]*size)
        vector[j] += cmath.exp(2j*math.pi*i*j/size)/size
    total = sum(abs(x)**2 for vector in coeffs.values() for x in vector)
    close(total, 1.)
    # End vectors from distinct occupations may overlap before taking the phase mean.
    assert any(sum(x.conjugate()*y for x,y in zip(a,b)) != 0
               for a,b in itertools.combinations(coeffs.values(), 2))
    for phase in ((.2,1.5,-.9,.3), (-2.,.54,-1.7,.98)):
        state = [sum(c[mode]*cmath.exp(1j*sum(k*t for k,t in zip(table,phase)))
                     for table,c in coeffs.items()) for mode in range(size)]
        close(sum(abs(x)**2 for x in state), total)


if __name__ == '__main__':
    success, twins = check_laws()
    check_rotations()
    check_histories()
    check_partial_visibility(twins)
    check_parseval()
    print(f'Four-contact marginals, scalar phases, finite visibilities and history bounds passed. Endpoint success {success:.8%}.')
