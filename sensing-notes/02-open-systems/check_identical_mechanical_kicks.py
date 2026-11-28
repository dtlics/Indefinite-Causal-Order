"""Independently check the two-mode iid-kick readouts with coherent-state amplitudes."""

import cmath
import math


def close(a, b, tol=3e-11):
    assert abs(a-b) <= tol*max(1, abs(a), abs(b)), (a, b)


def bessel(n, x):
    term = (x/2)**n/math.factorial(n)
    total = term
    for k in range(1, 60):
        term *= -x*x/(4*k*(n+k))
        total += term
    return total


def dot(a, b):
    return sum(x.conjugate()*y for x, y in zip(a, b))


def circular(v):
    return (v[0]-1j*v[1])/math.sqrt(2), (v[0]+1j*v[1])/math.sqrt(2)


def direction(phi):
    return math.cos(phi), math.sin(phi)


def branch(first, second, theta, eta):
    # Original early displacement is i eta u. Quarter-period free flight
    # multiplies it by -i and rotates its two real spatial components.
    early = [eta*x for x in direction(first+theta)]
    late = [1j*eta*x for x in direction(second)]
    amp = [x+y for x, y in zip(early, late)]
    return circular(amp), cmath.exp(1j*dot(early, late).imag)


def components(amp, count):
    out = [1.+0j]
    for n in range(1, count):
        out.append(out[-1]*amp/math.sqrt(n))
    return out


def count_record(first, second, theta, q, count=16):
    eta = math.sqrt(q/2)
    a, p = branch(first, second, theta, eta)
    b, r = branch(second, first, theta, eta)
    close(dot(a,a), q)
    close(dot(b,b), q)
    phase = p*r.conjugate()
    close(phase, cmath.exp(1j*q*math.sin(theta)*math.sin(second-first)))
    close(dot(b,a), q*math.cos(second-first))
    helicity_cross = math.exp(-q)*(b[0].conjugate()*a[0]-b[1].conjugate()*a[1])
    close(helicity_cross, -q*math.exp(-q)*math.sin(theta))
    ac, bc = [components(v,count) for v in a], [components(v,count) for v in b]
    norm = math.exp(-q/2)
    stats = [0.]*5  # probability, single, signed single, odd, signed odd
    for i in range(count):
        for j in range(count):
            ar = norm*p*ac[0][i]*ac[1][j]
            br = norm*r*bc[0][i]*bc[1][j]
            pos, neg = abs(ar+br)**2/4, abs(ar-br)**2/4
            prob, signal = pos+neg, pos-neg
            stats[0] += prob
            if i+j==1:
                stats[1] += prob
                stats[2] += signal*(i-j)
            if (i+j)%2:
                stats[3] += prob
                stats[4] += (-1)**i*signal
    return stats


def check_readouts():
    for q in (.14, .5, .636, 1.):
        for theta in (-math.pi/2, -.19, 0., .41, math.pi/2):
            rows = [count_record(.89, .89+2*math.pi*k/64, theta, q) for k in range(64)]
            mass, p1, signed, odd, odd_signed = [sum(vals)/len(rows) for vals in zip(*rows)]
            close(mass, 1)
            close(p1, q*math.exp(-q))
            close(signed/p1, -math.sin(theta)*bessel(0,q*math.sin(theta)))
            close(odd, -math.expm1(-2*q)/2)
            if abs(math.cos(theta)) < 1e-12:
                close(odd_signed/odd, math.sin(theta)*bessel(0,q))
                alpha, pa = branch(.12, .91, theta, math.sqrt(q/2))
                beta, pb = branch(.91, .12, theta, math.sqrt(q/2))
                # Comparing the same mixture under reversed gyro displacement.
                aa, pc = branch(.12+math.pi, .91, -theta, math.sqrt(q/2))
                bb, pd = branch(.91, .12+math.pi, -theta, math.sqrt(q/2))
                for a,b in zip(alpha,aa):
                    close(a,b)
                for a,b in zip(beta,bb):
                    close(a,-b)
                close(pa*pb.conjugate(),pc*pd.conjugate())


def check_chronological_symmetry():
    # Arbitrary off-diagonal block between unequal strengths of a bypass register.
    # A rotation multiplies a Fock block by exp(i angle times angular-momentum gap).
    # Uniform early directions eliminate every block with a nonzero gap.
    states = [(a,b) for a in range(4) for b in range(4)]
    for left, right in ((0.,.58),(.21,.64)):
        rows = []
        for k in range(24):
            v = direction(2*math.pi*k/24)
            mats = []
            for t in (left,right):
                circ = circular([1j*t*z for z in v])
                c = [components(z,4) for z in circ]
                mats.append([math.exp(-t*t/2)*c[0][a]*c[1][b] for a,b in states])
            rows.append(mats)
        for i,(a,b) in enumerate(states):
            for j,(d,e) in enumerate(states):
                val = sum(l[i]*r[j].conjugate() for l,r in rows)/len(rows)
                if a-b != d-e:
                    close(val,0)


def check_anisotropy_and_unary():
    for q in (.3,.636,1.):
        for weights, angles in (([.5,.5],[0.,math.pi]),([.1,.3,.6],[.1,.77,1.65])):
            direct = sum(w*z*math.cos(q*math.sin(a-b)) for w,a in zip(weights,angles)
                         for z,b in zip(weights,angles))
            series = bessel(0,q) + 2*sum(bessel(2*r,q)*abs(sum(w*cmath.exp(2j*r*a)
                     for w,a in zip(weights,angles)))**2 for r in range(1,12))
            close(direct,series)
            assert direct >= bessel(0,q)-1e-12
        for s in (-1,1):
            eta = math.sqrt(q/2)
            late = circular([1j*eta*x for x in direction(.47)])
            early = circular([eta*x for x in direction(.47+s*math.pi/2)])
            close(early[0], -s*late[0])
            close(early[1], s*late[1])
            close(sum(abs(x)**2 for x in late), q/2)


def majority(count, usable, bias):
    # Dynamic programming for accepted +1 versus -1 and discarded zero.
    scores = {0: 1.}
    for _ in range(count):
        new = {}
        for vote,p in scores.items():
            for x,w in ((0,1-usable),(-1,usable*(1-bias)/2),(1,usable*(1+bias)/2)):
                new[vote+x] = new.get(vote+x,0.) + p*w
        scores = new
    return sum(p for s,p in scores.items() if s>0) + scores.get(0,0.)/2


if __name__ == '__main__':
    check_readouts()
    check_chronological_symmetry()
    check_anisotropy_and_unary()
    a = majority(8,.5*math.exp(-.5),bessel(0,.5))
    b = majority(8,-math.expm1(-1)/2,bessel(0,.5))
    q = .636
    w = -math.expm1(-2*q)/2
    c = majority(7,w,bessel(0,q))
    close(a,.9561046102181422)
    close(b,.9606269668568392)
    close(c,.9519361522506776)
    assert (1-w)**5/2 > .05 > (1-w)**6/2
    print(f'Identical-kick checks passed. Single-phonon {a:.8%}; circular parities {b:.8%} and {c:.8%}.')
