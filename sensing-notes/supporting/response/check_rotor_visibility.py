"""Early/late spin-1 phases and finite, visibility-robust decision rules."""

import cmath
import math


G_MINUS, G_ZERO, G_PLUS = 4/7, 2/7, 1/7
OUTER = G_MINUS+G_PLUS
D, VISIBILITY, RETENTION = .1, .9, .8


def close(a, b, tolerance=1e-10):
    assert abs(a-b)<tolerance, (a, b)


def angles(size):
    return [2*math.pi*j/size for j in range(size)]


def port_paths(size, retention):
    grid = angles(size)
    return [(a, b, ((retention if i==j else 0)+(1-retention)/size)/size)
            for i, a in enumerate(grid) for j, b in enumerate(grid)]


def switched_fringe(size, m, s_a, s_b):
    paths_a, paths_b = port_paths(size, s_a), port_paths(size, s_b)
    return sum(w*v*cmath.exp(2j*m*(ae+al-be-bl))
               for ae,al,w in paths_a for be,bl,v in paths_b)


def echo(size, m, retention):
    return sum(w/size*cmath.exp(2j*m*(ae+al-2*b))
               for ae,al,w in port_paths(size, retention) for b in angles(size))


def joint(d):
    data = {}
    for energy, g, offset in [(-1,G_MINUS,d),(0,G_ZERO,0),(1,G_PLUS,-d)]:
        for sign in (-1,1):
            prob = 0.
            for u,size in enumerate((4,8)):
                fringe = switched_fringe(size, energy, RETENTION, RETENTION).real
                population = g+(1-2*u)*offset
                prob += .5*population*(1+sign*VISIBILITY*fringe)/2
            data[energy,sign] = prob
    return data


def kl(p, q):
    return p*math.log(p/q)+(1-p)*math.log((1-p)/(1-q))


def binomial_upper(n, p, threshold):
    return math.fsum(math.comb(n, k)*p**k*(1-p)**(n-k) for k in range(threshold,n+1))


def check_relative_phase():
    # Average an arbitrarily phase-shifted state pair in two common quadratures.
    for apparatus in (0, .4, 1.67, 2.89):
        for material in (-.71, .71):
            f0 = .82*cmath.exp(1j*apparatus)
            fm = .53*cmath.exp(1j*(apparatus+material))
            relative = (fm*f0.conjugate()).real
            close(relative, .82*.53*math.cos(material))
            close((fm.real*f0.real+fm.imag*f0.imag)/2, relative/2)
            # Direct contraction of product equatorial order-qubit density matrices.
            rho = lambda f: [[.5, f.conjugate()/2], [f/2, .5]]
            one, two = rho(fm), rho(f0)
            for s in (-1,1):
                vector = {(0,1): 1/math.sqrt(2), (1,0):s/math.sqrt(2)}
                prob = sum(bra*ket*one[i][k]*two[j][l]
                           for (i,j),bra in vector.items() for (k,l),ket in vector.items())
                close(prob,(1+s*relative)/4)


def main():
    for m in (-1,0,1):
        for u, size in enumerate((4,8)):
            switched = switched_fringe(size,m,RETENTION,RETENTION)
            expected = 1 if m==0 else (1-u)*RETENTION**2
            close(switched,expected)
            close(echo(size,m,RETENTION**2), expected)
    check_relative_phase()
    null, alt = joint(0), joint(D)
    for sign in (-1,1):
        close(sum(null[m,sign] for m in (-1,0,1)),sum(alt[m,sign] for m in (-1,0,1)))
    for m,g in ((-1,G_MINUS),(0,G_ZERO),(1,G_PLUS)):
        close(alt[m,1]+alt[m,-1],g)
    rminus = (alt[-1,1]-alt[-1,-1])/G_MINUS
    rplus = (alt[1,1]-alt[1,-1])/G_PLUS
    close(G_PLUS*G_MINUS*(rminus-rplus)/(G_MINUS*rminus+G_PLUS*rplus),D)
    print(f"Order and energy marginals unchanged; lower fringe {rminus:.6f}, upper {rplus:.6f}.")

    p = G_PLUS/OUTER
    q = {s:alt[1,s]/(alt[-1,s]+alt[1,s]) for s in (-1,1)}
    for s in (-1,1):
        close(null[1,s]/(null[-1,s]+null[1,s]),p)
        close(p*q[s]/p+(1-p)*(1-q[s])/(1-p),1)
        close(q[s]*p/q[s]+(1-q[s])*(1-p)/(1-q[s]),1)
    inc = [x for v in q.values() for x in (math.log(v/p), math.log((1-v)/(1-p)))]
    growth = sum((alt[1,s]+alt[-1,s])*kl(q[s],p) for s in (-1,1))
    null_drift = OUTER*min(kl(p,val) for val in q.values())
    alt_mean = (math.log(20)+max(inc))/growth
    null_mean = (math.log(20)-min(inc))/null_drift
    close(alt_mean,840.536331812306,1e-7)
    close(null_mean,1328.3048283359622,1e-7)
    print(f"Upper energy conditional on outer bright {q[1]:.9f}, dark {q[-1]:.9f}.")
    print(f"Sequential 5%/5% bounds: mean alternative <= {alt_mean:.4f}, "
          f"worst allowed Gibbs drift <= {null_mean:.4f} specimens.")

    retain = 2*G_PLUS
    positive = (alt[1,-1]+(G_PLUS/G_MINUS)*alt[-1,1])/retain
    close(positive,.563)
    size, power = (binomial_upper(546,v,293) for v in (.5,positive))
    print(f"546 retained, cutoff 293: false alarm {size:.7f}, power {power:.7f}, "
          f"mean specimens {546/retain:.0f}.")
    win, lose = 2*alt[-1,1]*alt[1,-1], 2*alt[-1,-1]*alt[1,1]
    print(f"Two-specimen temperature-free test: pair retained {win+lose:.7f}, "
          f"positive conditional on retention {win/(win+lose):.7f}.")


if __name__=="__main__":
    main()
