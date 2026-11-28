"""Finite checks for parity-kinetics variable dwell. Python 3.8+, standard library."""
from collections import Counter
from math import exp, log, isclose, fsum, e


def close(x, y):
    assert isclose(x, y, rel_tol=3e-7, abs_tol=8e-14), (x, y)


def transform(values):
    out = list(values)
    width = 1
    while width < len(out):
        for start in range(0, len(out), 2 * width):
            for i in range(start, start + width):
                a, b = out[i], out[i + width]
                out[i], out[i + width] = a + b, a - b
        width *= 2
    return [x / len(out) for x in out]


def data(k, beta, gamma, kappa, t):
    size = 2**k
    cols = [[], [], []]
    for word in range(size):
        n = bin(word).count("1")
        rotate = ((word << 1) % size) | (word >> (k-1))
        boundary = bin(word ^ rotate).count("1")
        coeff = beta**n * exp(-2*t*(gamma*n/k + kappa*boundary))
        for col, factor in zip(cols, (1., -2*t*n/k, -2*t*boundary)):
            col.append(coeff*factor)
    return [transform(col) for col in cols]


def flags_components(k, opened):
    parent = list(range(k))
    def leader(i):
        while parent[i] != i:
            i = parent[i]
        return i
    for i in range(k):
        if opened & (1 << i):
            parent[leader(i)] = leader((i+1) % k)
    return [leader(i) for i in range(k)]


def component_checks(k, b, z, t):
    """Enumerate graph configurations to test both analytic component bounds."""
    known_genie = tangent_genie = 0.
    count = [0.]*(k+1)
    for flags in range(2**k):
        n = bin(flags).count("1")
        weight = (1-z)**n*z**(k-n)
        component = flags_components(k, flags)
        sizes = Counter(component)
        for m in sizes.values():
            count[m] += weight
        u = {c: 4*b**(2*m)/(1-b**(2*m)) for c, m in sizes.items()}
        known_genie += weight*(t/k)**2*fsum(m*m*u[c] for c, m in sizes.items())
        inside, between = Counter(), Counter()
        for x, y in zip(component, component[1:] + component[:1]):
            if x == y:
                inside[x] += 1
            else:
                between[tuple(sorted((x, y)))] += 1
        lift = fsum(n*n*u[c] for c, n in inside.items())
        lift += .25*fsum(n*n*u[c]*u[d] for (c,d), n in between.items())
        tangent_genie += weight*(t/k)**2*lift
    for m in range(1, k):
        close(count[m], k*z*z*(1-z)**(m-1))
    close(count[k], (1-z)**k + k*z*(1-z)**(k-1))
    return known_genie, tangent_genie


def moment_info(k, b, z, t):
    m, q, m3, m4 = (b**j*z*z for j in range(1,5))
    cov11 = 1 + 2*q - 3*m*m
    cov12 = 2*m + 2*m3 - 4*m*q
    cov22 = 1 + 2*m*m + 2*m4 - 5*q*q
    variance = cov11/m**2 + cov22/q**2 - 2*cov12/(m*q)
    return 4*t*t/(k*variance), (m, q), (cov11, cov12, cov22)


def check(k, beta, gamma, kappa, t):
    p, dg, dk = data(k, beta, gamma, kappa, t)
    close(fsum(p), 1)
    assert min(p) > 0
    b, z = beta*exp(-2*gamma*t/k), exp(-2*kappa*t)
    efficient_moment, means, covariance = moment_info(k, b, z, t)
    totals = [0.]*3
    for y, py in enumerate(p):
        spins = [1-2*((y >> i)&1) for i in range(k)]
        u = sum(spins)/k - means[0]
        v = sum(spins[i]*spins[(i+1)%k] for i in range(k))/k - means[1]
        for i, value in enumerate((u*u, u*v, v*v)):
            totals[i] += k*py*value
        tangent = dg[y] - dk[y]/(2*k)
        local = fsum(p[y^(1<<i)^(1<<((i+1)%k))]
                     -p[y^(1<<i)]-p[y^(1<<((i+1)%k))]+py for i in range(k))
        close(tangent, -t*local/(2*k))
    for x, y in zip(totals, covariance):
        close(x, y)
    close(log(beta*means[0]/means[1])/(2*t), gamma/k)
    close(log(means[1]/means[0]**2)/(4*t), kappa)
    known = fsum(d*d/u for d,u in zip(dg,p))
    cross = fsum(x*y/u for x,y,u in zip(dg,dk,p))
    nuisance = fsum(x*x/u for x,u in zip(dk,p))
    efficient = fsum((x-cross*y/nuisance)**2/u for x,y,u in zip(dg,dk,p))
    tangent = fsum((x-y/(2*k))**2/u for x,y,u in zip(dg,dk,p))
    known_genie, tangent_genie = component_checks(k, b, z, t)
    fp = 4*t*t*b**(2*k)/(1-b**(2*k))
    s = beta*beta
    A, B = s*(1+s)/(1-s)**4, s*s*(3+s)/(1-s)**4
    assert fp <= efficient + 5e-14
    assert efficient_moment <= efficient + 5e-14
    assert efficient <= tangent + 5e-14
    assert tangent <= tangent_genie + 5e-14 <= fp+4*t*t*z*z*B/k+1e-13
    assert known <= known_genie + 5e-14 <= fp+4*t*t*z*z*A/k+1e-13
    return efficient_moment, efficient, tangent, fp


def optimum(a, per_time):
    """Return the ideal parity optimum for gamma=1 with amplitude-squared a."""
    n = 1 if per_time else 2
    lo, hi = n-1., float(n)
    for _ in range(60):
        x = (lo+hi)/2
        if (n-x)*exp(x) > n*a:
            lo = x
        else:
            hi = x
    x = (lo+hi)/2
    # Evaluate directly; accurate also for very weak ordinary parity amplitude.
    return a*x/(exp(x)-a) if per_time else a*x*x/(4*(exp(x)-a))


if __name__ == "__main__":
    examples = [(5,.2,1.,.4,.13), (6,.4,.7,2.,.23), (7,.65,2.,.6,.31),
                (8,.5,1.,10.,.01418), (8,.2,1.,1.,.4), (6,.05,1.,.8,.26)]
    for args in examples:
        lower, full, tangent, parity = check(*args)
        print("K=%d, beta=%.2g, gamma=%.2g, kappa=%.2g, t=%.5g: " % args
              + f"ordinary moment/full/profile-direction/parity {lower:.7g}, {full:.7g}, {tangent:.7g}, {parity:.7g}")
    k, beta, gamma, kappa = 8, .5, 1., 10.
    s, a = beta*beta, beta**(2*k)
    B = s*s*(3+s)/(1-s)**4
    eta, visibility = .8, .9
    print("All ordinary lags at the final comparison point (K=8, beta=.5, gamma=1, kappa=10):")
    print("per unit time, all-design bound %.9g, switched %.9g"
          % (optimum(a, True)+B/(e*k*kappa), eta*optimum(visibility**2, True)))
    print("per specimen, all-design bound %.9g, switched %.9g"
          % (optimum(a, False)+B/(e**2*k*kappa**2), eta*optimum(visibility**2, False)))

