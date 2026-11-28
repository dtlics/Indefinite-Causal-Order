"""Finite broadband pump search, using only the Python 3 standard library.

Each independent packet has one global order qubit. The hypotheses are all
lines at cancellation, or one displaced line of unknown index and sign. Its
sign has no effect on this X-basis measurement. Idler counts are independently
thinned; a separate, observed all-packet erasure discards the whole record.
"""

from cmath import exp, phase
from itertools import product
from math import ceil, comb, expm1, fsum, log, log1p, pi, sin, sqrt


def geom(mean, n):
    return (mean / (1+mean))**n / (1+mean)


def conditional_phase(mean, efficiency, omega):
    # E[exp(i*omega*(m+1)) | ell] is this base to power ell+1.
    z = exp(1j*omega)
    return z / (1 + (1-efficiency)*mean/(1+efficiency*mean)*(1-z))


def verify_thinning():
    for mean, eff, omega in product((.1, 1.2, 4), (.01, .5, .95, 1.), (-.31, .31)):
        base = conditional_phase(mean, eff, omega)
        for ell in range(5):
            terms = [geom(mean, m) * comb(m, ell) * eff**ell * (1-eff)**(m-ell)
                     for m in range(ell, 230)]
            den = fsum(terms)
            assert abs(den - geom(eff*mean, ell)) < 1e-13
            value = sum(w*exp(1j*omega*(m+1)) for m, w in enumerate(terms, start=ell)) / den
            assert abs(value - base**(ell+1)) < 4e-13


def receiver_parameters(nbar, gain, eps):
    u = gain - (gain-1)*exp(1j*eps)
    omega = 2*phase(u)
    mean = (nbar+1)*abs(u)**2-1
    assert abs(mean-(nbar+(nbar+1)*4*gain*(gain-1)*sin(eps/2)**2)) < 2e-10
    return mean, omega


def affinities(nbar, gain, eps, eff, visibility, readout, tail_tol=3e-13):
    mean, omega = receiver_parameters(nbar, gain, eps)
    base = conditional_phase(mean, eff, omega)
    # w_l = sqrt[P_0(l) P_h(l)] = w0 * ratio**l.
    mu0, mu1 = eff*nbar, eff*mean
    w0 = 1/sqrt((1+mu0)*(1+mu1))
    ratio = sqrt(mu0/(1+mu0)*mu1/(1+mu1))
    stop = 1 if ratio == 0 else max(1, ceil(log(tail_tol*(1-ratio)/w0) / log(ratio)))
    tail = w0*ratio**stop/(1-ratio)
    def coeff(sign):
        # Sum of w_l times square root of the conditional X outcome probability.
        def terms():
            w, z = w0, base
            for _ in range(stop):
                prob = min(1., max(0., (1+sign*visibility*z.real)/2))
                yield w*sqrt(prob)
                w, z = w*ratio, z*base
        return fsum(terms())
    plus, minus = coeff(1), coeff(-1)
    # Adding the positive omitted weight gives upper bounds for affinities.
    # The small extra margin also dominates float roundoff at these settings.
    pad = tail+8e-12
    a, b = plus+pad, minus+pad
    c0 = a*sqrt((1+visibility)/2) + b*sqrt((1-visibility)/2)
    cj = a*a+b*b
    return 1-readout+readout*c0, 1-readout+readout*cj


def verifies_joint_affinity():
    # Independent two-line enumeration includes both unknown-location tag laws
    # and the same single order-bit outcome for the two lines.
    nbar, gain, eps, eff, vis, eta = .8, 1.5, .6, .7, .8, .85
    mean, omega = receiver_parameters(nbar, gain, eps)
    b = conditional_phase(mean, eff, omega)
    c0, cj = affinities(nbar, gain, eps, eff, vis, eta)
    tags = range(65)
    null, marked = [geom(eff*nbar, l) for l in tags], [geom(eff*mean, l) for l in tags]
    base = [(b**(l+1)).real for l in tags]
    total0 = totalj = 0.
    for i, j, s in product(tags, tags, (1, -1)):
        law0 = null[i]*null[j]*(1+s*vis)/2
        lawh = marked[i]*null[j]*(1+s*vis*base[i])/2
        lawj = null[i]*marked[j]*(1+s*vis*base[j])/2
        total0 += sqrt(law0*lawh)
        totalj += sqrt(lawh*lawj)
    assert abs(1-eta+eta*total0 - c0) < 1e-9
    assert abs(1-eta+eta*totalj - cj) < 1e-9


def union_risk(c0, cj, lines, packets):
    return min(1., max(lines*c0**packets, c0**packets+(lines-1)*cj**packets))


def min_passing(test):
    hi = 1
    while not test(hi):
        hi *= 2
    lo = 0
    while hi-lo > 1:
        mid = (hi+lo)//2
        if test(mid):
            hi = mid
        else:
            lo = mid
    return hi


def genie_error(nbar, z, packets, terms=60):
    # E[(1-sqrt(1-H^{-(packets+sum n)}))/2], H=1+z. The sum has
    # positive coefficients; the omitted tail is bounded by its first moment
    # factor times the total remaining coefficient mass.
    h = log1p(z)
    def root_moment(k):
        return (1/(1+(nbar+1)*expm1(k*h)))**packets
    total = 0.
    coef, used = .5, 0.
    for k in range(1, terms+1):
        total += coef*root_moment(k)
        used += coef
        coef *= (k-.5)/(k+1)
    return total/2, (total+(1-used)*root_moment(terms+1))/2


def run():
    verify_thinning()
    verifies_joint_affinity()
    nbar, gain, eps, lines = 1000., 2., .001, 64
    mean, omega = receiver_parameters(nbar, gain, eps)
    print(f'Marked mean {mean:.9f}, |omega| {abs(omega):.9f}')
    for eff, vis, eta in ((1.,1.,1.), (.95,.95,.9), (.8,.95,.9), (.01,.9,.8)):
        c0, cj = affinities(nbar, gain, eps, eff, vis, eta)
        print(f'xi {eff:.2f}, v {vis:.2f}, eta {eta:.2f}: C0h <= {c0:.9f}, Chj <= {cj:.9f}')
        for count in (1,lines):
            n = min_passing(lambda t: union_risk(c0, cj, count, t) <= .05)
            print(f'  {count:2} lines, ML {n} raw packets, max error <= {union_risk(c0, cj, count, n):.7f}')

    single_plus = (1+(exp(1j*omega)/(1+mean*(1-exp(1j*omega)))).real)/2
    t_scalar = ceil(log(.05)/log(single_plus))
    print(f'Ideal single-line any-negative X readout: {t_scalar} packets, '
          f'miss probability {single_plus**t_scalar:.7f}, null false-alarm probability 0')

    # Restrict to null vs one specified line and known displacement sign,
    # independently random pump offsets across lines. Grant initial n and the
    # phase of the second pump after the compulsory first interaction.
    z = 4*gain*(gain-1)*sin(eps/2)**2
    first_possible = min_passing(lambda t: genie_error(nbar, z, t)[0] <= .05)
    prior_bad = genie_error(nbar, z, first_possible-1)
    prior_good = genie_error(nbar, z, first_possible)
    assert prior_bad[0] > .05 and prior_good[1] <= .05
    print(f'Known-line chronological lower bound: {first_possible} packets; '
          f'genie errors at T-1, T = {prior_bad[0]:.9f}, {prior_good[1]:.9f}')
    nuller = ceil(-log(.05)/log1p((nbar+1)*z))
    print(f'Chronological all-line nulling signal counts: {nuller} packets, '
          f'worst-case miss {(1+(nbar+1)*z)**(-nuller):.7f}, false alarms 0')
    # On the no-signal branch each diagonal order unitary is CP-dominated
    # by twice the same Z dephaser; the tag density is at most null/(1+z).
    no_signal = 1/(1+(nbar+1)*z)
    def location_lower(packets):
        return max(0., no_signal**packets - (2/(1+z))**packets/lines)
    assert location_lower(5) > .49 and location_lower(6) < .05
    print(f'Fixed global switch: five packets have location error at least '
          f'{location_lower(5):.9f} before any readout loss.')


if __name__ == '__main__':
    run()
