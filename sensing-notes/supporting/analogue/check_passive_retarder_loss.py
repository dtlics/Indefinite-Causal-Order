"""Quarter-wave sample, interstage loss, and polarization monitoring. Stdlib only."""
import cmath
import math
from collections import defaultdict


def concentrations(n, eps, loss, collect):
    transmitted_b = (1-loss)*math.cos(eps/2)**2
    detected_a = loss*collect/2
    missed_a = loss*(1-collect)/2
    return transmitted_b, detected_a, missed_a


def contrasts(n, eps, loss, collect):
    p_b, p_d, u = concentrations(n,eps,loss,collect)
    t, w = p_b+p_d, cmath.exp(-1j*eps)
    r = 1/(1+n*u*(1+w)/(1+n*t))
    p = n*t/(1+n*t)
    term = r/(1+n*t)
    ratio = p*w*r
    tag = 0.
    tail = abs(term)/(1-abs(ratio))
    while tail > 1e-13:
        tag += abs(term.imag)
        term *= ratio
        tail *= abs(ratio)
    # 1-cos(eps) via half angle for small separations.
    den = (1+2*n*(t*math.sin(eps/2)**2+u*math.cos(eps/2)**2)
           + 1j*n*(t-u)*math.sin(eps))
    return tag, abs((1/den).imag)


def coherent_erasure(n, eps, loss, overlap):
    # A pair of calibrated pi shifts on one route, bracketing the lossy section.
    w = cmath.exp(-1j*eps)
    stay = math.cos(eps/2)**2
    surviving = 1-stay + stay*w
    escaped = overlap*(1+w)/2
    overlap_one = (1-loss)*surviving + loss*escaped
    return abs((1/(1+n*(1-overlap_one))).imag)


def majority(contrast):
    if contrast <= .05:
        return None
    p = (1+contrast)/2
    # Symmetric odd-majority error recurrence from 1,3,5,... trials.
    error, tie = 1-p, 1.
    for k in range(2000):
        if error <= .05:
            return 2*k+1
        tie *= (2*k+1)/(2*(k+1))*4*p*(1-p)
        error -= .5*contrast*tie
    return None


def enumerate_loss_flags():
    # Sum four-mode polarization occupations directly at each input n, then thermal average.
    nbar, eps, loss, collect = .31, .37, .45, .72
    pb, pd, u = concentrations(nbar,eps,loss,collect)
    other = 1-pb-pd-u
    w = cmath.exp(-1j*eps)
    diagonal, cross = defaultdict(float), defaultdict(complex)
    for n in range(27):
        pn = (nbar/(nbar+1))**n / (nbar+1)
        for m in range(n+1):
            for k in range(n-m+1):
                for lost in range(n-m-k+1):
                    rest = n-m-k-lost
                    mult = math.comb(n,m)*math.comb(n-m,k)*math.comb(n-m-k,lost)
                    prob = pn*mult*pb**m*pd**k*u**lost*other**rest
                    diagonal[m,k] += prob
                    cross[m,k] += prob * w**m * (-w)**(k+lost)
    t = pb+pd
    r = (1+nbar*t)/(1+nbar*t+nbar*u*(1+w))
    for m,k in ((0,0),(1,0),(0,2),(3,2)):
        predicted = (-1)**k*w**(m+k)*r**(m+k+1)
        assert abs(cross[m,k]/diagonal[m,k]-predicted) < 1e-11
    tagged = sum(abs(c.imag) for c in cross.values())
    plain = abs(sum((-1)**k*c.imag for (m,k),c in cross.items()))
    expected = contrasts(nbar,eps,loss,collect)
    assert abs(tagged-expected[0])+abs(plain-expected[1]) < 1e-11


if __name__ == "__main__":
    enumerate_loss_flags()
    for loss, fraction in ((0,0),(.10,1),(.50,1),(.90,1),(.50,.999),
                           (.50,.995),(.50,.99),(.50,.90),(.50,0)):
        tag, plain = contrasts(1000,.001,loss,fraction)
        print(f"loss={loss:.2f}, collected={fraction:.3f}, d_tag={tag:.9f}, d_plain={plain:.9f}, "
              f"tag/one-parity-field budgets {majority(tag)}/{majority(plain)}")
    assert majority(contrasts(1000,.001,.5,1)[1]) == 11
    for loss in (0.,.1,.5,.9,1.):
        assert abs(contrasts(30,.07,loss,1)[1] - coherent_erasure(30,.07,loss,1)) < 2e-14
    for overlap in (1,.999,.995,.99,0):
        erased = coherent_erasure(1000,.001,.5,overlap)
        print(f"Phase plates around loss, escape-mode overlap={overlap:g}: "
              f"control contrast={erased:.9f}, packets={majority(erased)}")
    print("Thermal Fock sum and conditional missing-photon coherences verified.")
