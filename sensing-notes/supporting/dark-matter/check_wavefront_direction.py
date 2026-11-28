"""Wavefront-direction comparisons. Only NumPy and the Python standard library."""
from functools import lru_cache
from math import comb, pi, sqrt

import numpy as np


def switched(s, m):
    h = s*s-m*m
    z = 1+2*s+h-2j*m
    term, ratio, total = 1/z, 2*s/z, 0.
    while abs(term)/(1-abs(ratio)) > 5e-15:
        total += abs(term.imag)
        term *= ratio
    return total


def Gaussian_blocks(s, m, t, spare, nmax):
    # t is a batch of complex rays, and spare is their real reflected amplitude.
    c00 = s*(1+abs(t)**2)+2*m*t.real
    c11 = spare**2*s
    c01 = spare*(s*t+m)
    det = (1+c00)*(1+c11)-abs(c01)**2
    q00, q11, q01 = 1-(1+c11)/det, 1-(1+c00)/det, c01/det
    assert np.max(abs(q00)+abs(q11)+2*abs(q01)) < 1.12
    blocks = [(1/det)[:, None, None]]
    for n in range(1, nmax+1):
        k = np.arange(n)
        a, b = np.sqrt(n-k)[:, None], np.sqrt(k+1)[:, None]
        old = blocks[-1]
        new = np.zeros((len(t), n+1, n+1), complex)
        new[:, :-1, :-1] += q00[:, None, None]*a*old*a.T
        new[:, :-1, 1:] += q01[:, None, None]*a*old*b.T
        new[:, 1:, :-1] += q01.conj()[:, None, None]*b*old*a.T
        new[:, 1:, 1:] += q11[:, None, None]*b*old*b.T
        blocks.append(new/n)
    return blocks


def gaussian_cover():
    s, m = .45, .171
    steps, nmax = 24, 14
    # Rational Pythagorean grid. Its longest angular gap is <= 2/steps.
    u = np.arange(steps+1)/steps
    co, si = (1-u*u)/(1+u*u), 2*u/(1+u*u)
    point_max = 0.
    for transmission, spare in zip(co, si):
        t = transmission*(co+1j*si)
        plus = Gaussian_blocks(s, m, t, spare, nmax)
        minus = Gaussian_blocks(s, -m, t, spare, nmax)
        ds = np.zeros(len(t))
        for a, b in zip(plus, minus):
            delta = a-b
            eig, basis = np.linalg.eigh(delta)
            # Any such rank-one expansion gives a trace-norm upper bound,
            # independent of exact orthogonality of the returned vectors.
            norms = np.sum(abs(basis)**2, axis=1)
            approx = (basis*eig[:, None, :])@basis.conj().transpose(0,2,1)
            residual = np.sum(abs(delta-approx), axis=(1,2))
            assert np.max(norms) < 1.001 and np.max(residual) < 1e-10
            ds += .5*(np.sum(abs(eig)*norms, axis=1) + residual)
        point_max = max(point_max, max(ds))
    q = (2*s+2*m)/(1+2*s+2*m)
    tail = q**(nmax+1)*(nmax+2-(nmax+1)*q)
    second_derivative = 2*sqrt(s)+2*(1+sqrt(3))*s
    interp = second_derivative/steps**2
    # An explicit cushion covers propagation of binary64 coefficient and residual errors.
    upper = point_max+tail+interp+1e-4
    print(f"Gaussian cover: grid={point_max:.9f}, tail={tail:.9f}, "
          f"interpolation={interp:.9f}, upper={upper:.9f}")
    assert upper < .218 and switched(s,m) > .22899


def fock_witness(s, m):
    # Early boundary accepts n<=4 without measuring n inside that sector.
    nmax, nout = 4, 10
    h = s*s-m*m
    base = (1+s)**2-m*m
    a, d = (s+h)/base, m/base
    kernel = np.array([[a,d,-d],[d,a,1-a],[-d,1-a,a]])
    @lru_cache(None)
    def symmetric_entry(left, right):
        if sum(left)==0:
            return 1.
        i = next(k for k in range(3) if left[k])
        left1 = list(left)
        left1[i] -= 1
        acc = 0.
        for j in range(3):
            if right[j]:
                right1 = list(right)
                right1[j] -= 1
                acc += (kernel[i,j] * sqrt(right[j]/left[i])
                        * symmetric_entry(tuple(left1),tuple(right1)))
        return acc

    pairs = [(n,j) for n in range(nmax+1) for j in range(n+1)]
    # Each n-sector independently routes its first pulse's photons through a splitter.
    t = (1., .7, .35, .25, 0.)
    amp = {(n,j): sqrt(comb(n,j))*t[n]**j*(1-t[n]**2)**((n-j)/2)
           for n,j in pairs}
    total = 0.
    for out in range(nout+1):
        dim = min(nmax,out)+1
        delta = np.zeros((dim,dim))
        for n,j in pairs:
            mem, k = n-j, out-n+j
            if k < 0:
                continue
            for p,i in pairs:
                rest, kp = p-i, out-p+i
                if kp < 0 or (n+p)%2 == 0:
                    continue
                coefficient = symmetric_entry((n,k,i),(p,kp,j))
                delta[mem,rest] += 2*amp[n,j]*amp[p,i]*coefficient/base
        assert np.allclose(delta,delta.T)
        total += .5*sum(abs(np.linalg.eigvalsh(delta)))
    print(f"No added photons, s={s}, r={m/s:.2f}: finite ordinary D={total:.9f}, "
          f"standard switched D={switched(s,m):.9f}")
    return total


if __name__ == '__main__':
    gaussian_cover()
    assert fock_witness(.6,.3) > .31175 > switched(.6,.3)
    assert fock_witness(.7,.14) > .12600 > switched(.7,.14)
    for s in (.01,.1,.25,1.,1.1,1.5,2.,4.):
        for r in np.linspace(0,1,31):
            m=s*r
            h=s*s-m*m
            click=4*m/(1+4*s+4*h)
            hybrid=2*m/(1+2*s)
            assert switched(s,m)<=max(click,hybrid)+1e-12
            if m and s>=1:
                genie=2*m/((1+h)**2+4*m*m)/np.tanh(pi*(1+h)/(4*m))
                assert switched(s,m)<=genie+1e-12 and genie<=hybrid+1e-12
    print("Analytic regimes, Gaussian cover and finite passive witnesses passed.")
