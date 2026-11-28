"""Addressed bond sensing: specimen tags, an exchange echo and a heralded search."""

from fractions import Fraction as F
from itertools import product
from math import asin, ceil, comb, exp, log, sin, sqrt

import numpy as np


def bernoulli_kl(p, q):
    return p * log(p / q) + (1-p) * log((1-p) / (1-q))


def physical_echo():
    x = np.array([[0, 1], [1, 0]], dtype=complex)
    y = np.array([[0, -1j], [1j, 0]], dtype=complex)
    z = np.diag([1, -1])
    i = np.eye(2)
    a, b = np.kron(x, i), np.kron(i, y)
    p, q, r = np.kron(x, x), np.kron(y, y), np.kron(z, z)
    c = a @ b
    ident = np.eye(4)
    # Bell-diagonal specimen, including nonzero correlations.
    rho = (ident + .12*p + .07*q - .19*r) / 4
    assert np.min(np.linalg.eigvalsh(rho)) > 0
    for width in [log(4/3), log(4)]:
        aa = width/4
        rates = (aa, aa, .4-aa)
        weights = [(1-exp(-2*rate))/2 for rate in rates]
        overlaps = np.zeros((3, 3), dtype=complex)
        repaired = overlaps.copy()
        for bits in product((0, 1), repeat=3):
            jump, prob = ident.copy(), 1.
            for bit, op, weight in zip(bits, (p, q, r), weights):
                if bit:
                    jump = op @ jump
                prob *= weight if bit else 1-weight
            idle = jump @ r  # XY revival, K=0
            responses = [idle, b@idle@a, a@idle@b]
            fixed = [idle, c@responses[1], c@responses[2]]
            for j, k in product(range(3), repeat=2):
                overlaps[j,k] += prob*np.trace(responses[j]@rho@responses[k].conj().T)
                repaired[j,k] += prob*np.trace(fixed[j]@rho@fixed[k].conj().T)
        visibility = exp(-width)
        assert np.allclose(overlaps, [[1,0,0],[0,1,visibility],[0,visibility,1]])
        mean = -exp(-.8)
        assert np.allclose(repaired, [[1,mean,mean],[mean,1,visibility],
                                      [mean,visibility,1]])
        residual = (visibility-mean**2)/(1-mean**2)
        assert abs(residual) <= 1

    for mask, event, common in product((0, 1), repeat=3):
        jmp = (r if common else ident) @ (p if event*mask else ident)
        idle = jmp @ r
        fixed = [c@b@idle@a, c@a@idle@b]
        phase = -(-1)**common
        for route in (0, 1):
            assert np.allclose(fixed[route], phase*(-1)**(mask*route*event)*idle)
        # A known marked reference yields the parity event on its untouched route.
        if mask == 1:
            assert np.allclose(fixed[0], (-1)**event * fixed[1])


def search_success(m, target_marks, shots, pulse, reference_error, local_error):
    """Exact permutation-symmetric density matrix. A missed deadline scores zero."""
    n = m-1
    a, b = F(2, m)-1, F(2, m)
    decoherence = (1-2*local_error)**2
    # mass, marked population, marked-to-unmarked amplitude per label,
    # population along the uniform unmarked vector
    states = {0: (F(1), F(1, m), F(1, m), F(n, m))}
    success = F(0)
    for _ in range(shots):
        following = {}
        for accepted, (mass, s, x, q) in states.items():
            for fired, pf in [(False, 1-pulse), (True, pulse)]:
                cross = (-1 if fired else 1)*decoherence*x
                unmarked = decoherence*q + (1-decoherence)*(mass-s)/n
                for flag, pr in [(not fired, reference_error), (fired, 1-reference_error)]:
                    prob = pf*pr
                    if not prob:
                        continue
                    if flag:
                        ns = a*a*s + 2*a*b*n*cross + b*b*n*unmarked
                        nx = a*b*(s-unmarked) + (b*b*n-a*a)*cross
                        nq = b*b*n*s - 2*a*b*n*cross + a*a*unmarked
                    else:
                        ns, nx, nq = s, cross, unmarked
                    next_count = accepted + int(flag)
                    if next_count == target_marks:
                        success += prob*ns
                    else:
                        dest = following.setdefault(next_count, [F(0)]*4)
                        for j,val in enumerate((mass, ns, nx, nq)):
                            dest[j] += prob*val
        states = following
    return success


def search_benchmarks():
    m, delta = 64, .05
    evidence = m*bernoulli_kl(delta/m, 1-delta)
    null_mean = evidence/bernoulli_kl(.125, .375)
    imperfect_mean = evidence/(.8*bernoulli_kl(.1625, .3875))
    assert 1216.98 < null_mean < 1216.99 and 1977.99 < imperfect_mean < 1978
    print(f"independent dimers; expected null calls >= {null_mean:.4f} ideal, "
          f"{imperfect_mean:.4f} impaired")
    sigma0 = (log(40)+log(7/5))/bernoulli_kl(.125,.375)
    sigma1 = (log(40*m)+log(3))/bernoulli_kl(.375,.125)
    assert m*sigma0 < 1641 and (m-1)*sigma0+sigma1 < 1659
    assert ceil((.95*m-1)/.25) == 240
    grover = sin(13*asin(1/sqrt(m)))**2
    p = F(1,4)
    ideal = search_success(m,6,40,p,F(0),F(0))
    completion = 1-sum(F(comb(40,k))*p**k*(1-p)**(40-k) for k in range(6))
    assert abs(float(ideal) - grover*float(completion)) < 1e-13
    eps = F(1,100)
    vote_error = 3*eps**2-2*eps**3
    for n, flips, reported in [(42,F(0),'0.96263'),(42,F(1,10000),'0.95670'),
                               (50,F(1,2000),'0.95542')]:
        observed = search_success(m,6,n,p,vote_error,flips)
        assert observed > F(reported)
        print(f"collective shutter: {n} attempts, local flip {float(flips):.4f}, "
              f"location probability {float(observed):.8f}")
    print(f"observed fault bit, 40 ideal attempts: {float(ideal):.8f}")


if __name__ == "__main__":
    physical_echo()
    search_benchmarks()
