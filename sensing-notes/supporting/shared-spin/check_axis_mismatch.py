"""Exact finite bounds for two spectral contacts to partially shared tracial spins."""
from itertools import combinations, product
from math import ceil, comb, log, log1p, pi, sin, sqrt

import numpy as np


def krawtchouk(n, order, negatives):
    lo, hi = max(0, order - n + negatives), min(order, negatives)
    return sum((-1)**k * comb(negatives, k) * comb(n-negatives, order-k)
               for k in range(lo, hi+1))


def elementary(values, order):
    return sum(np.prod(term) for term in combinations(values, order))


def null(n):
    return np.asarray([comb(n, k) / 2**n for k in range(n+1)])


def count_law(na, nb, overlaps):
    """Bivariate count probabilities from their orthogonal expansion."""
    q0 = np.outer(null(na), null(nb))
    ratio = np.ones_like(q0)
    chi = 0
    for ell in range(1, len(overlaps)+1):
        coefficient = elementary(overlaps, ell)
        denominator = comb(na, ell)*comb(nb, ell)
        a = np.array([krawtchouk(na, ell, x) for x in range(na+1)])
        b = np.array([krawtchouk(nb, ell, x) for x in range(nb+1)])
        ratio += coefficient * np.outer(a, b) / denominator
        chi += coefficient**2 / denominator
    q1 = q0*ratio
    assert np.all(q1 >= -1e-13) and abs(q1.sum()-1) < 2e-13
    assert np.isclose(chi, np.sum(q0*(ratio-1)**2), atol=1e-12)
    return q0, q1, chi


def enumerate_signs(wa, wb, overlaps):
    result = {}
    for a in product((-1, 1), repeat=len(wa)):
        for b in product((-1, 1), repeat=len(wb)):
            key = (sum(w*x for w, x in zip(wa, a)), sum(w*y for w, y in zip(wb, b)))
            p = 2**(-len(wa)-len(wb))
            for i, r in enumerate(overlaps):
                p *= 1+r*a[i]*b[i]
            result[key] = result.get(key, 0) + p
    return result


def finite_bounds(p0, p1, target=.9):
    tv = .5*np.sum(np.abs(p1-p0))
    difference = 2*target-1
    chi = np.sum((p1-p0)**2/p0)
    # This form of 1-affinity avoids cancellation for weak axis errors.
    loss = .5*np.sum((np.sqrt(p1)-np.sqrt(p0))**2)
    affinity_lower = ceil(log1p(-difference**2)/(2*log1p(-loss)))
    chi_lower = ceil(log1p(4*difference**2)/log1p(chi))
    return tv, chi_lower, affinity_lower, 1-loss


def one_spin_switch(r, g, h):
    x = np.array([[0, 1], [1, 0]], complex)
    z = np.diag([1., -1.])
    axis = r*x + sqrt(1-r*r)*z
    a = np.cos(g)*np.eye(2) + 1j*np.sin(g)*x
    b = np.cos(h)*np.eye(2) + 1j*np.sin(h)*axis
    fringe = np.trace(a@b@a.conj().T@b.conj().T)/2
    assert np.isclose(fringe, 1-2*(1-r*r)*sin(g)**2*sin(h)**2)
    return fringe.real


def polarization_ceiling(affinity, polarization, n, trials):
    # fidelity of one spin to I/2; 1-f_spin^2 is stable near zero.
    p2 = polarization**2
    loss_f2 = p2/(2*(1+sqrt(1-p2)))
    tracial = sqrt(-np.expm1(2*trials*log(affinity)))
    actual_to_tracial = sqrt(-np.expm1(n*trials*log1p(-loss_f2)))
    return min(1, tracial + 2*actual_to_tracial)


def echo_check():
    rng = np.random.default_rng(71)
    for dim in (2, 3, 5, 8):
        def random_gate():
            basis, _ = np.linalg.qr(rng.normal(size=(dim, dim))
                                    + 1j*rng.normal(size=(dim, dim)))
            phases = rng.uniform(-pi, pi, dim)
            return (basis * np.exp(1j*phases)) @ basis.conj().T

        w, v = random_gate(), random_gate()
        u = w @ w
        branch0 = w.conj().T @ v @ w
        branch1 = w @ v @ w.conj().T
        echo = branch1.conj().T @ branch0
        switch = (u @ v).conj().T @ (v @ u)
        assert np.allclose(echo, w @ switch @ w.conj().T)
        assert np.allclose(np.trace(echo), np.trace(switch))


def concurrent_check(r):
    x = np.array([[0., 1.], [1., 0.]])
    z = np.diag([1., -1.])
    b = r*x + sqrt(1-r*r)*z
    for sign in (-1, 1):
        generator = x + sign*b
        fringe = np.mean(np.exp(1j*pi*np.linalg.eigvalsh(generator))).real
        assert np.isclose(fringe, np.cos(pi*sqrt(2+2*sign*r)))
        print(f"Concurrent B sign {sign:+}, two-run P={1-.5*((1+fringe)/2)**2:.8f}")


if __name__ == '__main__':
    echo_check()
    concurrent_check(.05)
    unequal = [.13, -.08, .19]
    for na, nb, overlaps in [(3, 4, unequal), (4, 3, [.05]), (4, 4, [-.5, .5])]:
        p0, p1, _ = count_law(na, nb, overlaps)
        direct = enumerate_signs([1]*na, [1]*nb, overlaps)
        for i, j in product(range(na+1), range(nb+1)):
            assert np.isclose(p1[i, j], direct[na-2*i, nb-2*j])
    for k, m in [(4, 1), (8, 1), (8, 4), (8, 8)]:
        p0, p1, chi = count_law(k, k, [.05]*m)
        tv, chi_n, h_n, affinity = finite_bounds(p0, p1)
        print(f"K={k}, m={m}: one-shot ordinary P={(1+tv)/2:.8f}, "
              f"chi2={chi:.10g}, N90 >= {max(chi_n, h_n):,} "
              f"(chi bound {chi_n:,}), affinity={affinity:.12f}")
        if k == 8 and m == 1:
            for pol in (1e-5, 1e-4, 1e-3):
                lo, hi = 0, h_n
                while hi-lo > 1:
                    mid = (lo+hi)//2
                    if polarization_ceiling(affinity, pol, 2*k, mid) < .8:
                        lo = mid
                    else:
                        hi = mid
                print(f"  polarization {pol:g}: N90 >= {lo+1:,}")
    r = .05
    p0 = np.array([.5, .5])
    p1 = (1+np.array([r, -r]))/2
    print("Resolved unequal weights, one known shared bit: N90 >=", finite_bounds(p0, p1)[2])
    for k, budget in [(4, 47), (8, 250), (16, 1035)]:
        independent, aligned, chi = count_law(k, k, [1.])
        assert np.isclose(chi, 1/k**2)
        assert finite_bounds(independent, aligned)[2] == budget
        print(f"Freely aligned collective axes, K={k}: N90 >= {budget}")
    # Strong spectral readings of generic binary-weight sums resolve individual signs.
    exponents = [1, 2, 4]
    for rs in ([.05], [.1, -.2]):
        disjoint = enumerate_signs(exponents, exponents, [])
        matched = enumerate_signs(exponents, exponents, rs)
        chi = sum((matched[k]-p)**2/p for k, p in disjoint.items())
        assert np.isclose(chi, np.prod([1+r*r for r in rs])-1)
    c_single = one_spin_switch(r, pi/2, pi/2)
    c_composite = one_spin_switch(r, pi/2, pi/4)
    print(f"single-shared switch P={(3-c_single)/4:.8f}, "
          f"three-run composite P >= {1-.5*((1+c_composite)/2)**3:.8f}")
    print("Direct spin traces, orthogonal expansions and weighted-sign checks passed.")
