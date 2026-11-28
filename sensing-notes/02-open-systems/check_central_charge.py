"""Exact permutation checks, optimal ordinary binomial decision and switched counts."""
from itertools import product
from cmath import exp as cexp
from math import ceil, comb, gcd, isclose, log, pi, sqrt


def mul(g, h):
    k, l = g
    j, m = h
    return ((k + (-1)**l * j) % 4, (l + m) % 2)


def core_checks():
    group = list(product(range(4), range(2)))
    identity, r, a = (0, 0), (1, 0), (0, 1)
    b, c = mul(a, r), mul(r, r)
    assert mul(a, a) == mul(b, b) == identity
    assert mul(a, b) == mul(c, mul(b, a))
    for g in group:
        assert mul(c, g) == mul(g, c)
    # Each sign projection is (I+s L_g)/2. Compute all traces of
    # Pi_c P_a Q_b using only the regular character.
    for sc, sa, sb in product((-1, 1), repeat=3):
        terms = []
        for z, x, y in product((0, 1), repeat=3):
            elem = mul(c if z else identity, mul(a if x else identity, b if y else identity))
            terms.append(sc**z * sa**x * sb**y * (elem == identity))
        assert sum(terms) == 1  # trace of Pi_c P_a Q_b is one, sector dimension four
    def change_basis(g):
        k, l = g
        return ((k-l) % 4, l)  # phi(r)=r, phi(s)=sr
    for g, h in product(group, repeat=2):
        assert change_basis(mul(g,h)) == mul(change_basis(g),change_basis(h))
    assert change_basis(c) == c and change_basis(b) == mul(c, a)
    assert mul(b, mul(a,b)) == mul(c,a)


def optimal_success_numerator(n):
    # Under equal priors, compare Bin(n,.51) and Bin(n,.53) term by term.
    low, high = 49**n, 47**n
    total = 0
    for k in range(n+1):
        total += max(low, high)
        if k < n:
            low = low*(n-k)*51 // ((k+1)*49)
            high = high*(n-k)*53 // ((k+1)*47)
    return total, 2*100**n


def meets_target(n):
    num, den = optimal_success_numerator(n)
    return 5*num >= 4*den


def check_cyclic_charges(q):
    """Construct clock/shift blocks and evaluate the B spectral projectors by Fourier sums."""
    omega = cexp(2j*pi/q)
    sector_dimensions = []
    for charge in range(q):
        g = gcd(q, charge)
        m = q // g
        step = charge // g
        traces = [[0j for _ in range(q)] for _ in range(q)]
        dimension = 0
        for alpha, beta, site in product(range(g), range(g), range(m)):
            label_a = (alpha + g*site) % q
            next_label_a = (alpha + g*((site + step) % m)) % q
            assert next_label_a == (label_a + charge) % q
            dimension += 1
            for label_b in range(q):
                # Diagonal of Q_b = (1/q) sum_l omega^(-bl) B^l at this clock site.
                diagonal = sum(omega**((beta-label_b)*power) for power in range(q)
                               if (step*power) % m == 0) / q
                traces[label_a][label_b] += diagonal
        for row in traces:
            for trace in row:
                assert abs(trace/dimension - 1/q**2) < 1e-12
        sector_dimensions.append(dimension)
    # Every row is the readout law of the covariant q-outcome equatorial measurement.
    for charge in range(q):
        probabilities = [abs(1 + omega**(charge-label))**2/(2*q) for label in range(q)]
        assert isclose(sum(probabilities), 1)
        assert isclose(probabilities[charge], 2/q)
    return sector_dimensions


def check_order_pinching():
    # An order bit with an entangled two-dimensional meter and a mixed joint state.
    columns = ((1, 2j, -1+1j, 0.5), (0.2j, -1, 2, 1-1j))
    norm = sum(abs(x)**2 for column in columns for x in column)
    for i, j in product(range(4), repeat=2):
        rho = sum(column[i]*column[j].conjugate() for column in columns)/norm
        dephased = rho if i//2 == j//2 else 0
        z_rho_z = (1 if i//2 == j//2 else -1)*rho
        assert abs(2*dephased-rho - z_rho_z) < 1e-13


if __name__ == "__main__":
    core_checks()
    expected_total = {2: 6, 3: 15, 4: 32, 5: 45, 6: 90, 8: 160}
    for q, total in expected_total.items():
        dimensions = check_cyclic_charges(q)
        assert dimensions == [q*gcd(q, c) for c in range(q)]
        assert sum(dimensions) == total
        assert q*max(dimensions) == q**3
    check_order_pinching()
    print("Matched charge dimensions, chronological spectra and covariant 2/q readout checked "
          "for q=2,3,4,5,6,8. Two-order pinching identity checked with a meter.")
    lo, hi = 0, 3000
    assert not meets_target(lo) and meets_target(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if meets_target(mid):
            hi = mid
        else:
            lo = mid
    assert not meets_target(hi-1) and meets_target(hi)
    print(f"Optimal ordinary minimum for equal-prior 80%: {hi} independent specimens")
    for n in (hi-1,hi):
        num, den = optimal_success_numerator(n)
        print(f"  {n}: {num/den:.10f}")
    mu, eta, v = 0.2, 0.8, 0.9
    dark = lambda p: eta*((1-v)/2 + v*(1-mu**2)*p)
    small = lambda q: sum(comb(21,k)*q**k*(1-q)**(21-k) for k in range(4))
    success = small(dark(0.1)), 1-small(dark(0.3))
    f_ord = mu**2/(1-(mu*0.2)**2)
    q = (1-v)/2 + v*(1-mu**2)*0.2
    f_sw = eta*(v*(1-mu**2))**2 / (q*(1-q))
    assert min(success) > .8 and isclose(f_sw/f_ord, 86.08234208145798)
    print(f"Switched 21 specimens: {success}; local information ratio {f_sw/f_ord:.6f}")
    ga = eta*v*v/(1-(v*mu*0.2)**2)
    gb = eta*v*v/(q*(1-q))
    wa, wb = 2*mu/((1+mu**2)*sqrt(ga)), 1/((1+mu**2)*sqrt(gb))
    efficient = 1/(wa+wb)**2
    thermal_slope = 0.2*0.8*log(4)
    assert isclose(efficient, 1.0529412315277702)
    assert ceil(100/(thermal_slope**2*efficient)) == 1931
    assert ceil(100/(thermal_slope**2*f_ord)) == 50734
    print(f"Unknown angle: ordinary calibration fraction {wa/(wa+wb):.6f}, information {efficient:.6f}")
    omega = cexp(2j*pi/3)
    for populations in ((1., 0., 0.), (0.2, 0.5, 0.3), (1/3,)*3):
        for level in range(3):
            measured = sum(weight * ((1-v)/3 + v*abs(1+omega**(sector-level))**2/6)
                           for sector, weight in enumerate(populations))
            assert isclose(measured, (1-v/2)/3 + v*populations[level]/2)
    assert ceil(8/(3*eta*v*v*0.1**2)) == 412
    print("Three-sector trine probabilities and uniform 412-specimen RMS budget checked.")
    # The ordinary sector law is fair for mu=0, biased as (1+ab mu)/4 in
    # the quantum sector. The switched dark probability there is 1-mu^2.
    for mu in (0, 0.2, 0.75, 1):
        s = sqrt(1-mu**2)
        # A=Z, B=mu Z+s X: normalized Re Tr[(AB)^2] = mu^2-s^2.
        assert isclose((1-(mu*mu-s*s))/2, 1-mu*mu, abs_tol=1e-15)
