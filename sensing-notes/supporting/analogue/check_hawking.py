"""Independent number-basis checks for paired Bogoliubov cells. Standard library."""

import cmath
import math


def geometric_characteristic(mean_pairs, angle):
    return 1 / (1 + mean_pairs * (1 - cmath.exp(1j * angle)))


def photon_sums(mean_pairs, phase, max_pairs=240):
    q = mean_pairs / (1 + mean_pairs)
    return sum((1 - q) * q**m * cmath.exp(1j * m * phase) for m in range(max_pairs))


def kraus(gain, added, number):
    return (math.sqrt(math.comb(number + added, added))
            * (gain - 1) ** (added / 2)
            * gain ** (-(number + added + 1) / 2))


def external_coherence_direct(gain, delta, x, y, max_added=80):
    total = 0j
    for m in range(max_added + 1):
        for n in range(max_added + 1 - m):
            forward = kraus(gain, m, 0) * kraus(gain, n, m) * cmath.exp(1j * delta * y * m)
            reverse = kraus(gain, n, 0) * kraus(gain, m, n) * cmath.exp(1j * delta * x * n)
            total += forward * reverse.conjugate()
    return total


def external_coherence(gain, delta, x, y):
    zeta = (gain - 1) / gain**1.5
    return gain ** -2 / (1 - zeta * (cmath.exp(1j * delta * y) + cmath.exp(-1j * delta * x)))


def control_fi(equal, opposite, theta=0):
    mean = ((1 + theta) * equal + (1 - theta) * opposite) / 2
    return ((equal - opposite) / 2) ** 2 / (1 - mean**2)


def tagged_loss(mean_pairs, eta_a, eta_b, angle):
    weight = 1 / (1 + mean_pairs * (1 - eta_a * eta_b))
    post_mean = weight * mean_pairs * eta_a * eta_b
    return weight * geometric_characteristic(post_mean, angle)


def gaussian_external(gain, delta, theta, max_added=110):
    zeta = (gain - 1) / gain**1.5
    result = 0
    for k in range(max_added + 1):
        for m in range(k + 1):
            n = k - m
            result += (math.comb(k, m) * zeta**k
                       * math.exp(-delta**2 * (m*m + n*n - 2*theta*m*n) / 2))
    return result / gain**2


def epr_threshold_success(r, eta):
    # The two commuting EPR quadratures have equal variances in each hypothesis.
    two_v_c = 1
    two_v_q = 1 - eta + eta * math.exp(-2*r)
    threshold = math.log(two_v_c/two_v_q) / (1/two_v_q - 1/two_v_c)
    return (1 + math.exp(-threshold/two_v_c) - math.exp(-threshold/two_v_q))/2


if __name__ == "__main__":
    for gain in (1.25, 1.75):
        for x, y in ((1, -1), (1, 1), (-0.7, 1.4)):
            assert abs(external_coherence_direct(gain, .57, x, y)
                       - external_coherence(gain, .57, x, y)) < 1e-12
            assert abs(photon_sums(gain - 1, .57*(x-y))
                       - geometric_characteristic(gain - 1, .57*(x-y))) < 1e-13
    n = .5
    equal = geometric_characteristic(n, 0).real
    different = geometric_characteristic(n, math.pi).real
    print("Both outputs, d=64, F switch and ordinary upper:", control_fi(equal, different), 4*2*n/64)
    print("Distinct 90% loss ports, d=64, switch FI:",
          control_fi(tagged_loss(n,.9,.9,0).real, tagged_loss(n,.9,.9,math.pi).real))
    gain, delta = 1.75, math.pi/9
    eq = external_coherence(gain, delta, 1, 1).real
    diff = external_coherence(gain, delta, 1, -1).real
    print("Exterior only, d=48 and 64, X endpoints/FI/ordinary upper:", eq, diff,
          control_fi(eq, diff), .75/48, .75/64)
    fringes = [gaussian_external(gain, delta, t) for t in (-.75,-.25,.25,.75)]
    assert all(a < b for a, b in zip(fringes, fringes[1:]))
    print("Gaussian exterior fringe increases across test correlations:", fringes)
    print("TMSV vs correlated coherent radiation, r=.5, vacuum loss, one-shot EPR test:",
          epr_threshold_success(.5, 1))
