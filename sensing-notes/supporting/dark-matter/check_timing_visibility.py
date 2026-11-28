"""Four-window Gaussian integration and matched operating-point checks."""

from itertools import permutations
from math import prod, sqrt
from cmath import exp as cexp
from random import Random


def determinant(matrix):
    n = len(matrix)
    return sum(
        (-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1, n))
        * prod(matrix[i][p[i]] for i in range(n)) for p in permutations(range(n))
    )


def direct_determinant(s, r, g):
    # Each tuple records the station and time of one integrated force.
    slots = [(0, 0), (1, 1), (0, 1), (1, 0)]
    cov = [[s * (r if a != b else 1) * (g if t != u else 1)
            for b, u in slots] for a, t in slots]
    kernel = [[0.5 if i == j else int((i, j) in [(1, 0), (3, 2)])
               for j in range(4)] for i in range(4)]
    matrix = [[int(i == j) + sum(cov[i][k]*kernel[k][j] for k in range(4))
               for j in range(4)] for i in range(4)]
    return 1/determinant(matrix)


def probabilities(s, r, g):
    c = s*r*g
    h = s*s-c*c
    assert h > 0 and c/h <= 1 + 1e-12
    p = 1/(1+2*(s+c))
    factors = [
        1+s*(1+sign*g)*(1+sign*r)+(s*(1+sign*g))**2*(1-r*r)/4
        for sign in (-1, 1)
    ]
    cross = 1/prod(factors)
    assert abs(cross - direct_determinant(s, r, g)) < 1e-12
    return p, cross, 1/(1+2*s+h+c*c/h)


def simulate(s, r, g, count):
    rng = Random(43117)
    samples_sum = square_sum = 0.0
    for _ in range(count):
        z = [sqrt(s/2)*complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
        a1, b1 = z[0], r*z[0] + sqrt(1-r*r)*z[1]
        a2 = g*a1 + sqrt(1-g*g)*z[2]
        b2 = g*b1 + sqrt(1-g*g)*(r*z[2] + sqrt(1-r*r)*z[3])
        def vacuum(first, second):
            return cexp(-(abs(first)**2 + abs(second)**2)/2 - second.conjugate()*first)
        value = abs(vacuum(a1, b2) + vacuum(b1, a2))**2/4
        samples_sum += value
        square_sum += value*value
    mean = samples_sum/count
    stderr = sqrt((square_sum/count-mean*mean)/(count-1))
    return mean, stderr


def background_test(b, efficiency):
    false_alarm, v, s, c = 0.05, 0.9, 0.36, 0.108
    def stats(energy, cov):
        h = energy*energy-cov*cov
        no_count = 1/(1+2*efficiency*(energy+cov))
        cross = 1/(1+2*efficiency*(energy+cov)+h)
        return no_count, (no_count-v*cross)/2
    p0, d0 = stats(b, 0)
    p1, d1 = stats(s, c)
    randomization = (false_alarm-1+p0)/d0
    assert -1e-12 <= randomization <= 1+1e-12
    assert abs(1-p0+randomization*d0-false_alarm) < 1e-12
    h = s*s-c*c
    lower = 1/(1+2*s+h+c*c/h)
    return 1-p1+randomization*d1, 1-lower*(1-false_alarm*(1+b)**2)


if __name__ == "__main__":
    s, r = 0.36, 0.30
    for g in (0, 0.5, 0.9, 1):
        p, cross, ordinary = probabilities(s, r, g)
        sw = (p+cross)/2
        simulated, se = simulate(s, r, g, 30_000)
        assert abs(simulated - sw) < 5*se
        print(f"g={g:g}, switch hit={1-sw:.8f}, ordinary hit={1-ordinary:.8f}, "
              f"direct Gaussian sample difference={(simulated-sw)/se:.2f} standard errors")
    left, right = 0.0, 0.5
    for _ in range(50):
        mid = (left+right)/2
        p, cross, ordinary = probabilities(s, r, mid)
        if (p+cross)/2 < ordinary:
            right = mid
        else:
            left = mid
    assert abs(right-0.1845399023133) < 1e-11
    p, cross, ordinary = probabilities(s, r, 1)
    v = 0.90
    for false_alarm in (0.01, 0.05):
        miss = p - false_alarm*(p-v*cross)/(1-v)
        assert miss < (1-false_alarm)*ordinary
        print(f"{false_alarm:.0%} false alarms: "
              f"switch={1-miss:.8f}, optimal ordinary={1-(1-false_alarm)*ordinary:.8f}")
    delta = p-ordinary
    threshold = delta*.99/(delta*.99+.01*(p-cross))
    flagged = delta/((p-cross)/2)
    all_lost = (1-ordinary)/(1-(p+cross)/2)
    assert 0.4269 < threshold < 0.4270 and 0.01505 < flagged < 0.01506
    assert 0.9706 < all_lost < 0.971
    print(f"Visibility threshold={threshold:.8f}, coherent fractions with surviving "
          f"target={flagged:.8f} and total loss={all_lost:.8f}")
    for b, efficiency in ((0, 1), (.001, 1), (.005, 1), (.005, .99), (.005, .98)):
        hit, ceiling = background_test(b, efficiency)
        assert hit > ceiling
        print(f"b={b:g}, efficiency={efficiency:g}: "
              f"switch={hit:.8f}, ordinary at most {ceiling:.8f}")
    for b, eff, positive in ((.0085154, 1, True), (.0085155, 1, False),
                             (.005, .9758389, False), (.005, .9758390, True)):
        hit, ceiling = background_test(b, eff)
        assert (hit > ceiling) == positive
