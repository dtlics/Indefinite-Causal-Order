"""Thermal reciprocal one- and two-port experiments. Uses NumPy."""

from functools import lru_cache
from math import comb, sqrt

import numpy as np


@lru_cache(maxsize=None)
def counts(n, power, bath, stop):
    """Fock output distribution through pure loss followed by a cold amplifier."""
    emission = ((power - 1) * (bath + 1) if power >= 1 else (1 - power) * bath)
    amp = 1 + emission
    loss = power / amp
    thermal_fraction = emission / amp
    result = np.zeros(stop + 1)
    for r in range(min(n, stop) + 1):
        survive = comb(n, r) * loss**r * (1 - loss)**(n - r)
        pmf = survive / amp**(r + 1)
        result[r] += pmf
        for k in range(r + 1, stop + 1):
            pmf *= thermal_fraction * k / (k - r)
            result[k] += pmf
    return result


def same(n, gain, bath, visits, stop=120):
    gain_record = counts(n, gain**visits, bath, stop)
    loss_record = counts(n, gain**(-visits), bath, stop)
    return .5 * np.maximum(gain_record, loss_record).sum()


def mixed(n, first, second, first_stop=40, final_stop=100):
    """Two priors of weight 1/2. Given first occupation, all remaining photons go in last port."""
    results = []
    g1, b1 = first
    g2, b2 = second
    for q in range(n + 1):
        pa = counts(q, g1, b1, first_stop)
        pb = counts(q, 1 / g1, b1, first_stop)
        score = 0.
        total_prob = 0.
        for k in range(first_stop + 1):
            population = n - q + k
            path_a = pa[k] * counts(population, 1 / g2, b2, final_stop)
            path_b = pb[k] * counts(population, g2, b2, final_stop)
            score += .5 * np.maximum(path_a, path_b).sum()
            total_prob += .5 * (path_a.sum() + path_b.sum())
        results.append((score, max(0., 1 - total_prob)))
    return np.array(results)


def kraus(loss_count, gain_count, power, bath, dimension):
    emission = ((power - 1) * (bath + 1) if power >= 1 else (1 - power) * bath)
    amp = 1 + emission
    eta = power / amp
    matrix = np.zeros((dimension, dimension))
    for n in range(loss_count, dimension):
        m = n - loss_count + gain_count
        if m >= dimension:
            continue
        weight = comb(n, loss_count) * comb(m, gain_count)
        weight *= (1 - eta)**loss_count * (eta / amp)**(n - loss_count)
        weight *= (1 - 1 / amp)**gain_count / amp
        matrix[m, n] = sqrt(weight)
    return matrix


def check_instruments():
    rng = np.random.default_rng(36146)
    dimension = 9
    data = rng.normal(size=(dimension, 2)) + 1j * rng.normal(size=(dimension, 2))
    data /= np.linalg.norm(data)
    gain0, bath0, gain1, bath1 = 1.14, .37, 1.26, 1.5
    for ell0, r0 in [(0, 0), (0, 1), (1, 2), (2, 0)]:
        for ell1, r1 in [(0, 0), (1, 0), (0, 2), (2, 1)]:
            a = [kraus(ell0, r0, p, bath0, dimension) for p in [1 / gain0, gain0]]
            b = [kraus(ell1, r1, p, bath1, dimension) for p in [1 / gain1, gain1]]
            # The fixed signal cutoff does not affect comparison of matched Kraus amplitudes.
            odds0 = (bath0 / (1 + bath0))**(ell0 - r0) / gain0
            odds1 = (bath1 / (1 + bath1))**(ell1 - r1) / gain1
            np.testing.assert_allclose(a[1], sqrt(odds0) * a[0], atol=1e-13)
            np.testing.assert_allclose(b[1], sqrt(odds1) * b[0], atol=1e-13)
            joint = []
            for i in range(2):
                ab, ba = b[1-i] @ a[i] @ data, a[i] @ b[1-i] @ data
                joint.append(np.stack([sqrt(.3) * ab, 1j * sqrt(.7) * ba]))
            np.testing.assert_allclose(joint[1], sqrt(odds0 / odds1) * joint[0], atol=1e-13)
    for n in range(5):
        a = counts(n, gain0, bath0, 30)
        l = counts(n, 1 / gain0, bath0, 30)
        np.testing.assert_allclose(a, l * (bath0 / (1 + bath0))**(n - np.arange(31)) / gain0,
                                   rtol=2e-12, atol=1e-16)


def check_generator():
    b = 1.7
    q = b / (1 + b)
    f = np.maximum(.58 - .42 * np.exp(-.28) * q**(6. - np.arange(50)), 0.)
    def curvature(y, n):
        return b * (y[n+1] - y[n]) + (b+1) * (y[n-1] - y[n])

    def generator(y, n):
        down = (b+1) * n * (y[n-1] - y[n]) if n else 0.
        return b * (n+1) * (y[n+1] - y[n]) + down

    lf = np.array([generator(f, n) for n in range(49)])
    bf = np.r_[0., [curvature(f, n) for n in range(1, 49)]]
    assert bf.min() > -1e-12
    for n in range(1, 48):
        dual = b * (n+2) * (bf[n+1] - bf[n]) + (b+1) * (n-1) * (bf[n-1] - bf[n]) - bf[n]
        np.testing.assert_allclose(curvature(lf, n), dual, atol=1e-12)


def check_examples():
    expected_same = [.593671835918, .647847840534, .761247004647]
    expected_mixed = [.558019077473, .629341716482, .754091489572]
    for n, same_ref, mixed_ref in zip([0, 1, 5], expected_same, expected_mixed):
        full = same(n, 1.14, 1., 2)
        allocation = mixed(n, (1.14, 1.), (1.14, 1.))
        np.testing.assert_allclose(full, same_ref, atol=1e-11, rtol=0)
        np.testing.assert_allclose(allocation[:, 0].max(), mixed_ref, atol=1e-11, rtol=0)
        assert allocation[:, 1].max() < 1e-10
        print(f'N={n} optimum same={full:.10f}, mixed={allocation[:,0].max():.10f}')

    hot, cool = (1.14, 18.), (1.14, .01)
    for first, second, expected in [(hot, cool, [.733454070, .726545133, .720426325]),
                                     (cool, hot, [.572214941, .624530305, .670335621])]:
        allocation = mixed(2, first, second, first_stop=105, final_stop=215)
        np.testing.assert_allclose(allocation[:, 0], expected, atol=1e-9, rtol=0)
        # Omitted prior-weighted tail can change the success by no more than its mass.
        assert allocation[:, 1].max() < 2e-12
        print(f'First bath {first[1]}: success by initial load {allocation[:,0]}')
    strength = 1e-5
    for v in [.33, 1., 2.3]:
        bath = v / strength
        lose_mean = -bath * np.expm1(-strength)
        gain_mean = (1 + bath) * np.expm1(strength)
        threshold = int(np.floor(v)) + 1
        slope = threshold * v**(threshold - 1) / (1 + v)**threshold
        distance = (gain_mean / (1 + gain_mean))**threshold - (lose_mean / (1 + lose_mean))**threshold
        np.testing.assert_allclose(distance / strength, slope, rtol=2e-5)


if __name__ == '__main__':
    check_instruments()
    check_generator()
    check_examples()
    print('Shift-Kraus identities, coherent-order vectors, generator intertwining and finite comparisons passed.')
