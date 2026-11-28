"""Number-resolved checks for two illuminated diattenuators. Standard library."""

from math import asin, ceil, comb, cos, factorial, pi, sin, sqrt


def rotated_count_probability(n, initial, final, angle):
    """Expand rotated two-mode creation operators in the normalized Fock basis."""
    c, s = cos(angle / 2), sin(angle / 2)
    amplitude = 0.0
    for kept in range(max(0, final - (n - initial)), min(final, initial) + 1):
        converted = final - kept
        amplitude += (comb(initial, kept) * comb(n - initial, converted)
                      * c ** (kept + n - initial - converted)
                      * s ** (initial - kept) * (-s) ** converted)
    norm = factorial(final) * factorial(n - final) / (factorial(initial) * factorial(n - initial))
    return amplitude ** 2 * norm


def ideal_counts(n, angle):
    # Marginal A is uniform. Singlet anticorrelates B along A; either film can flip signs.
    return [[sum(rotated_count_probability(n, a, b, angle)
                 for a in (k, n - k) for b in (l, n - l)) / (4 * (n + 1))
             for l in range(n + 1)] for k in range(n + 1)]


def absorption_kernel(n, k, good, poor):
    """Output count given k input photons in the bright eigenpolarization."""
    out = [0.0] * (n + 1)
    for h in range(k + 1):
        for v in range(n - k + 1):
            out[h + v] += (comb(k, h) * good ** h * (1 - good) ** (k - h)
                           * comb(n - k, v) * poor ** v * (1 - poor) ** (n - k - v))
    return out


def partial_counts(angle, good, poor):
    ideal = ideal_counts(2, angle)
    kernels = [absorption_kernel(2, k, good, poor) for k in range(3)]
    return [[sum(ideal[k][l] * kernels[k][a] * kernels[l][b]
                 for k in range(3) for l in range(3))
             for b in range(3)] for a in range(3)]


def check_spins():
    for angle in (0.004, 0.137, pi / 6, 0.9, pi / 2):
        for j in range(1, 7):
            counts = ideal_counts(2 * j, angle)
            assert abs(sum(map(sum, counts)) - 1) < 2e-13
            p = sum(val for k, row in enumerate(counts) for l, val in enumerate(row) if (k + l) % 2)
            formula = (1 - sin((2 * j + 1) * angle) / ((2 * j + 1) * sin(angle))) / 2
            assert abs(p - formula) < 2e-13
            if j == 1:
                assert abs(p - 2 * sin(angle) ** 2 / 3) < 1e-14
            if j == 3 and angle == pi / 6:
                p_all = sum(val for k, row in enumerate(counts) for l, val in enumerate(row)
                            if abs(k - j) != abs(l - j))
                assert abs(p_all - 2333 / 3584) < 1e-13
        j = ceil((pi / angle - 1) / 2)
        assert sin((2*j + 1) * angle) <= 1e-12
    print('Ideal spin-1: angle 30 degrees, flag=1/6, dose=2; spin-3 full count flag=2333/3584.')


def check_partial():
    good, poor, t = .95 ** 2, .05 ** 2, 1/8
    u = absorption_kernel(2, 1, good, poor)
    v = [(x + y) / 2 for x, y in zip(absorption_kernel(2, 2, good, poor),
                                       absorption_kernel(2, 0, good, poor))]
    f = 0.0
    for x in (0.0, t, .25, 1.0):
        exact = partial_counts(asin(sqrt(x)), good, poor)
        for k, row in enumerate(exact):
            for l, observed in enumerate(row):
                slope = -(u[k] - v[k]) * (u[l] - v[l]) / 3
                value = (u[k] * u[l] + 2 * v[k] * v[l]) / 3 + x * slope
                assert abs(observed - value) < 1e-14
                if x == t:
                    f += slope ** 2 / value
    average_survival = (good + poor) / 2
    dose, switch_dose = 4 * (1 - average_survival), 1 - average_survival ** 2
    b = .45
    switch_f = b ** 4 / t + b ** 8 / (.5 ** 4 + b ** 4 * (1 - t))
    matched = f * switch_dose / dose
    assert abs(matched - .44559256867102154) < 1e-12
    print(f'Partial films: FI={f:.9f}, dose={dose:.9f}, matched FI={matched:.9f}, switch FI={switch_f:.9f}.')


def check_imperfect_counts():
    e = .9
    values = []
    for t in (0, .25):
        counts = partial_counts(asin(sqrt(t)), e, 0)
        values.append(sum(p for k, row in enumerate(counts) for l, p in enumerate(row) if (k+l) % 2))
    assert abs(values[0] - .1692) < 1e-14
    assert abs((values[1] - values[0]) - (2/3) * e ** 4 * .25) < 1e-14
    for t in (.002, .25, 1):
        p = (1 + sqrt(1-t)) / 2
        both = p * (1-p) / 2
        assert abs(both - t/8) < 1e-15
        assert abs(both / (5/4) - t/10) < 1e-15
    print(f'90% independent detection: ideal-film XOR null={values[0]:.6f}, alternative at t=1/4={values[1]:.6f}.')


if __name__ == '__main__':
    check_spins()
    check_partial()
    check_imperfect_counts()
