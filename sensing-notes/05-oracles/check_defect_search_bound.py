"""Check finite query bounds for a noisy indexed phase oracle. Standard library only.

The active-to-bypass coherence is c, the inter-index coherence is c**2,
and a marked active index acquires z = exp(i Delta). All noise is fresh.
Run with Python 3. No files are read or produced.
"""

from cmath import exp
from math import asin, ceil, cos, pi, sin, sqrt


def inner(a, b):
    return sum(x.conjugate() * y for x, y in zip(a, b))


def close(x, y, tolerance=2e-10):
    assert abs(x - y) <= tolerance * max(1, abs(x), abs(y)), (x, y)


def gauge(c, z):
    s2 = 1 - c*c
    lam = s2 / (1 - c*c*z.conjugate())
    mu = s2 * (1 - abs(lam)**2)
    gamma = 1 - c*c*z - s2*lam
    return lam, mu, gamma


def environment(index, marked, c, z, lam, size):
    """Return the two pieces of a Stinespring vector. Index 0 is the bypass."""
    good = [0j] * (size + 1)
    failed = [0j] * (size + 1)
    if index == 0:
        good[0] = 1.
    elif index == marked:
        good[0] = z*c
        good[index] = lam * sqrt(1 - c*c)
        failed[index] = sqrt(max(0., (1 - c*c) * (1 - abs(lam)**2)))
    else:
        good[0] = c
        good[index] = sqrt(1 - c*c)
    return good, failed


def check_gauges():
    for c in (0.15, 0.5, 0.79, 0.97):
        for angle in (-2.7, -0.23, 0.14, 1.29, pi):
            z = exp(1j * angle)
            lam, mu, gamma = gauge(c, z)
            cost = c*c * abs(1-z)**2 / (1-c*c)
            close(abs(gamma)**2 / mu, cost)
            assert 0 < mu <= 1 and abs(lam) < 1
            # The analytic optimum also solves a nonnegative square identity
            # throughout the complex contraction disk.
            for radius in (0., 0.42, 0.91):
                for direction in (-1.8, 0., 1.1):
                    trial = radius * exp(1j * direction)
                    numerator = abs(1 - c*c*z - (1-c*c)*trial)**2
                    penalty = cost * (1 - c*c) * (1 - abs(trial)**2)
                    close(numerator - penalty,
                          abs(1 - c*c*z)**2 * abs(trial-lam)**2)

            # Check every Schur matrix entry, including two distinct basis
            # vectors in the same (coherent) bypass subspace.
            sectors = (0, 0, 1, 2, 3)
            for gauge_value in (lam, 1, 0.37j):
                env = [environment(i, 2, c, z, gauge_value, 3) for i in sectors]
                for i, (g, f) in zip(sectors, env):
                    for j, (other, flag) in zip(sectors, env):
                        attenuation = 1 if i == j else c if 0 in (i, j) else c*c
                        phase_i = z if i == 2 else 1
                        phase_j = z if j == 2 else 1
                        close(inner(other, g) + inner(flag, f),
                              phase_i * phase_j.conjugate() * attenuation)
            common, _ = environment(2, None, c, z, 1, 3)
            marked, _ = environment(2, 2, c, z, 1, 3)
            gap = [v - w for v, w in zip(marked, common)]
            close(inner(gap, gap), (c * abs(1-z))**2)


def check_terminal():
    for u, v in ((0.95, 0.1), (2/3, 1/3), (0.8, 0.79), (1, 0.2), (0.9, 0)):
        optimum = (1 - sqrt(u*v)) / (1 - v)
        best = (sqrt(u) - sqrt(v))**2 / (1-v)
        for t in (0., 0.4, optimum, 0.99, 1.2, 2.7):
            raw = (sqrt(u) - t*sqrt(v))**2 - (1-t)**2
            close(best - raw, (1-v)*(t-optimum)**2)
            attainable = max(0., sqrt(u) - t*sqrt(v))**2 - (1-t)**2
            assert attainable <= best + 1e-13
            if t == optimum:
                close(attainable, best)


def interferometer(states, step):
    """Fixed joint register unitaries, including phases controlled by a stored label."""
    size = len(states)
    phases = [exp(0.17j * (j + 1)**2 * (step + 1)) for j in range(size)]
    return [[sum(exp(2j*pi*k*j/size) * phases[j] * states[j][e]
                 for j in range(size)) / sqrt(size)
             for e in range(len(states[0]))] for k in range(size)]


def use(states, sectors, mark, c, z, lam):
    result = []
    for row, idx in zip(states, sectors):
        good, _ = environment(idx, mark, c, z, lam, max(sectors))
        result.append([x * y for x in row for y in good])
    return result


def distance_squared(ref, marked, weight=1.):
    return sum(abs(x - weight*y)**2 for p, q in zip(ref, marked) for x, y in zip(p, q))


def check_circuit():
    # Four steps; repeated labels act on orthogonal memory states and are
    # retained coherently by the oracle. Interleaved register unitaries can
    # move population between bypass and active sectors.
    sectors = (0, 1, 2, 0, 1, 2)
    c, z = 0.62, exp(0.91j)
    lam, mu, gamma = gauge(c, z)
    cost = abs(gamma)**2 / mu
    weight = (1 - sqrt(0.95 * 0.1)) / 0.9
    ref = [[exp(0.21j*i) / sqrt(len(sectors))] for i in range(len(sectors))]
    good = {h: ref for h in (1, 2)}
    common = dict(good)
    for step in range(1, 5):
        ref = interferometer(ref, step)
        ref_next = use(ref, sectors, None, c, z, 1)
        for h in good:
            good_before = interferometer(good[h], step)
            good[h] = use(good_before, sectors, h, c, z, lam)
            population = sum(inner(row, row).real for row, idx in zip(ref, sectors) if idx == h)
            increment = (distance_squared(ref_next, good[h], weight)
                         - distance_squared(ref, good_before, weight))
            assert increment <= cost * population + 1e-11
            aligned = interferometer(common[h], step)
            common[h] = use(aligned, sectors, h, c, z, 1)
        total = sum(distance_squared(ref_next, branch) for branch in common.values())
        assert sqrt(total) <= step * c * abs(1-z) + 1e-11
        ref = ref_next


def budgets(size, c, angle, false_positive, power):
    u, v = 1 - false_positive, 1 - power
    chord = 2 * abs(sin(angle / 2))
    weighted = (sqrt(u) - sqrt(v))**2 / (1-v)
    # The common-environment gauge leaves both purifications normalized.
    # Either decision outcome can therefore be used in the fidelity bound.
    pure_distance = 2*(1 - sqrt(u*v) - sqrt((1-u)*(1-v)))
    noisy = size * weighted * (1-c*c) / (c*c*chord**2)
    hybrid = sqrt(size * pure_distance) / (c*chord)
    return ceil(noisy), ceil(hybrid)


def grover_probability(size, angle, steps):
    """Check a direct matched phase iteration on marked/unmarked amplitudes."""
    z = exp(1j * angle)
    seed = (1 / sqrt(size), sqrt(1 - 1 / size))
    # D_z=I+(z-1)|seed><seed|, O_z=diag(z,1). Remove the common phase.
    rotation = [[((i == j) + (z-1) * seed[i]*seed[j]) * (z if j == 0 else 1) / z
                 for j in range(2)] for i in range(2)]
    omega = 2 * asin(abs(sin(angle / 2)) / sqrt(size))
    close(cos(omega), 1 - 2 * sin(angle / 2)**2 / size)
    close(rotation[0][0] * rotation[1][1] - rotation[0][1] * rotation[1][0], 1)
    close(rotation[0][0] + rotation[1][1], 2*cos(omega))
    state = seed
    for k in range(steps + 1):
        close(state[1], seed[1] * cos((k + 0.5) * omega) / cos(omega / 2))
        close(inner(state, state), 1)
        if k < steps:
            state = tuple(sum(row[j]*state[j] for j in range(2)) for row in rotation)
    return abs(state[0])**2


def check_distillation():
    for size in (2, 3, 7, 16, 127, 1024):
        for angle in (-2.7, -0.23, 0., 0.14, 1.29, pi):
            grover_probability(size, angle, 51)
    size, k, epsilon, c = 1024, 25, 0.003, 0.5
    ideal = grover_probability(size, pi, k)
    close(ideal, sin((2*k+1) * asin(1 / sqrt(size)))**2)
    # At most k half-diamond errors accumulate. Classify the measured address:
    # average chance baseline in the null is 1/M for any reported address.
    power = ideal - k*epsilon
    weighted, hybrid = budgets(size, c, pi, 1 / size, power)
    calls_per_gate = ceil(max(weighted, hybrid) / k)
    assert weighted == 437 and calls_per_gate == 18
    print(f"Distillation: ideal p={ideal:.9f}, certified power={power:.9f},"
          f" raw calls >= {weighted}, calls per simulated gate >= {calls_per_gate}")


if __name__ == "__main__":
    check_gauges()
    check_terminal()
    check_circuit()
    check_distillation()
    strengths = (0.99, 0.9, 0.5, 0.1)
    cases = (
        (pi, (3, 29, 370, 12210), (16, 18, 32, 157)),
        (0.2, (252, 2903, 37121, 1224979), (159, 175, 314, 1570)),
    )
    for phase, expected_noisy, expected_hybrid in cases:
        for c, n, h in zip(strengths, expected_noisy, expected_hybrid):
            result = budgets(1024, c, phase, 0.05, 0.9)
            assert result == (n, h)
            print(f"Delta={phase:.6f} c={c:.2f}  weighted={n}  hybrid={h}  combined={max(result)}")
    print("Environment reconstructions, complex optimum, terminal weight and query counts verified.")
