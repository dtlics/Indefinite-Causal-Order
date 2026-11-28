"""Finite chirp decisions, equal-photon accounting, and masked-receiver bounds."""

from decimal import Decimal, ROUND_CEILING, getcontext
from itertools import product
from math import comb, cos, isclose, pi


getcontext().prec = 55
Q = Decimal


def sine(x):
    term = total = x
    k = 0
    while True:
        k += 1
        term *= -x * x / ((2 * k) * (2 * k + 1))
        updated = total + term
        if updated == total:
            return total
        total = updated


def angle_for_eighty_percent():
    # asin(3/5) = atan(3/4). The alternating terms decrease geometrically.
    x = Q(3) / 4
    power = total = x
    k = 0
    while True:
        k += 1
        power *= -x * x
        updated = total + power / (2 * k + 1)
        if updated == total:
            return total
        total = updated


def direct_majority(n, p):
    """Evaluate the binomial probability of a strict majority in odd n."""
    assert n % 2 == 1
    k = (n + 1) // 2
    term = Q(comb(n, k)) * p**k * (1 - p)**(n - k)
    total = term
    while k < n:
        term *= (n - k) * p / ((k + 1) * (1 - p))
        k += 1
        total += term
    return total


def first_majority(bias, threshold=Q('0.8')):
    """Use the exact binomial recurrence, then check both adjacent odd sizes."""
    p = (1 + bias) / 2
    pq = p * (1 - p)
    k = 0
    probability = p
    increment = pq * bias
    while probability < threshold:
        probability += increment
        increment *= 2 * (2 * k + 3) * pq / (k + 2)
        k += 1
    n = 2 * k + 1
    direct = direct_majority(n, p)
    assert abs(direct - probability) < Q('1e-45')
    assert direct >= threshold
    if n > 1:
        assert direct_majority(n - 2, p) < threshold
    return n, direct


def fair_majority(n, bias):
    p = (1 + bias) / 2
    if n % 2:
        return direct_majority(n, p)
    mass = [Q(comb(n, k)) * p**k * (1 - p)**(n-k)
            for k in range(n//2, n + 1)]
    probability = mass[0] / 2 + sum(mass[1:])
    assert abs(probability - direct_majority(n-1, p)) < Q('1e-45')
    return probability


def phase_cycle_check():
    # Full fringe from four independent binary endpoint observations after
    # averaging three classical analyzer settings. This also tests its sign.
    y = (0.8, -0.4, 1.11, 0.32)
    psi = -0.77
    axes = [k * pi / 2 for k in range(4)]
    total = 0.
    for first, third, shared in product(axes, repeat=3):
        phases = (first, first + shared, third, third + shared + psi)
        value = 1.
        for endpoint, analyzer in zip(y, phases):
            value *= cos(endpoint - analyzer)
        total += value
    expected = cos(y[3] - y[2] - y[1] + y[0] - psi) / 8
    assert isclose(total / 64, expected, abs_tol=1e-14)


def max_delay_kernel():
    # The nonzero stationary point of u^2/(exp(2u)-1) lies in (1/2,1).
    lo, hi = Q('0.5'), Q(1)
    for _ in range(150):
        u = (lo + hi) / 2
        if 1 - u > (-2 * u).exp():
            lo = u
        else:
            hi = u
    u = (lo + hi) / 2
    return u, u * u / ((2 * u).exp() - 1)


def ramp_pair_bound(age, curvature, diffusion, d, centered):
    """Optimize the exact phase integral over both placement and lag."""
    # An interval at one end of the replay maximizes the absolute integral,
    # giving curvature*lag*(span-lag)/2. Log of the information kernel is
    # strictly concave, using sinh(D*lag) >= D*lag in its second derivative.
    span = age if centered else 2 * age
    lo, hi = Q(0), age
    for _ in range(150):
        lag = (lo + hi) / 2
        slope = 1/lag - 1/(span - lag) - diffusion/(1 - (-2*diffusion*lag).exp())
        if slope > 0:
            lo = lag
        else:
            hi = lag
    lag = (lo + hi) / 2
    phase = curvature * lag * (span - lag) / 2
    kernel = phase**2 / ((2 * diffusion * lag).exp() - 1)
    return lag, kernel, ceil(d * angle_for_eighty_percent()**2 / (4 * kernel))


def ceil(x):
    return int(x.to_integral_value(rounding=ROUND_CEILING))


def lower_bounds(d, diffusion, qmax, integral_q_squared, h_star):
    angle_squared = angle_for_eighty_percent()**2
    time = d * diffusion * angle_squared / (2 * qmax**2)
    replays = ceil(d * diffusion * angle_squared / (2 * integral_q_squared))
    pairs = ceil(d * angle_squared * diffusion**2 / (4 * qmax**2 * h_star))
    return time, replays, pairs


def print_votes(name, bias, pairs_per_block):
    n, probability = first_majority(bias)
    print(f'{name}: bias {bias:.10f}; {n} blocks; success {probability:.10f}; '
          f'{n * pairs_per_block} pairs; {2 * n * pairs_per_block} encounters')
    return n


def main():
    d, diffusion, tau = 512, Q(1), Q('0.5')
    visibility = Q('0.9')
    kappa = 1 / (3 * tau**2)
    age = 3 * tau
    phase_cycle_check()

    # Two different carriers give the same modulation response. For a
    # centered ramp integrate omega(s)=carrier+sign*kappa*(s-age/2).
    delta = 2 * kappa * tau**2
    for carrier, sign in product([Q('-2.8'), Q('1.13')], [-1, 1]):
        phases = [carrier * u + sign * kappa * (u*u - age*u) / 2
                  for u in [Q(0), tau, 2*tau, 3*tau]]
        contrast = phases[3] - phases[2] - phases[1] + phases[0]
        assert abs(contrast - sign * delta) < Q('1e-50')

    brownian = (-2 * diffusion * tau).exp()
    signal = brownian * sine(delta)
    print('Four-point chirp on a 1.5-unit replay:')
    ns = print_votes('  two masked switched intervals', visibility**2 * signal, 2)
    no = print_votes('  four released coherent endpoints', visibility**4 * signal, 4)
    nc = print_votes('  four released phase-cycled endpoints', visibility**4 * signal / 8, 4)
    print(f'  switched charged exposure {ns * 2 * tau}; elapsed replay span {ns * age}; '
          f'released coherent/classical spans {no*age}/{nc*age} before preparation/read time')
    print('  common budget of 248 one-photon encounters (fair ties):')
    for name, dose, bias in [('masked switch', 4, visibility**2 * signal),
                             ('released coherent', 8, visibility**4 * signal),
                             ('released phase-cycled', 8, visibility**4 * signal / 8)]:
        n = 248 // dose
        assert n * dose == 248
        print(f'    {name}: {n} blocks; success {fair_majority(n, bias):.10f}')

    u_star, h_star = max_delay_kernel()
    assert abs(u_star - Q('.79681213002')) < Q('1e-11')
    assert abs(h_star - Q('.16190255947')) < Q('1e-11')
    qmax = kappa * age / 2
    # Simpson is exact for q(s)^2, a quadratic on the replay interval.
    q_squared_integral = age * (qmax**2 + 4*Q(0) + qmax**2) / 6
    assert abs(q_squared_integral - 9*kappa**2*tau**3/4) < Q('1e-50')
    time, replays, pairs = lower_bounds(d, diffusion, qmax, q_squared_integral, h_star)
    assert (replays, pairs) == (213, 328)
    print(f'  masked ordinary lower bounds: T >= {time:.8f}; replays >= {replays}; '
          f'pairs >= {pairs} (encounters >= {2*pairs})')
    lag, kernel, exact_pairs = ramp_pair_bound(age, kappa, diffusion, d, centered=True)
    assert exact_pairs == 747
    print(f'  ramp-specific bound: lag {lag:.9f}, kernel {kernel:.12f}, '
          f'pairs >= {exact_pairs} (encounters >= {2*exact_pairs})')

    print('Single interval with known carrier, D=kappa=1, t=1:')
    single_bias = visibility * (-diffusion).exp() * sine(Q('0.5'))
    print_votes('  masked switched interval', single_bias, 1)
    time, replays, pairs = lower_bounds(d, diffusion, Q(1), Q(1)/3, h_star)
    assert (replays, pairs) == (319, 328)
    print(f'  masked ordinary lower bounds: T >= {time:.8f}; replays >= {replays}; '
          f'pairs >= {pairs} (encounters >= {2*pairs})')
    lag, kernel, exact_pairs = ramp_pair_bound(Q(1), Q(1), diffusion, d, centered=False)
    assert exact_pairs == 634
    print(f'  ramp-specific bound: lag {lag:.9f}, kernel {kernel:.12f}, '
          f'pairs >= {exact_pairs} (encounters >= {2*exact_pairs})')


if __name__ == '__main__':
    main()
