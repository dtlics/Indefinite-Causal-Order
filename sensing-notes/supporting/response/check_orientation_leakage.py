"""Check orientation leakage, the ordered simulation and finite switched risks. Python 3."""

from cmath import exp
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
from math import acos, comb, cos, fsum, pi, sin, sqrt, tan
from random import Random


SIGNS = (-1, 1)
SECTORS = tuple(product(SIGNS, repeat=2))


def close(actual, predicted):
    assert abs(actual - predicted) < 2e-12, (actual, predicted)


def theta(r, u):
    return u * pi / 4 + (pi if r == -1 else 0)


def average(bias, function):
    return sum((1 + r * bias) * function(r, u) / 4 for r, u in SECTORS)


def check_surrogate(m, strength, bias):
    """Every chronological spin Gram entry uses the tested zeroth or first moments."""
    for harmonic in (-1, 0, 1):
        def moment(surrogate):
            def term(r, u):
                local = m + strength * u * (bias * r if surrogate else 1)
                return local * exp(1j * harmonic * theta(r, u))
            return average(bias, term)
        close(moment(False), moment(True))
        # A stronger classical simulator can use two synthetic orientations
        # on the unit circle at the same real first moment as the four ports.
        angle = acos(bias / sqrt(2))
        effective = strength * bias / sqrt(2 - bias**2)
        for z in SIGNS:
            actual = average(bias, lambda r, u: (1 + z * (m + strength * u)) / 2
                             * exp(1j * harmonic * theta(r, u)))
            chord = sum((1 + z * (m + w * effective)) / 4
                        * exp(1j * harmonic * w * angle) for w in SIGNS)
            close(actual, chord)

    # Independently test several representative full spin histories. Each event
    # passes an energy eigenstate through a transverse reflection. Work in the
    # occupation basis directly, allowing different clock grids for bra and ket.
    def evolve(r, u, z, word):
        amplitude = 1
        for port, time in word:
            angle = theta(r, u) if port == "B" else 0
            amplitude *= exp(1j * z * (angle - time))
            z = -z
        return amplitude, z

    for order in ("AB", "BA"):
        def histories(times):
            return [tuple((port, time) for port, time, used in zip(order, times, mask) if used)
                    for mask in product((False, True), repeat=2)]
        for bra, ket in product(histories((0.2, 1.5)), histories((0.07, 1.3))):
            for final_z in (None, 1, -1):
                def history_value(r, u, surrogate):
                    mz = m + strength * u * (bias * r if surrogate else 1)
                    result = 0j
                    for z in SIGNS:
                        b, zb = evolve(r, u, z, bra)
                        k, zk = evolve(r, u, z, ket)
                        if zk == zb and (final_z is None or zk == final_z):
                            result += (1 + z * mz) * b.conjugate() * k / 2
                    return result
                true = average(bias, lambda r, u: history_value(r, u, False))
                simulated = average(bias, lambda r, u: history_value(r, u, True))
                close(true, simulated)


def check_pilot_and_readouts(m, strength, bias):
    """A pilot y is independently correct with probability (1+quality)/2 given r."""
    def fringe(r, u):
        mz = m + strength * u
        return sum((1 + z * mz) * exp(-1j * z * theta(r, u)) / 2 for z in SIGNS)

    close(average(bias, fringe).imag, -bias * strength / sqrt(2))
    for quality in (0, 0.35, 1):
        corrected_mean = 0
        for y in SIGNS:
            py = (1 + y * bias * quality) / 2
            if py == 0:
                continue
            cond_bias = (bias + y * quality) / (1 + y * bias * quality)
            yfringe = average(bias, lambda r, u: (1 + y * r * quality) * fringe(r, u) / 2)
            close(yfringe.imag / py, -cond_bias * strength / sqrt(2))
            corrected_mean += y * yfringe.imag
        close(corrected_mean, -quality * strength / sqrt(2))

    # Controlled A, then B on both routes. A final transverse X on the
    # specimen lets the qubit Y / specimen X product see B X B A.
    def transverse(r, u):
        mz = m + strength * u
        # Read the matrix element <z|B X B A|z> by walking right to left.
        value = 0j
        for z in SIGNS:
            sign = z
            amplitude = 1
            for angle in (0, theta(r, u), 0, theta(r, u)):
                amplitude *= exp(1j * sign * angle)
                sign = -sign
            value += (1 + z * mz) * amplitude / 2
        return value
    close(average(bias, transverse), -1j * strength)


def ordinary_floor(m, strength, expected, chord):
    """Check adjacent integer budgets for the necessary affinity inequality."""
    with localcontext() as ctx:
        ctx.prec = 85
        m, strength = Decimal(m), Decimal(strength)
        bias = Decimal("0.05")
        effective = bias * strength
        if chord:
            effective /= (2 - bias**2).sqrt()
        affinity = sum(((1 + z * m) * (1 + z * (m + u * effective))).sqrt()
                       for u, z in SECTORS) / 4
        limit = Decimal("0.19")
        assert affinity ** (2 * (expected - 1)) > limit
        assert affinity ** (2 * expected) <= limit
        simulator = "chord" if chord else "four-sector"
        print(f"  {simulator} ordered affinity {affinity:.13f}, necessary N >= {expected}")


def binomial_probability(n, p, outcomes):
    return fsum(comb(n, k) * p**k * (1-p)**(n-k) for k in outcomes)


def shared_polarity(strength, n, low, high, expected_alpha, expected_beta):
    """Conditional on a persistent fair r, every Ramsey Y draw has the same bias."""
    accept = [k for k in range(n + 1) if k <= low or k >= high]
    reject = range(low + 1, high)
    alpha = binomial_probability(n, 0.5, accept)
    for r in SIGNS:
        p = (1 - r * strength / sqrt(2)) / 2
        beta = binomial_probability(n, p, reject)
        close(beta, expected_beta)
    close(alpha, expected_alpha)
    print(f"  shared polarity Y: N={n}, alpha={alpha:.10f}, beta={beta:.10f}")


def block_pilot():
    # Nine X-quadrature Ramsey results determine the persistent sign by majority.
    # Sign-corrected Y data accept H1 for >=80 positive reports out of 139.
    pilot_error = binomial_probability(9, (1 + 1 / sqrt(2)) / 2, range(5))
    p = (1 + 0.4 / sqrt(2)) / 2
    alpha = binomial_probability(139, 0.5, range(80, 140))
    reject = range(80)
    beta = ((1 - pilot_error) * binomial_probability(139, p, reject)
            + pilot_error * binomial_probability(139, 1 - p, reject))
    close(alpha, 0.0447261574972)
    assert abs(beta - 0.0499116154) < 5e-11
    print(f"  persisted-sign pilots: 9 X + 139 Y, alpha={alpha:.10f}, beta={beta:.10f}")


def minimax_switched_risk(n, contrast):
    """Exact optimal worst-hypothesis error, including randomization on an LR tie."""
    a, d = contrast.numerator, contrast.denominator
    denominator = (5 * d)**n
    outcomes = []
    for kept in range(n + 1):
        placements = comb(n, kept) * 2**kept
        for positive in range(kept + 1):
            ways = placements * comb(kept, positive)
            p0 = ways * d**n
            p1 = ways * d**(n - kept) * (d + a)**positive * (d - a)**(kept - positive)
            outcomes.append((Fraction(p1, p0), p0, p1))
    assert sum(item[1] for item in outcomes) == sum(item[2] for item in outcomes) == denominator
    false_positive = 0
    false_negative = denominator
    for _, p0, p1 in sorted(outcomes, reverse=True):
        difference = false_negative - false_positive
        if difference <= p0 + p1:
            randomize = Fraction(difference, p0 + p1)
            return (false_positive + p0 * randomize) / denominator
        false_positive += p0
        false_negative -= p1
    raise AssertionError("Likelihood curve failed to cross equal conditional risks")


def first_switched_budget(contrast, known_feasible):
    low, high = 0, known_feasible
    while high - low > 1:
        mid = (low + high) // 2
        if minimax_switched_risk(mid, contrast) <= Fraction(1, 20):
            high = mid
        else:
            low = mid
    before, after = (minimax_switched_risk(n, contrast) for n in (high - 1, high))
    assert after <= Fraction(1, 20) < before
    print(f"  switched minimax N={high}, predecessor risk={float(before):.9f}, "
          f"risk={float(after):.9f}")
    return high


def arbitrary_angles():
    generator = Random(3482)
    m = -.5
    max_error = 5*pi/180
    for example in range(100):
        directions = [(u, theta(r, u) + generator.uniform(-max_error, max_error)
                       if example % 2 else generator.uniform(-pi, pi)) for r, u in SECTORS]
        a = sum(exp(1j*angle) for _, angle in directions)/4
        d = sum(u*exp(1j*angle) for u, angle in directions)/4
        direction = d/abs(d)
        x, y = (a/direction).real, (a/direction).imag
        h = sqrt(1-y*y)
        information = 0.
        for z in SIGNS:
            for strength in [0., .4]:
                moment = sum(exp(1j*angle)*(1+z*(m+strength*u))/8
                             for u, angle in directions)
                simulated = 0j
                for w in SIGNS:
                    probability = (1+z*m)*(1+w*x/h)/4+w*z*strength*abs(d)/(4*h)
                    assert probability >= 0
                    endpoint = direction*(w*h+1j*y)
                    close(abs(endpoint), 1)
                    simulated += probability*endpoint
                    if strength == 0:
                        information += (abs(d)/(4*h))**2/probability
                close(simulated, moment)
        close(information, abs(d)**2/((1-m*m)*(1-abs(a)**2)))
        if example % 2:
            assert max(abs(a), abs(d)) <= sin(max_error)
            derivative = sum(u*sin(2*angle) for u, angle in directions)/4
            assert derivative >= cos(2*max_error)
    ordinary = tan(max_error)**2/(1-m*m)
    switched = .8*.9**2*cos(2*max_error)**2
    assert switched > 61.57*ordinary
    print(f"Five-degree angular tolerance: switched FI >= {switched:.10f}, "
          f"ordinary FI <= {ordinary:.10f}.")


if __name__ == "__main__":
    arbitrary_angles()
    for m, strength, floor, chord_floor, ml_budget in (("-0.5", "0.4", 12451, 24875, 102),
                                                      ("-0.2", "0.6", 7083, 14152, 43)):
        print(f"m={m}, lambda={strength}")
        for bias in (-1, -.2, -.05, 0, .05, .2, 1):
            for lam in (0, float(strength)):
                check_surrogate(float(m), lam, bias)
                check_pilot_and_readouts(float(m), lam, bias)
        ordinary_floor(m, strength, floor, chord=False)
        ordinary_floor(m, strength, chord_floor, chord=True)
        first_switched_budget(Fraction(9, 10) * Fraction(strength), ml_budget)
    shared_polarity(0.4, 160, 67, 93, 0.0477669960283, 0.0487016767319)
    shared_polarity(0.6, 67, 25, 42, 0.0498001142947, 0.0496475992342)
    block_pilot()
    print("Verified moments, chronological histories, longitudinal and transverse endpoints, "
          "polarity pilots, Ramsey contrast, affinity floors and randomized minimax risks.")
