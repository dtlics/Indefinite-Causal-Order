"""Check affine and wave-perturbed time-delay comparisons using the standard library."""

from cmath import exp
from math import isclose, pi, sin, sqrt


def compose(later, earlier):
    """Arrival-time maps (s,b) act as t -> s*t+b. Composition is outer after inner."""
    s, b = later
    u, c = earlier
    return s * u, s * c + b


def sequence(*operations):
    result = 1., 0.
    for operation in operations:
        result = compose(operation, result)
    return result


def near(x, y, tol=1e-11):
    assert isclose(x, y, rel_tol=tol, abs_tol=tol), (x, y)


def check_affine():
    t = lambda b: (1., b)
    scale = lambda s: (s, 0.)
    for sa, sb in ((1.03, .97), (.993, 1.009), (1., 1.01)):
        ba, bb = 4., 7.
        a, b = (sa, ba), (sb, bb)
        forward, reverse = sequence(a,b), sequence(b,a)
        delay = forward[1] - reverse[1]
        near(forward[0], reverse[0])
        near(delay, (sb-1)*ba - (sa-1)*bb)
        long = sequence(a, t(ba+bb), b)
        short = sequence(t(bb), a, b, t(ba))
        near(long[1] - short[1] - delay, -(sa-1)*(sb-1)*bb)
        # Three calibrated dilations reproduce the other order with unknown offsets.
        reshaped = sequence(scale(sb), a, scale(1/(sa*sb)), b, scale(sa))
        for actual, expected in zip(reshaped, reverse):
            near(actual, expected)
    # Physical example computed with the small rates, avoiding near-equal offsets.
    ba, bb, ua, ub = 40e-9, 30e-9, 2e-8, -1e-8
    delta = ub*ba - ua*bb
    correction = -ua*ub*bb
    omega = 2*pi*299792458 / 1064e-9
    uncertainty = 1/(omega*sqrt(10_000))
    print(f"Affine example: delay {delta:.3g} s; fixed-order correction {correction:.3g} s; "
          f"10,000-photon local timing RMS {uncertainty:.6g} s.")
    print(f"Nominal latencies {(ba+bb)*1e9:.0f} ns and {2*(ba+bb)*1e9:.0f} ns.")


def check_phase_records():
    # The operators below act on emission histories and use retarded-time maps.
    p = lambda t: sin(2.3*t) + .4*t + .02*t*t
    ha = lambda t: .07*sin(1.7*t)
    hb = lambda t: .02*t
    ra = lambda t: .98*t - .9
    rb = lambda t: 1.03*t - .4
    ya = lambda t: p(ra(t)) - p(t) + ha(t)
    yb = lambda t: p(rb(t)) - p(t) + hb(t)
    for t in (-.3, 0., .61, 3., 5.5):
        raw = ya(t) - ya(rb(t)) - yb(t) + yb(ra(t))
        commutator = p(rb(ra(t))) - p(ra(rb(t)))
        signal = ha(t) - ha(rb(t)) - hb(t) + hb(ra(t))
        near(raw, commutator + signal)
    print("Synthetic phase-record identity verified on a nonlinear noisy carrier and two additive signals.")


def check_wave_response():
    # Finite difference of full forward ray arrival times, including shifted
    # sampling of the second arm, independent of the frequency-domain derivation.
    ba, bb, omega = 1.3, .7, .81
    a, b = .05 + .21j, -.17 + .02j
    h = lambda coefficient, t: (coefficient * exp(1j*omega*t)).real
    for t in (-1., 0., .2, 1.4):
        def time_difference(eps):
            first_a = t + ba + eps*h(a,t)
            first_b = t + bb + eps*h(b,t)
            return (first_a + bb + eps*h(b,first_a)) - (first_b + ba + eps*h(a,first_b))
        step = 1e-4
        derivative = (time_difference(step)-time_difference(-step))/(2*step)
        expected = ((exp(1j*omega*ba)-1)*b - (exp(1j*omega*bb)-1)*a)*exp(1j*omega*t)
        near(derivative, expected.real, tol=2e-10)
    relative_response = 2*abs(sin(pi*1e-3*8.33))
    print(f"Two equal 8.33 s delays, 1 mHz timing perturbation: amplitude factor {relative_response:.7f}.")


if __name__ == "__main__":
    check_affine()
    check_phase_records()
    check_wave_response()
