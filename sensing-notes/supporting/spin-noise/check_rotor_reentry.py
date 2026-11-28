"""Check definite-order reread controls for the rotational-linewidth example.

Run with Python 3 and no third-party packages. Each packet, including an idle
one, pays the capture time. The reread comparisons below allow a coherent
return through a held contact, at zero extra delay. The baseline conclusive
ordinary tester has click probability (9/16) q^2 t. Its independent causal
normalization proof is in ../../02-open-systems/check_rotational_linewidth.py.
"""

from itertools import product
from math import asin, exp, isclose, log, sin, sqrt


def close(actual, expected):
    assert isclose(actual, expected, abs_tol=2e-12, rel_tol=2e-12), (
        actual, expected
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def unitary(q, axis, sign):
    """Quaternion (scalar, vector) represents scalar I - i vector . sigma."""
    return sqrt(1 - q), tuple(sign * sqrt(q) * a for a in axis)


def multiply(left, right):
    a, u = left
    b, v = right
    w = cross(u, v)
    return a * b - dot(u, v), tuple(a * y + b * x + z
                                    for x, y, z in zip(u, v, w))


def measured_aba(q, cosine, h):
    """Enumerate the unitaries in a coherent early-A/B/late-A experiment."""
    n = (0.0, 0.0, 1.0)
    m = (sqrt(1 - cosine**2), 0.0, cosine)
    bins = [0.0] * 4  # return +, return -, changed +, changed -
    for early, late, middle in product((-1, 1), repeat=3):
        weight = (1 + h * early * late) / 8
        bs = unitary(q, m, middle)
        a, u = multiply(bs, unitary(q, n, early))
        b, v = multiply(unitary(q, n, late), bs)
        for i, port in enumerate((1, -1)):
            bins[i] += weight * (a + port * b)**2 / 4
            difference = tuple(x + port * y for x, y in zip(u, v))
            bins[2 + i] += weight * dot(difference, difference) / 4
    return bins


def aba_law(q, t, h):
    p = 1 - q
    return (p*p + q*q*(1 + h)*(1 - t)/2, q*q*(1 - h)*(1 - t)/2,
            p*q*(3 + h)/2 + q*q*(1 - h)*t/2,
            p*q*(1 - h)/2 + q*q*(1 + h)*t/2)


def bell_change_after_two(q, h):
    axis = (0.0, 1.0, 0.0)
    total = 0.0
    for s, r in product((-1, 1), repeat=2):
        weight = (1 + h*s*r) / 4
        _, v = multiply(unitary(q, axis, r), unitary(q, axis, s))
        total += weight * dot(v, v)
    return total


def log_line_rate(click_coefficient, lag):
    """Gamma F_Gamma per time = F_logGamma/(Gamma*tau), at fixed tau."""
    z = exp(-lag)
    probability = click_coefficient * 2*(1 - z)/3
    derivative = click_coefficient * 2*lag*z/3
    return derivative**2 / (probability * (1 - probability) * lag)


def switch_rate(q, lag, visibility):
    """Schur complement for the three returned/changed bins, fitting q."""
    p, z = 1 - q, exp(-lag)
    t, dt = 2*(1 - z)/3, 2*lag*z/3
    flip = (1 - visibility)/2

    def mix(a, b, c):
        return (a, (1 - flip)*b + flip*c, flip*b + (1 - flip)*c)

    probabilities = mix(p*p + q*q*(1 - t), 2*p*q, q*q*t)
    rate_derivative = mix(-q*q*dt, 0, q*q*dt)
    q_derivative = mix(-2*p + 2*q*(1 - t), 2 - 4*q, 2*q*t)

    def inner(v, w):
        return sum(a*b/c for a, b, c in zip(v, w, probabilities))

    return (inner(rate_derivative, rate_derivative)
            - inner(rate_derivative, q_derivative)**2
            / inner(q_derivative, q_derivative)) / lag


def main():
    for q, c, h in product((0.0, .25, .55, 1.0),
                           (-1.0, -.6, 0.0, .8, 1.0),
                           (-1.0, 0.0, .37, 1.0)):
        bins = measured_aba(q, c, h)
        for actual, expected in zip(bins, aba_law(q, 1 - c*c, h)):
            close(actual, expected)
        close(sum(bins), 1.0)
        close(bell_change_after_two(q, h), 2*q*(1 - q)*(1 + h))

    q, z = .25, .9
    lag = -log(z)
    r1 = log_line_rate(9*q*q/16, lag)
    q2 = bell_change_after_two(q, 1.0)
    r2 = log_line_rate(9*q2*q2/16, lag)
    a = asin(sqrt(q))
    close(sin(3*a)**2, 1.0)
    close(3*sin(6*a)/(2*sqrt(q*(1 - q))), 0.0)  # derivative w.r.t. q
    r3 = log_line_rate(1.0, lag)

    print(f"Single conclusive {r1:.9f}, double conclusive {r2:.9f}, "
          f"triple Bell {r3:.9f}")
    print(f"1/4 triples, 1/2 idles, 1/4 pulse calibration: "
          f"efficient rate {r3/4:.9f}, mean traversals {6/4 + 2/4:g}")
    for visibility, expected_double, expected_triple, expected_h in (
            (1.0, .088838, .023251, .203143),
            (.995, .046771, .012241, .087404)):
        sw = switch_rate(q, lag, visibility)
        f2, f3 = (sw - r1)/(r2 - 2*r1), (sw - r1)/(r3 - 3*r1)
        # Half double, half idle. Invert its rate for the sign correlation.
        t = 2*(1 - z)/3
        dt = 2*lag*z/3
        c = 2*sw*lag*t/(dt**2 + 2*sw*lag*t*t)
        h = sqrt(16*c/9)/(2*q*(1 - q)) - 1
        close(log_line_rate(9*bell_change_after_two(q, h)**2/16, lag)/2, sw)
        for actual, expected in ((f2, expected_double), (f3, expected_triple),
                                 (h, expected_h)):
            assert abs(actual - expected) < 1e-6
        print(f"V={visibility:g}, switch {sw:.9f}, fraction doubled "
              f"{f2:.6f}, fraction tripled {f3:.6f}, "
              f"half-double persistence threshold {h:.6f}")


if __name__ == "__main__":
    main()
