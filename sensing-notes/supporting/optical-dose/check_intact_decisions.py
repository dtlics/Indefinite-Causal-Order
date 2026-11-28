"""Numerical checks for the one-specimen decision frontier. Python 3, standard library."""

from fractions import Fraction as F
from math import isclose, sqrt


def check_close(a, b, tol=2e-11):
    assert abs(a - b) <= tol * max(1, abs(a), abs(b)), (a, b)


def frontier(c0, c1, overlap, strength):
    return overlap * sqrt(c0 * c1) + strength * sqrt((1 - c0) * (1 - c1))


def photon(transmission0, transmission1, sense_weight):
    reference = 1 - sense_weight
    completion = [reference + sense_weight * t**2 for t in (transmission0, transmission1)]
    cross = reference + sense_weight * transmission0 * transmission1
    return *completion, cross


def check_asymmetric_examples():
    delta, a = F(3, 5), F(1, 5)
    b = (delta - a) / (1 - a * delta)
    # Fractions verify the transmission, completion, and unnormalized Gram entries exactly.
    assert b == F(5, 11)
    c0, c1, cross = photon(-a, b, 1 / (1 + a * b))
    assert (c0, c1, cross) == (F(3, 25), F(3, 11), 0)
    assert (1 - c0) * (1 - c1) == F(16, 25)
    assert F(100, 221) * c0 + F(121, 221) * c1 == F(45, 221)
    print(f"Zero-error boundary ({c0}, {c1}); indicated priors give 45/221.")

    c0, c1, cross = photon(-a, b, F(1, 2))
    assert (c0, c1, cross) == (F(13, 25), F(73, 121), F(5, 11))
    overlap_squared = cross**2 / (c0 * c1)
    assert 1 - overlap_squared == F(324, 949)  # choosing conditional f=0, p=1-B²
    overlap = sqrt(overlap_squared)
    check_close(frontier(c0, c1, overlap, 1.25), 1)
    assert frontier(c0 / 2, c1 / 2, overlap, 1.25) > 1
    print(f"Conditional f=0, p=324/949: boundary ({c0}, {c1}); half-rate ({c0/2}, {c1/2}).")


def recover_receiver(c0, c1, delta):
    """Reconstruct real transmissions and the reference split from positive boundary rates."""
    strength = 1 / sqrt(1 - delta**2)
    loss_ratio = (1 - c0) / (1 - c1)
    t0 = (sqrt(loss_ratio) / strength - 1) / delta
    t1 = (t0 + delta) / (1 + t0 * delta)
    weight = (1 - c0) / (1 - t0**2)
    assert -1e-11 <= weight <= 1 + 1e-11
    return photon(t0, t1, weight)


def check_scalar_grid():
    checked = 0
    for delta in (.2, .6, .9):
        strength = 1 / sqrt(1 - delta**2)
        for t0 in (-.65, -.3, .05, .45):
            t1 = (t0 + delta) / (1 + t0 * delta)
            check_close((1 - t0 * t1) / sqrt((1 - t0**2) * (1 - t1**2)), strength)
            for weight in (.17, .49, .79):
                c0, c1, cross = photon(t0, t1, weight)
                if cross <= 0:
                    continue  # positive-overlap branch of the equality surface
                overlap = cross / sqrt(c0 * c1)
                check_close(frontier(c0, c1, overlap, strength), 1)
                for u, v in zip(recover_receiver(c0, c1, delta), (c0, c1, cross)):
                    check_close(u, v)
                for thinning in (.23, .71):
                    x, y = thinning * c0, thinning * c1
                    assert frontier(x, y, overlap, strength) > 1
                    # Independently recover the boundary by moving out along the ray.
                    lo, hi = 1., 1 / max(x, y)
                    for _ in range(55):
                        scale = (lo + hi) / 2
                        if frontier(min(1., scale * x), min(1., scale * y), overlap, strength) > 1:
                            lo = scale
                        else:
                            hi = scale
                    check_close((lo + hi) * thinning / 2, 1)
                checked += 1
    print(f"Recovered {checked} unequal-rate boundary receivers and verified two thinnings each.")


def check_biased_priors():
    delta, strength = .6, 1.25
    threshold = strength**2 / (1 + strength**2)
    for prior0 in (0., .2, 1 - threshold, 100 / 221, .5, threshold, .8, 1.):
        prior1 = 1 - prior0
        if max(prior0, prior1) >= threshold:
            optimum = max(prior0, prior1) * delta**2
            best_a = delta if prior0 > prior1 else 0.
        else:
            optimum = 1 - 2 * sqrt(prior0 * prior1) / strength
            best_a = (1 - sqrt(prior1 / prior0) / strength) / delta
        # Check the analytic maximizing receiver and all 65 uniformly spaced settings.
        def score(a):
            b = (delta - a) / (1 - delta * a)
            return delta * (prior0 * a + prior1 * b)
        check_close(score(best_a), optimum)
        assert max(score(delta * k / 64) for k in range(65)) <= optimum + 1e-13
        if isclose(prior0, .2):
            check_close(optimum, F(36, 125))
    print("Biased priors checked in the interior, at both transition points, and at clipped endpoints.")


# Two-mode matrices are row-major tuples (A00, A01, A10, A11).
I = (1, 0, 0, 1)


def adj(a):
    return tuple(a[k].conjugate() for k in (0, 2, 1, 3))


def mul(a, b):
    return tuple(sum(a[2*i+k] * b[2*k+j] for k in range(2)) for i in range(2) for j in range(2))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def det(a):
    return a[0]*a[3] - a[1]*a[2]


def inv(a):
    return tuple(x / det(a) for x in (a[3], -a[1], -a[2], a[0]))


def defect(a):
    h = sub(I, mul(adj(a), a))
    assert h[0].real > 0 and det(h).real > 0
    root_det = sqrt(det(h).real)
    norm = sqrt((h[0] + h[3]).real + 2 * root_det)
    result = tuple((x + root_det * e) / norm for x, e in zip(h, I))
    assert max(map(abs, sub(mul(result, result), h))) < 1e-13
    return result


def largest_mode(a):
    h = mul(adj(a), a)
    gap = sqrt((h[0].real - h[3].real)**2 + 4 * abs(h[1])**2)
    top = (h[0].real + h[3].real + gap) / 2
    vector = (h[1], top - h[0]) if abs(h[1]) > 1e-14 else ((1, 0) if h[0].real >= h[3].real else (0, 1))
    norm = sqrt(sum(abs(x)**2 for x in vector))
    return sqrt(top), tuple(x / norm for x in vector)


def apply(a, x):
    return a[0]*x[0] + a[1]*x[1], a[2]*x[0] + a[3]*x[1]


def power(x):
    return sum(abs(z)**2 for z in x)


def check_two_mode_energy():
    t0 = (.44+.12j, .22-.18j, .06+.09j, .31-.08j)
    t1 = (.16-.09j, -.05+.39j, .35+.04j, .43+.11j)
    for t in (t0, t1):
        assert max(map(abs, sub(mul(t, adj(t)), mul(adj(t), t)))) > .03
        assert largest_mode(t)[0] < 1
    d0, d1, dout = defect(t0), defect(t1), defect(adj(t0))
    m = mul(mul(inv(d0), sub(I, mul(adj(t0), t1))), inv(d1))
    flows = [mul(inv(sub(I, mul(adj(t0), t))), d0) for t in (t0, t1)]
    wrapped = [sub(mul(mul(dout, t), flow), t0) for t, flow in zip((t0, t1), flows)]
    assert max(map(abs, wrapped[0])) < 1e-13
    delta, mode = largest_mode(wrapped[1])
    strength = largest_mode(m)[0]
    check_close(1 / strength**2, 1 - delta**2)
    for t, flow, port, d in zip((t0, t1), flows, (0., delta), (d0, d1)):
        sample_loss = power(apply(d, apply(flow, mode)))
        check_close(sample_loss, 1 - port**2)
        for feedback in (-.21, .37):
            gain = sqrt(1 - feedback**2) / (1 + feedback * port)
            routed = (feedback + port) / (1 + feedback * port)
            check_close(sample_loss * gain**2, 1 - routed**2)
    print(f"Complex nonnormal pair: delta={delta:.10f}, L={strength:.10f}, balanced zero-error success={1-1/strength:.10f}.")


if __name__ == '__main__':
    check_asymmetric_examples()
    check_scalar_grid()
    check_biased_priors()
    check_two_mode_energy()
