"""Check the finite chronological polarimeter and its damage bounds. Standard library."""

from math import ceil, cos, hypot, isclose, pi, sin, sqrt, tan


def shaped_angles(theta, loss):
    scale = sqrt(loss) / tan(theta)
    seed = loss ** 0.25
    total = 0.0
    while total < pi / 2:
        step = min(pi / 2 - total, scale * (sin(total) + seed))
        yield step
        total += step


def statistics(angles, theta, bright, dark):
    weights = (cos(theta) ** 2, sin(theta) ** 2)
    path = [[1.0, 0.0], [1.0, 0.0]]
    crossed = [0.0, 0.0]
    count = 0
    for step in angles:
        count += 1
        c, s = cos(step), sin(step)
        for idx, amp in enumerate((bright, dark)):
            bypass, test = path[idx]
            test_in = s * bypass + c * test
            crossed[idx] += test_in ** 2
            path[idx] = [c * bypass - s * test, amp * test_in]
    u = [weights[0] * x + weights[1] * y for x, y in zip(*path)]
    w = [cos(theta) * sin(theta) * (x - y) for x, y in zip(*path)]
    uu = sum(x * x for x in u)
    ww = sum(x * x for x in w)
    q = 2 * min(uu, ww)
    p = sum(weight * (1 - amp ** 2) * visits for weight, amp, visits
            in zip(weights, (bright, dark), crossed))
    assert isclose(uu + ww + p, 1, abs_tol=2e-10)
    return count, p, q, sum(x * y for x, y in zip(weights, crossed))


def lower_ratio(theta, bright, dark):
    x = (bright - dark) * sin(2 * theta) / sqrt((1-bright**2)*(1-dark**2))
    return (hypot(1, x) + 1) / (x * x)


def polarized_feedback(theta, bright, dark, seed):
    """Independent path splitters for H and V. Return rounds, p, q and sample visits."""
    c, s = cos(theta), sin(theta)
    a = bright*c*c + dark*s*s
    b = (bright-dark)*c*s
    d = bright*s*s + dark*c*c
    ratio = lower_ratio(theta, bright, dark)
    L = 1 + 1/ratio
    # Any nonzero row of Z-JZJ-L(I-J^2) has the optimal direction as a null vector.
    m00 = 1-a*a+b*b-L*(1-a*a-b*b)
    m01 = b*(d-a)+L*b*(a+d)
    m11 = -1-b*b+d*d-L*(1-b*b-d*d)
    row0, row1 = max(((m00, m01), (m01, m11)), key=lambda row: hypot(*row))
    length = hypot(row0, row1)
    horizontal, vertical = row1/length, -row0/length
    gain = (b*horizontal+d*vertical)**2-vertical**2
    unit_loss = 1-(a*horizontal+b*vertical)**2-(b*horizontal+d*vertical)**2
    assert isclose(unit_loss, 2*gain*ratio, rel_tol=1e-10)
    A, B = 1-seed+seed*a*a, seed*b*b
    absorbed = seed*(1-a*a-b*b)
    excess = absorbed-2*B*ratio
    target = (1-excess)/(2+2*ratio)
    visits = seed
    rounds = 1
    while B < target-1e-14:
        scale2 = min(B, (target-B)/gain)
        x, y = sqrt(scale2)*horizontal, sqrt(scale2)*vertical
        assert x*x <= A+1e-13 and y*y <= B+1e-13
        A += (a*x+b*y)**2-x*x
        B += (b*x+d*y)**2-y*y
        absorbed += scale2*unit_loss
        visits += scale2
        rounds += 1
    assert isclose(A, B, abs_tol=2e-12)
    assert isclose(A+B+absorbed, 1, abs_tol=2e-12)
    assert isclose(absorbed, 1/L + (1-1/L)*excess, abs_tol=2e-12)
    return rounds, absorbed, A+B, visits


def main():
    theta = pi / 8
    s, c = sin(theta), cos(theta)
    for count in (1, 2, 10, 100, 1000):
        step = pi / (2 * count)
        z = cos(step) ** (2 * count)
        _, p, q, visits = statistics([step] * count, theta, 1, 0)
        assert isclose(p, s*s*(1-z), abs_tol=3e-14)
        assert isclose(q, (1+z)*sin(2*theta)**2/2, rel_tol=1e-12)
        assert isclose(visits, c*c*(count+1)/2+p, rel_tol=5e-13)
    print("Ideal polarizer, N=1000: p=%.8f, q=%.8f, mean crossings=%.4f"
          % (p, q, visits))

    for angle in (pi/24, pi/8, pi/4):
        for bright, dark in ((0.65, 0.1), (0.95, 0.6), (sqrt(0.9999), 0.0)):
            bound = lower_ratio(angle, bright, dark)
            for count in (1, 3, 10, 100, 1100):
                _, p, q, _ = statistics([pi/(2*count)]*count, angle, bright, dark)
                assert p / q >= bound - 2e-12

    bright, dark = 0.8, 0.2
    kr, kd = ((1+x)/(1-x) for x in (bright, dark))
    slope = 8*(c*c*kr+s*s*kd)/((pi*pi+4)*s*s*c*c*(kr-kd)**2)
    count = 20_000
    _, p, q, _ = statistics([pi/(2*count)]*count, theta, bright, dark)
    assert isclose(p/q/count, slope, rel_tol=.002)
    print("Finite-loss large-N slope: %.9f, limit %.9f" % (p/q/count, slope))

    print("bright loss    cycles     lower p/q     achieved p/q     crossings")
    for loss in (1e-2, 1e-4, 1e-6, 1e-8):
        bright = sqrt(1-loss)
        count, p, q, visits = statistics(shaped_angles(theta, loss), theta, bright, 0)
        bound = lower_ratio(theta, bright, 0)
        assert p/q >= bound
        print("%10.0e   %7d   %12.9f   %14.9f   %11.3f" %
              (loss, count, bound, p/q, visits))
    assert (p/q)/bound < 1.002
    for loss in (1e-4, 1e-6, 1e-8):
        count = ceil(pi*tan(theta)/sqrt(2*loss))
        _, p, q, _ = statistics([pi/(2*count)]*count, theta, sqrt(1-loss), 0)
    assert isclose((p/q)*sin(2*theta)/sqrt(loss), pi/(2*sqrt(2)), rel_tol=.001)
    bright, dark = 0.9, 0.1
    L = 1 + 1/lower_ratio(theta, bright, dark)
    print("Polarization-dependent routing at pi/8, r=.9, d=.1; maximum q=%.10f"
          % (1-1/L))
    for seed in (1e-2, 1e-4, 1e-6):
        count, p, q, visits = polarized_feedback(theta, bright, dark, seed)
        print("seed=%g, cycles=%d, p=%.9f, q=%.9f, crossings=%.6f"
              % (seed, count, p, q, visits))
        assert 0 <= 1-1/L-q < seed


if __name__ == "__main__":
    main()
