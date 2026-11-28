"""Finite passive-mixer benchmark and a Jones-matrix audit. Python standard library."""
from cmath import exp, phase
from math import ceil, comb, expm1, log, log1p, pi, sin, sqrt


def mixer(eta, phi):
    c, s = sqrt(1 - eta), sqrt(eta)
    return ((c, s * exp(1j * phi)), (-s * exp(-1j * phi), c))


def product(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2))
                       for j in range(2)) for i in range(2))


def audit_amplitudes():
    for eta in (.17, .5, 1.):
        for eps in (.071, .43):
            phi = .31
            a, b = mixer(eta, phi), mixer(eta, phi + pi + eps)
            ab, ba = product(a, b), product(b, a)
            u = 1 - eta + eta * exp(-1j * eps)
            v = sqrt(eta * (1 - eta)) * exp(1j * phi) * (1 - exp(1j * eps))
            assert abs(ba[0][1] - v) + abs(ab[0][1] - v) < 2e-15
            assert abs(ba[1][1] - u) + abs(ab[1][1] - u.conjugate()) < 2e-15
            for n in (1, 5):
                for k in range(n + 1):
                    m = n - k
                    left = sqrt(comb(n, k)) * ba[0][1]**k * ba[1][1]**m
                    right = sqrt(comb(n, k)) * ab[0][1]**k * ab[1][1]**m
                    assert abs(left - right * exp(2j * m * phase(u))) < 3e-15
            minus = mixer(eta, phi - 2 * eps)
            overlap = sum(a[j][1].conjugate() * minus[j][1] for j in range(2))
            assert abs(abs(overlap)**2 - (1 - 4*eta*(1-eta)*sin(eps)**2)) < 2e-15


def majority(contrast):
    p = (1 + contrast) / 2
    for t in range(1, 101, 2):
        error = sum(comb(t, j)*p**j*(1-p)**(t-j) for j in range(t//2+1))
        if error <= .05:
            return t
    raise ArithmeticError("No majority within 100 packets")


def genie_interval(t, z, mean, terms=64):
    def moment(j):
        return (1 + mean * -expm1(j * log1p(-z))) ** (-t)
    a, residual, upper = .5, 1., 1.
    for j in range(1, terms + 1):
        upper -= .5 * a * moment(j)
        residual -= a
        a *= (j - .5) / (j + 1)
    return upper - .5 * residual * moment(terms + 1), upper


def results(eta, mean, eps):
    gamma = 2 * phase(1 - eta + eta * exp(1j * eps))
    q = 4 * eta * (1 - eta) * sin(eps/2)**2
    out = mean * (1 - q)
    p = out / (1 + out)
    cutoff = ceil(log(2e-14) / log(p))
    weight = 1 / (1 + out)
    tagged = plain = 0.
    for m in range(cutoff):
        x = sin(m * gamma)
        tagged += weight * abs(x)
        plain += weight * x
        weight *= p
    closed = out * sin(gamma) / (1 + 4*out*(1+out)*sin(gamma/2)**2)
    assert abs(plain - closed) < 1e-12
    z = 4 * eta * (1 - eta) * sin(eps)**2
    if z == 0:
        return tagged, plain, None, None
    upper = ceil(log(10) / log1p(mean*z))
    low, high = 0, upper
    while high - low > 1:
        middle = (high + low) // 2
        if genie_interval(middle, z, mean)[1] < .95:
            low = middle
        else:
            high = middle
    assert genie_interval(high, z, mean)[0] > .95
    assert genie_interval(high-1, z, mean)[1] < .95
    return tagged, plain, high, upper


if __name__ == "__main__":
    audit_amplitudes()
    print("Mixing probability, thermal mean, tagged/plain contrast, majority packets, chronology bracket")
    benchmarks = ((.5, 100, (9, 9, 168, 232)), (.5, 1000, (9, 9, 1662, 2304)),
                  (1., 100, (7, 17, None, None)), (1., 1000, (7, 17, None, None)))
    for eta, n, expected in benchmarks:
        tagged, plain, low, high = results(eta, n, 1/n)
        row = majority(tagged), majority(plain), low, high
        assert row == expected
        print(eta, n, f"{tagged:.9f} {plain:.9f}", *row)
    success = 1 - .5 * .75**9
    assert .95 < success and 1 - .5 * .75**8 < .95
    pos = product(mixer(1., pi+pi/4), mixer(1., 0.))
    neg = product(mixer(1., pi-pi/4), mixer(1., 0.))
    linear_overlap = sum(sum(line).conjugate() * sum(other) for line, other in zip(pos, neg)) / 2
    assert abs(linear_overlap) < 1e-15
    print(f"Single-photon subset, mean 1, nine incident packets: success {success:.9f}")
