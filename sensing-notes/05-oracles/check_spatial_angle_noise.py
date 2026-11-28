"""Reproduce the angle-noise examples and cross-check the two phase conventions."""

from math import cosh, erfc, exp, pi, radians, sin, sqrt
from random import Random


def quadratic(matrix, w):
    return sum(x * y * matrix[i][j]
               for i, x in enumerate(w) for j, y in enumerate(w))


def kernel(k0, corr, slopes):
    count = len(corr)
    return [[exp(-0.5 * (k0 * (a*a + b*b) - 2*a*b * corr[(p-q) % count]))
             for b in slopes for q in range(count)]
            for a in slopes for p in range(count)]


def test_grid(corr, k):
    count = len(corr)
    k0 = corr[0]
    half = k / 2
    centered = kernel(k0, corr, [-half, half])
    controlled = kernel(k0, corr, [0, k])
    centered_fidelity = exp(-half**2*k0) * sum(cosh(half**2*r) for r in corr) / count
    active_fidelity = sum(exp(-k**2 * (k0-r)) for r in corr) / count
    cross = exp(-0.5*k**2*k0)
    denominator = 1-2*cross+active_fidelity
    t = min(1, (1-cross) / denominator) if denominator > 0 else 0
    controlled_fidelity = (1-t)**2 + 2*(1-t)*t*cross + t*t*active_fidelity
    assert abs(quadratic(centered, [1/(2*count)]*(2*count))-centered_fidelity) < 1e-12
    assert abs(quadratic(controlled, [(1-t)/count]*count+[t/count]*count)-controlled_fidelity) < 1e-12
    rng = Random(72)
    for _ in range(120):
        weights = [rng.random()**3 for _ in range(2*count)]
        weights = [x/sum(weights) for x in weights]
        assert quadratic(centered, weights) >= centered_fidelity-1e-12
        assert quadratic(controlled, weights) >= controlled_fidelity-1e-12
    return 1-centered_fidelity, 1-controlled_fidelity, 1-active_fidelity


def planar_noise(separation, shift, cosine, sigma, length):
    norm = separation**2/(2*length**2)
    k0 = 2*sigma**2*(1-exp(-norm))
    corr = 2*sigma**2*exp(-shift**2/(2*length**2)) * (
        1-exp(-norm)*cosh(separation*shift*cosine/length**2))
    return k0, 2*(k0-corr)


def main():
    sites, step, k = 8, 1, 4
    def cov(delta):
        return 0.25**2 * exp(-2*sin(pi*delta/sites)**2)
    corr = [2*cov(s)-cov(s+step)-cov(s-step) for s in range(sites)]
    print("eight-site ring (centered, controlled, active-only errors):", test_grid(corr, k))
    common = test_grid([corr[0]]*sites, k)
    expected = (1-exp(-k*k*corr[0]/2))/2
    assert max(abs(common[0]-expected), abs(common[1]-expected), abs(common[2])) < 1e-12
    independent = test_grid([corr[0]] + [0]*(sites-1), k)
    expected = 1-((sites-1)*exp(-k*k*corr[0]/4)+(1+exp(-k*k*corr[0]/2))/2)/sites
    assert abs(independent[0]-expected) < 1e-12
    for name, angle_cos in [('parallel', 1), ('transverse', 0)]:
        k0, variance = planar_noise(0.4, 0.4, angle_cos, 0.25, 1)
        print(name, 'variance', variance, 'local contrast', exp(-k*k*k0/2),
              'two-address controlled-active error', (1-exp(-k*k*variance/2))/2)
    _, parallel = planar_noise(0.01, 0.01, 1, 0.25, 1)
    _, transverse = planar_noise(0.01, 0.01, 0, 0.25, 1)
    assert abs(parallel/transverse-3) < 0.001
    exponent = 1.5
    assert abs((8-2*2**exponent)/(8-4*2**(exponent/2))-(2+2**(exponent/2))/2) < 1e-12
    camera_failure = 8*erfc(pi/(2*k*radians(5)*sqrt(2)))
    print("eight-bit camera union bound", camera_failure)


if __name__ == "__main__":
    main()
