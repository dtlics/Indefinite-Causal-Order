"""Verify addressed phase filtration, the flagged channel and table compilation."""

from itertools import product
from math import ceil, comb

import numpy as np


def pinching_kernel(addresses):
    # Inactive addresses form one coherent sector. Every active address is distinct.
    sectors = np.r_[np.zeros(addresses, dtype=int), np.arange(1, addresses + 1)]
    return np.equal.outer(sectors, sectors).astype(float), sectors


def raw_kernel(addresses, visibility):
    mean = np.r_[np.ones(addresses), np.full(addresses, visibility)]
    kernel = np.outer(mean, mean)
    np.fill_diagonal(kernel, 1)
    return kernel


def raw_error(addresses, visibility):
    if visibility == 1:
        return 0.
    a = 1 - visibility
    b = (1 - visibility**2) * (1 - 1/addresses)
    active = min(1., a / (2*a - b))
    return 2*a*active + (b - 2*a)*active**2


def test_physical_rails():
    addresses, rails, visibility = 2, 3, 0.43
    pinching, sector = pinching_kernel(addresses)
    ideal = np.array([1., 1., -1., 1.])
    gate = np.outer(ideal, ideal)
    instrument = np.zeros((rails, len(ideal), len(ideal)), dtype=complex)
    count = rails*(addresses+1)
    for record in product((-1., 1.), repeat=count):
        draws = np.array(record).reshape(rails, addresses+1)
        prob = np.prod((1 + visibility*draws)/2)
        routed = draws[:, sector] * ideal
        amplitudes = np.fft.fft(routed, axis=0)/rails
        instrument += prob*np.einsum('ri,rj->rij', amplitudes, amplitudes.conj())
    variance = 1 - visibility**2
    np.testing.assert_allclose(instrument[0], gate*(visibility**2+variance*pinching/rails), atol=1e-13)
    for branch in instrument[1:]:
        np.testing.assert_allclose(branch, variance*pinching/rails, atol=1e-13)
    np.testing.assert_allclose(np.diag(instrument.sum(axis=0)), 1, atol=1e-13)


def check_raw_distance():
    rng = np.random.default_rng(1492)
    for addresses in (1, 2, 3, 10, 64):
        for visibility in (0., .01, .3, .5, .9, 1.):
            kernel = raw_kernel(addresses, visibility)
            # Reduce the indistinguishable inactive rows to one representative.
            kept = [0, *range(addresses, 2*addresses)]
            difference = 1-kernel[np.ix_(kept, kept)]
            expected = raw_error(addresses, visibility)
            a, b = 1-visibility, (1-visibility**2)*(1-1/addresses)
            t = min(1., a/(2*a-b)) if a else 1.
            best = np.r_[1-t, np.full(addresses, t/addresses)]
            for index in range(8):
                p = best if index == 0 else rng.dirichlet(np.ones(addresses+1))
                matrix = difference*np.sqrt(np.outer(p,p))
                eigen = np.linalg.eigvalsh(matrix)
                distance = np.abs(eigen).sum()/2
                assert distance <= expected + 1e-12
                if index == 0:
                    assert np.isclose(distance, expected)


def majority_error(samples, error):
    return sum(comb(samples, k)*error**k*(1-error)**(samples-k)
               for k in range(samples//2+1, samples+1))


def examples():
    addresses, visibility, tolerance = 64, .95**4, .01
    variance = 1-visibility**2
    sectors = addresses+1
    rails = ceil(variance*((1-1/sectors)/tolerance - 1)/visibility**2)
    p_success = visibility**2+variance/rails
    error = (1-1/sectors)*variance/(rails*p_success)
    assert error <= tolerance < (1-1/sectors)*variance/((rails-1)*visibility**2+variance)
    samples = 1
    while raw_error(addresses, 1-2*majority_error(samples, (1-visibility)/2)) > tolerance:
        samples += 2
    bit_error = majority_error(samples, (1-visibility)/2)
    raw_compiled = raw_error(addresses, 1-2*bit_error)
    assert raw_error(addresses, 1-2*majority_error(samples-2, (1-visibility)/2)) > tolerance
    print(f"M={addresses}, c={visibility:.8f}, raw half-diamond={raw_error(addresses, visibility):.9f}")
    print(f"L={rails}, success={p_success:.9f}, conditional error={error:.9f}, pairs per attempt={4*rails}")
    print(f"table learning: {samples} blocks/site, error/site={bit_error:.9f}, gate error={raw_compiled:.9f}, "
          f"total raw blocks={addresses*samples}, pairs={4*addresses*samples}")


if __name__ == "__main__":
    test_physical_rails()
    check_raw_distance()
    examples()
