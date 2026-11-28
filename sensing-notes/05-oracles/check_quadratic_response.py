"""Verify noisy quadratic phase derivatives, row recovery, and routed comparisons."""

from itertools import product
from math import ceil, comb, log2, sqrt

import numpy as np


def binary_entropy(p):
    if p in (0, 1):
        return 0.
    return -p*log2(p)-(1-p)*log2(1-p)


def fewer_than(hits, trials, p):
    return sum(comb(trials, k)*p**k*(1-p)**(trials-k) for k in range(hits))


def repeat_collision_bound(p, labels):
    return 3*((1-p)/p)**2/(labels-1)


def verify_derivative():
    dimension = 4
    addresses = 2**dimension
    c = .73
    x = np.arange(addresses)
    bits = np.array([[(t >> i) & 1 for i in range(dimension)] for t in x], dtype=int)
    walsh = (-1.)**((bits @ bits.T) % 2)/sqrt(addresses)
    edges = np.array([[0,1,0,1],[1,0,1,1],[0,1,0,0],[1,1,0,0]])
    polynomial = np.sum((bits @ np.triu(edges, 1))*bits, axis=1) + bits[:, 1] + 1
    sign = (-1.)**(polynomial % 2)
    kernel = np.full((addresses, addresses), c*c)
    np.fill_diagonal(kernel, 1.)
    for i in range(dimension):
        translated = sign[x ^ (1 << i)]
        rho = np.outer(sign, sign)*kernel/addresses
        rho = rho*np.outer(translated, translated)*kernel
        distribution = np.diag(walsh @ rho @ walsh.T)
        expected = np.full(addresses, (1-c**4)/addresses)
        expected[sum(int(bit) << j for j, bit in enumerate(edges[i]))] += c**4
        np.testing.assert_allclose(distribution, expected, atol=1e-12)


def verify_router():
    # Look at both chronological first-visit gates, for the same disclosed record.
    # An arbitrary dense known profile h0 and an arbitrary error table drop out.
    addresses, routes = 8, 3
    mode_count = routes+1
    g = np.array([((x & 1) * ((x >> 1) & 1)) for x in range(addresses)])
    h0 = np.array([((x & 1)*((x >> 2) & 1) ^ ((x >> 1) & 1)*((x >> 2) & 1)
                    ^ (x & 1)) for x in range(addresses)])
    rng = np.random.default_rng(19)
    def port(j, phase):
        mat = np.eye(mode_count, dtype=complex)
        mat[:, [0, j]] = mat[:, [j, 0]]
        mat[:, j] *= phase
        return mat
    for first in ('A', 'B'):
        accumulated = np.zeros((addresses, mode_count, mode_count), dtype=complex)
        for j, r in product(range(1, mode_count), (0, 1)):
            e = rng.integers(0, 2, size=addresses)
            for x in range(addresses):
                mats = []
                for h in (0, 1):
                    # r is the disclosed bit belonging to the second profile.
                    first_r = r ^ h if first == 'A' else r
                    index_bit = (first_r*g[x] if first == 'A' else
                                 (first_r ^ h)*g[x] + h0[x] + e[x])
                    mats.append(port(j, np.exp(.37j)*(-1.)**index_bit))
                accumulated[x] += mats[0].conj().T @ mats[1]/(2*routes)
        for x in range(addresses):
            expected = np.eye(mode_count)
            expected[1:, 1:] *= 1-2*g[x]/routes
            np.testing.assert_allclose(accumulated[x], expected, atol=1e-12)
    for trial in range(12):
        truth = rng.integers(0, 2, size=addresses)
        errors = rng.integers(0, 2, size=(2, addresses))
        masks = rng.integers(0, 2, size=2)
        anchors = [np.flatnonzero(g == s)[0] for s in (0, 1)]
        global_bit = masks[1]
        for x, b in product(range(addresses), (0, 1)):
            bit = 0
            for s in (0, 1):
                match = g[x] == s
                physical = x if match else anchors[s]
                bit ^= int(masks[s]*g[physical]) ^ int(b*match*(truth[physical] ^ errors[s, physical]))
            assert bit == global_bit ^ int(b*(truth[x] ^ errors[g[x], x]))


def slice_error(dimension, c, repeat_rows, row_trials, linear_trials, ramsey_trials):
    # The base slice x1=0 and the extra slice x1=1,x2=0 have different sizes.
    base = dimension-1
    labels = 2**base
    row_peak = c**4+(1-c**4)/labels
    failure = fewer_than(base-1+repeat_rows, row_trials, row_peak)
    failure += repeat_rows*repeat_collision_bound(row_peak, labels)
    for i in range(repeat_rows, base-1):
        wrong_compatible = 2**(base-i-1)-1
        wrong_hit = (1-row_peak)*wrong_compatible/(labels-1)
        failure += wrong_hit/(row_peak + wrong_hit)
    for words in (labels, labels//2):
        peak = c*c+(1-c*c)/words
        failure += fewer_than(2, linear_trials, peak)+repeat_collision_bound(peak, words)
    scalar_fail = fewer_than(ramsey_trials//2+1, ramsey_trials, (1+c)/2)
    return failure+3*scalar_fail


def verify_slices():
    rng = np.random.default_rng(72)
    dim = 6
    x = np.array(list(product((0,1), repeat=dim)))
    for _ in range(10):
        edges = np.triu(rng.integers(0,2,(dim,dim)),1)
        linear = rng.integers(0,2,dim)
        constant = rng.integers(0,2)
        evaluate = lambda z: (np.sum((z @ edges)*z, axis=1) + z @ linear + constant) % 2
        extra = x.copy()
        extra[:,0], extra[:,1] = 1, 0
        base_extra = extra.copy()
        base_extra[:,0] = 0
        np.testing.assert_array_equal((evaluate(extra)-evaluate(base_extra)) % 2,
                                      (linear[0]+x[:,2:] @ edges[0,2:]) % 2)
        probes = np.zeros((3,dim), dtype=int)
        probes[1:,0], probes[2,1] = 1, 1
        v, h10, h11 = evaluate(probes)
        assert v == constant and h10 ^ v == linear[0]
        assert h11 ^ h10 ^ linear[1] == edges[0,1]


def finite_example():
    dimension, c, routes = 16, .95**4, 4096
    parameters = dimension*(dimension-1)//2 + dimension + 1
    for repeat_rows, row_trials in ((6,63),(7,69)):
        failure = slice_error(dimension,c,repeat_rows,row_trials,8,7)
        packets = 2*row_trials + 2*8 + 3*7
        classical = ceil(((1-failure)*parameters-binary_entropy(failure))/(1-binary_entropy((1-c)/2)))
        chronological = ceil(routes*(1-2*sqrt(failure*(1-failure)))/2)
        assert packets < classical < chronological and failure < .05
        print(f"d={dimension}, M={2**dimension}, restricted gradient trials={row_trials}, "
              f"routed packets={packets}, failure<={failure:.10f}, "
              f"single-address lower={classical}, all-chronological lower={chronological}")
    one_bit_error = fewer_than(3,5,(1+c)/2)
    minimum = ceil(routes*(1-2*sqrt(one_bit_error*(1-one_bit_error)))/2)
    assert ceil(64*(1-2*sqrt(one_bit_error*(1-one_bit_error)))/2) == 27
    assert ceil(8*(1-sqrt(1-c*c))/2) == 2
    print(f"one known-background coupling: 5 switched, error={one_bit_error:.10f}, at least {minimum} ordinary")


if __name__ == "__main__":
    verify_derivative()
    verify_router()
    verify_slices()
    finite_example()
