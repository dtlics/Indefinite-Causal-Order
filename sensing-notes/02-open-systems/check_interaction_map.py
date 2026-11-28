"""Exact two-plaquette source/readout test and local Fisher information check."""
from fractions import Fraction as Q
from itertools import product
from math import asin, ceil, comb, isclose, prod, sqrt


def character(signs, support):
    return prod(signs[i] for i in support)


def block_information(degree, gamma):
    return sum(comb(degree, j)*gamma**j for j in range(degree//2 + 1, degree + 1)) + (
        comb(degree, degree//2)*gamma**(degree//2) / 2 if degree % 2 == 0 else 0)


def repeated_counts(probabilities, samples):
    polynomial = [Q(1)]
    for _ in range(samples):
        result = [Q(0)] * (len(polynomial) + len(probabilities) - 1)
        for i, lhs in enumerate(polynomial):
            for j, rhs in enumerate(probabilities):
                result[i+j] += lhs * rhs
        polynomial = result
    return polynomial


def signed_plaquette_counts(eta, contrast, vis):
    both = eta**7
    one = 2*(eta**4 - both)
    neither = 1 - one - both
    mean, cross = contrast*vis**4, contrast**2*vis**6
    return [both*(1-2*mean+cross)/4, one*(1-mean)/2,
            neither+both*(1-cross)/2, one*(1+mean)/2, both*(1+2*mean+cross)/4]


if __name__ == "__main__":
    first, second = {0, 1, 2, 3}, {3, 4, 5, 6}
    weights = (Q(2, 3), Q(-3, 4))
    contrast, vis = Q(1, 4), Q(9, 10)
    signs = list(product((-1, 1), repeat=7))
    prior = Q(1, len(signs))
    source = []
    for z in signs:
        a, b = character(z, first), character(z, second)
        probability = prior * (1 + contrast*a) * (1 + contrast*b)
        mixture = 1 + contrast*(a+b) + contrast**2*character(z, first ^ second)
        assert probability == prior * mixture
        source.append((z, probability, prior*(weights[0]*a + weights[1]*b)))
    assert sum(s[1] for s in source) == 1
    # A binary symmetric readout depends on the number of matching signs.
    kernels = [((1+vis)/2)**i * ((1-vis)/2)**(7-i) for i in range(8)]
    counts = [Q(0)]*3
    fisher = Q(0)
    for y in signs:
        probability, tangent = Q(0), Q(0)
        for z, mass, derivative in source:
            k = kernels[sum(i == j for i, j in zip(y, z))]
            probability += mass*k
            tangent += derivative*k
        py, qy = character(y, first), character(y, second)
        counts[(py + qy + 2)//2] += probability
        score = weights[0]*vis**4*py + weights[1]*vis**4*qy
        assert tangent == prior*score
        fisher += tangent**2 / prior
    assert fisher == vis**8*sum(w*w for w in weights)
    m, b = vis**4*contrast, vis**6*contrast**2
    assert counts == [(1-2*m+b)/4, (1-b)/2, (1+2*m+b)/4]
    null = repeated_counts([Q(1, 4), Q(1, 2), Q(1, 4)], 17)
    alt = repeated_counts(counts, 17)
    success = (float(sum(null[:19])), float(sum(alt[19:])))
    assert min(success) > 2/3
    d = 16
    gamma = (d-1)/((d-2)**2*(d+1)) + (1-sqrt(1-(2/((d-2)**2-2))**2))/2
    a4, a6 = (block_information(r, gamma) for r in (4, 6))
    amplitude = 2*contrast + contrast**2
    avg = float((2*contrast*a4 + contrast**2*a6) / amplitude)
    required = ceil(asin(1/3)**2 / (avg*asin(float(amplitude))**2))
    ratio = float(vis**8)/(8*a4)
    assert required == 5871 and isclose(ratio, 869.4156039474652)
    overlap = ((1-2/(d*(d-2)))**-2 + (2/((d-2)**2-2))**2)**-0.5
    q = (1-overlap)/2
    def program_information(degree):
        terms = (comb(degree, k) / ((1-q)**(degree-k)*q**k + q**(degree-k)*(1-q)**k)
                 for k in range(degree+1))
        return 2*(q*(1-q))**degree * sum(terms)
    i4, i6 = program_information(4), program_information(6)
    refined = ceil((1.75*asin(1/3))**2/(i4/8+i6/256))
    assert refined == 23311
    print(f"Weak-qubit ordinary bound: {refined:,} images; local ratio >= {float(vis**8)/i4:.6f}")
    print(f"17 switched configurations: null {success[0]:.9f}, interaction {success[1]:.9f}")
    print(f"ordinary requires at least {required:,} configurations for two-thirds")
    print(f"local square-plaquette Fisher ratio lower bound: {ratio:.6f}")
    for sides, expected in ((32, 28), (64, 118), (128, 484)):
        rate = 2/sides
        a4, a6 = (block_information(r, rate) for r in (4, 6))
        avg = (8*a4+a6)/9
        lower = ceil(asin(1/3)**2 / (avg*asin(float(amplitude))**2))
        assert lower == expected
        print(f"{sides} passive side modes, two photons allowed: ordinary >= {lower}")
    for eta, samples in ((Q(9, 10), 23), (Q(4, 5), 36), (Q(7, 10), 62), (Q(3, 5), 115)):
        null = repeated_counts(signed_plaquette_counts(eta, 0, vis), samples)
        alt = repeated_counts(signed_plaquette_counts(eta, contrast, vis), samples)
        index = 2*samples + 3
        success = (float(sum(null[:index])), float(sum(alt[index:])))
        assert min(success) > 2/3
        print(f"survival {float(eta):.2f}: {samples} configurations, success {success}")
