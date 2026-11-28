"""Check the live, two-time spin receiver using explicit 2 x 2 rotations."""

import cmath
import itertools
import math
from fractions import Fraction


def multiply(left, right):
    return [[sum(left[i][k] * right[k][j] for k in range(2))
             for j in range(2)] for i in range(2)]


def rotate(angle, axis_x, axis_z):
    cosine = math.cos(angle / 2)
    sine = -1j * math.sin(angle / 2)
    return [[cosine + axis_z * sine, axis_x * sine],
            [axis_x * sine, cosine - axis_z * sine]]


def probabilities(alpha, beta, dot):
    normal = math.sqrt(1 - dot**2)
    ab = multiply(rotate(beta, normal, dot), rotate(alpha, 0, 1))
    ba = multiply(rotate(beta, 0, 1), rotate(alpha, normal, dot))
    result = []
    for sign in (1, -1):
        branch = [[(ab[i][j] + sign * ba[i][j]) / 2
                   for j in range(2)] for i in range(2)]
        returned = abs(branch[0][0] + branch[1][1])**2 / 4
        event = sum(abs(cell)**2 for row in branch for cell in row) / 2
        result.extend([returned, event - returned])
    assert abs(result[2]) < 1e-14
    assert abs(sum(result) - 1) < 1e-14
    return (result[0], result[1], result[3])


def fourier_average(dot, variance, covariance):
    # Each probability is a polynomial of degree <= 1 in each angle's
    # integer Fourier frequency. Integrate those coefficients analytically.
    nodes = [2 * math.pi * j / 5 for j in range(5)]
    grid = [(a, b, probabilities(a, b, dot)) for a in nodes for b in nodes]
    prob = [0j] * 3
    deriv = [0j] * 3
    for k in (-1, 0, 1):
        for l in (-1, 0, 1):
            weight = math.exp(-variance * (k*k + l*l) / 2 - covariance*k*l)
            for j in range(3):
                coeff = sum(values[j] * cmath.exp(-1j * (k*a + l*b))
                            for a, b, values in grid) / len(grid)
                prob[j] += weight * coeff
                deriv[j] -= k*l * weight * coeff
    assert max(abs(x.imag) for x in prob + deriv) < 1e-13
    return [x.real for x in prob], [x.real for x in deriv]


def success(p, q):
    return 0.5 + sum(abs(a - b) for a, b in zip(p, q)) / 4


def check_native_channel(alpha, beta, dot):
    """Average the full unitary's Pauli coefficient Gram over a rotation design."""
    normal = math.sqrt(1 - dot**2)
    ab = multiply(rotate(beta, normal, dot), rotate(alpha, 0, 1))
    ba = multiply(rotate(beta, 0, 1), rotate(alpha, normal, dot))
    components = []
    for order_sign in (1, -1):
        (a, b), (c, d) = [[(ab[i][j] + order_sign * ba[i][j]) / 2
                           for j in range(2)] for i in range(2)]
        components.append([(a+d)/2, (b+c)/2, (c-b)/(2j), (a-d)/2])
    gram = [[0j]*8 for _ in range(8)]
    count = 0
    for perm in itertools.permutations(range(3)):
        inversions = sum(perm[i] > perm[j] for i in range(3) for j in range(i+1, 3))
        for signs in itertools.product((-1, 1), repeat=3):
            if (-1)**inversions * math.prod(signs) != 1:
                continue
            coeff = []
            for val in components:
                coeff += [val[0]] + [signs[i]*val[1+perm[i]] for i in range(3)]
            for i in range(8):
                for j in range(8):
                    gram[i][j] += coeff[i] * coeff[j].conjugate()
            count += 1
    returned, plus, minus = probabilities(alpha, beta, dot)
    diag = [returned] + [plus/3]*3 + [0] + [minus/3]*3
    assert count == 24
    assert max(abs(gram[i][j]/count - (diag[i] if i == j else 0))
               for i in range(8) for j in range(8)) < 1e-13


def main():
    log2 = math.log(2)
    v, c = 2 * log2, -log2
    p, dp = fourier_average(0.5, v, c)
    exact_p = [Fraction(n, 256) for n in (165, 48, 43)]
    exact_dp = [Fraction(n, 256) for n in (-35, 48, -13)]
    assert max(abs(x-y) for x, y in zip(p + dp, exact_p + exact_dp)) < 1e-13
    info = sum(d*d / q for d, q in zip(exact_dp, exact_p))
    binary = exact_dp[1]**2 / (exact_p[1] * (1 - exact_p[1]))
    assert binary == Fraction(3, 13)
    print(f"Covariance FI: three flags {float(info):.10f}; one flag {binary}.")
    print(f"Ratio to certified adaptive cap: {float(info)/0.13833:.8f}.")
    for width, expected in [(log2/2, 0.5662912607362388), (log2, 0.640625)]:
        left, _ = fourier_average(0.5, v, c - width)
        right, _ = fourier_average(0.5, v, c + width)
        achieved = success(left, right)
        assert abs(achieved - expected) < 1e-13
        ceiling = (1 + math.sinh(width)*math.sqrt(0.10501)) / 2
        assert achieved > ceiling
        print(f"Finite linewidth success: {achieved:.8f}; ordinary <= {ceiling:.8f}.")
    negative, _ = fourier_average(0, v, -log2)
    positive, _ = fourier_average(0, v, log2)
    assert abs(negative[1] - 1/8) < 1e-13
    assert abs(positive[1] - 7/32) < 1e-13
    assert abs(success(negative, positive) - 35/64) < 1e-13
    print("Orthogonal axes, two carrier aliases: one-pair success 35/64.")
    z = math.exp(-v)*math.sinh(log2)
    for dot in (-1, -.77, -.18, 0, .37, .92, 1):
        check_native_channel(.83, -1.72, dot)
        check_native_channel(-1.16, .25, dot)
        neg, _ = fourier_average(dot, v, -log2)
        pos, _ = fourier_average(dot, v, log2)
        distance = sum(abs(a-b) for a, b in zip(pos, neg)) / 2
        assert abs(distance - (1+abs(dot))*z/2) < 1e-13
        if abs(dot) < 1:
            assert distance > abs(dot)*z
    print("Native routed Pauli channel and noncollinear sign advantage verified.")


if __name__ == "__main__":
    main()
