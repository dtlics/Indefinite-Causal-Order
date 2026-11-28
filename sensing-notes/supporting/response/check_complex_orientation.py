"""Checks for estimation of the complex fourfold orientational moment.

Run with standard-library Python 3. Each fresh order control receives the
phase gate diag(1,exp(i phi)) with E exp(i phi) = x+i y. This program
computes probabilities by applying the actual gates to state vectors before
averaging. No quantum-channel or matrix-library routines are required.
"""

from cmath import exp
from itertools import product
from math import cos, pi, sin, sqrt


def close(actual, expected, tolerance=2e-10):
    assert abs(actual - expected) <= tolerance, (actual, expected)


def inner(a, b):
    return sum(x.conjugate() * y for x, y in zip(a, b))


def phase_source(z):
    # Each entry is (exp(i phi), probability). Near the center a common
    # four-point alphabet avoids changing the support of the source.
    if max(abs(z.real), abs(z.imag)) <= 0.5:
        return tuple((phase, (1 + 2 * (z * phase.conjugate()).real) / 4)
                     for phase in (1, 1j, -1, -1j))
    radius = abs(z)
    assert radius <= 1
    axis = z / radius
    return ((axis, (1 + radius) / 2), (-axis, (1 - radius) / 2))


def check_fourier():
    for n in range(1, 6):
        signs = tuple((-1)**i for i in range(n))
        low = tuple(int(s == -1) for s in signs)
        high = tuple(1 - b for b in low)
        gate_coefficient = program_coefficient = 0j
        for phases in product((1, 1j, -1, -1j), repeat=n):
            harmonic = 1
            amplitude_low = amplitude_high = 2 ** (-n / 2)
            for phase, s, b, c in zip(phases, signs, low, high):
                harmonic *= phase**s
                amplitude_low *= phase**b
                amplitude_high *= phase**c
            gate_p = (1 + harmonic.imag) / 2
            # Effect I/2 plus off-diagonal entries -i/2 and +i/2.
            # Its eigenvalues in the indicated two-state block are 0 and 1.
            program_p = 0.5 + (-1j * amplitude_high * amplitude_low.conjugate()).real
            close(program_p, 0.5 + harmonic.imag / 2**n)
            gate_coefficient += gate_p * harmonic.conjugate() / 4**n
            program_coefficient += program_p * harmonic.conjugate() / 4**n
        close(gate_coefficient, -1j / 4)
        close(program_coefficient, -1j / 2**(n + 1))
        # Any valid effect has |M_low,high| <= 1/2 by ||M-I/2|| <= 1/2.
        close(abs(gate_coefficient / program_coefficient), 2**(n - 1))


def matrix_product(a, b):
    return [[sum(u * v for u, v in zip(row, col)) for col in zip(*b)] for row in a]


def two_programs(z):
    tau = ((0.5, z.conjugate() / 2), (z / 2, 0.5))
    return [[tau[i // 2][j // 2] * tau[i % 2][j % 2] for j in range(4)] for i in range(4)]


def check_binary_chirality():
    c, b = 3 / 4, 1 / 4
    plus, minus = complex(c, b), complex(c, -b)
    coherent = []
    for z in (plus, minus):
        source = phase_source(z)
        close(sum(weight * phase for phase, weight in source), z)
        p = sum(w * v * (1 + (s * t).imag) / 2
                for s, w in source for t, v in source)
        close(p, (1 + (z**2).imag) / 2)
        coherent.append(p)
    close(coherent[0] - coherent[1], 3 / 8)

    positive, negative = two_programs(plus), two_programs(minus)
    delta = [[positive[i][j] - negative[i][j] for j in range(4)] for i in range(4)]
    square = matrix_product(delta, delta)
    cube = matrix_product(square, delta)
    scale = b * sqrt(1 + c**2)
    # Hermitian, traceless, Delta^3=scale² Delta and Tr(Delta²)=2 scale²
    # certify eigenvalues +scale,-scale,0,0, giving TV=scale.
    close(sum(delta[i][i] for i in range(4)), 0)
    close(sum(square[i][i] for i in range(4)), 2 * scale**2)
    for i, j in product(range(4), repeat=2):
        close(delta[i][j], delta[j][i].conjugate())
        close(cube[i][j], scale**2 * delta[i][j])
    close(scale, 5 / 16)


def measurement():
    kets = []
    for theta in (0, 2 * pi / 3, 4 * pi / 3):
        kets.append((exp(-1j * theta) / sqrt(3), 1 / sqrt(6),
                     1 / sqrt(6), exp(1j * theta) / sqrt(3)))
    kets.append((0, 1 / sqrt(2), -1 / sqrt(2), 0))
    for i, j in product(range(4), repeat=2):
        close(inner(kets[i], kets[j]), int(i == j))
    return kets


def probabilities(a, z, kets):
    e, m = sqrt(a / 2), sqrt((1 - a) / 2)
    result = [0.] * 4
    source = phase_source(z)
    for (s, w), (t, v) in product(source, repeat=2):
        state = (e, m * t, m * s, e * s * t)
        for k, ket in enumerate(kets):
            result[k] += w * v * abs(inner(ket, state))**2
    close(sum(result), 1)
    return result


def check_center(a, kets):
    step = 2 ** -15
    center = probabilities(a, 0j, kets)
    gradient = []
    for axis in (1, 1j):
        right = probabilities(a, step * axis, kets)
        left = probabilities(a, -step * axis, kets)
        gradient.append([(v - w) / (2 * step) for v, w in zip(right, left)])
    for j, theta in enumerate((0, 2 * pi / 3, 4 * pi / 3)):
        close(center[j], (1 + a) / 6)
        factor = 4 * sqrt(a * (1 - a) / 2) / 3
        close(gradient[0][j], factor * cos(theta))
        close(gradient[1][j], factor * sin(theta))
    close(center[-1], (1 - a) / 2)
    close(gradient[0][-1], 0)
    close(gradient[1][-1], 0)

    fisher = [[sum(dx * dy / p for dx, dy, p in zip(row, col, center))
               for col in gradient] for row in gradient]
    trace = 16 * a * (1 - a) / (1 + a)
    close(fisher[0][0], trace / 2)
    close(fisher[1][1], trace / 2)
    close(fisher[0][1], 0)
    # The estimator F^-1 times the score is locally unbiased at the center.
    estimates = [[2 * d / (p * trace) for d, p in zip(row, center)] for row in gradient]
    for i, j in product(range(2), repeat=2):
        close(sum(y * d for y, d in zip(estimates[i], gradient[j])), int(i == j))
    for values in estimates:
        close(sum(p * y for p, y in zip(center, values)), 0)
    mse = sum(p * (x*x + y*y) for p, x, y in zip(center, *estimates))
    close(mse, 4 / trace)
    return trace, mse


def check_program_bound():
    # Refining a triplet effect into pure states can only increase its FI.
    # Write p0 for its population on the symmetric middle basis vector.
    # On each such vector the squared equatorial spin length is at most
    # 4 p0 (1-p0). A POVM's trace-weighted average p0 is exactly 1/3.
    for i in range(101):
        p0 = i / 100
        tangent = 8 / 9 + (4 / 3) * (p0 - 1 / 3)
        close(tangent - 4 * p0 * (1 - p0), 4 * (p0 - 1 / 3)**2)
    # Singlet outcomes carry no derivative, triplet probability is 3/4.
    close(4 * (3 / 4) * (8 / 9), 8 / 3)


if __name__ == "__main__":
    check_fourier()
    check_binary_chirality()
    check_program_bound()
    kets = measurement()
    program, program_mse = check_center(0.5, kets)
    entangled, entangled_mse = check_center(sqrt(2) - 1, kets)
    close(program, 8 / 3)
    close(entangled, 16 * (3 - 2 * sqrt(2)))
    close(entangled_mse, (3 + 2 * sqrt(2)) / 4)
    assert entangled > program and entangled_mse < program_mse
    print(f"Center, independent programs: trace F = {program:.9f}, MSE = {program_mse:.9f}")
    print(f"Center, entangled controls:   trace F = {entangled:.9f}, MSE = {entangled_mse:.9f}")
    print("Mixed chiral pair: coherent TV = 3/8, two-program TV = 5/16.")
    print("Full Fourier coefficients, phase-gate probabilities and local score estimators verified.")
