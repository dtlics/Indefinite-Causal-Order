"""Check weak mechanical sign discrimination with destructive flagged loss.

Run with Python and NumPy. A packet has one early and one late kick.
Each launched packet counts, including packets in discarded fixed-length blocks.
Bayes errors use equal priors and a fair decision on a tied majority.
"""

from fractions import Fraction
from itertools import permutations, product
from math import asin, ceil, cos, exp, expm1, factorial, fsum, lcm, lgamma, log, log1p, pi, prod, sin, sqrt

import numpy as np


def majority_error(shots, bias):
    """Binomial left tail with fair ties. Even shot counts equal the prior odd count."""
    if shots == 0 or bias == 0:
        return 0.5
    if bias == 1:
        return 0.0
    k = (shots + 1) // 2
    n = 2 * k - 1
    p = (1 + bias) / 2
    # Start at the largest mass in the error tail, then sum toward zero.
    log_center = lgamma(n + 1) - lgamma(k) - lgamma(k + 1) + (k - 1) * log(p) + k * log1p(-p)
    mass = exp(log_center)
    total = mass
    for j in range(k - 1, 0, -1):
        mass *= j * (1 - p) / ((n - j + 1) * p)
        total += mass
        if mass < total * 1e-17:
            break
    return total


def flagged_error(shots, survival, bias):
    """Exact finite-binomial expression evaluated numerically, conditioned on survivors."""
    if survival == 1:
        return majority_error(shots, bias)
    if survival == 0:
        return 0.5
    mode = int((shots + 1) * survival)
    weights = [1.0] * (shots + 1)
    for j in range(mode, 0, -1):
        weights[j - 1] = weights[j] * j * (1 - survival) / ((shots - j + 1) * survival)
    for j in range(mode, shots):
        weights[j + 1] = weights[j] * (shots - j) * survival / ((j + 1) * (1 - survival))
    return fsum(w * majority_error(j, bias) for j, w in enumerate(weights)) / fsum(weights)


def first_majority(bias, target):
    """Smallest odd shot count whose majority error is at most target."""
    left, right = 0, 1
    while majority_error(2 * right - 1, bias) > target:
        right *= 2
    while right - left > 1:
        mid = (left + right) // 2
        if majority_error(2 * mid - 1, bias) > target:
            left = mid
        else:
            right = mid
    return 2 * right - 1


def switch_chord(chi, visibility):
    """Endpoint-coin bias for the two possible single-packet channels."""
    log_r = log(visibility) - chi
    r = exp(log_r)
    x, signal = r * cos(chi), r * sin(chi)
    y = sqrt(-expm1(2 * log_r) + signal**2)
    t = signal / y
    endpoints = np.array([x + 1j * y, x - 1j * y])
    np.testing.assert_allclose(abs(endpoints), 1, atol=2e-15)
    for sign in (-1, 1):
        coin = (1 + sign * t * np.array([1, -1])) / 2
        np.testing.assert_allclose(coin @ endpoints, r * np.exp(1j * sign * chi),
                                   atol=2e-15)
    return t


def check_flag_likelihood():
    # Explicit observation strings over the two endpoint values and one erasure.
    eta, t = 0.73, 0.39
    p = np.array([eta * (1 + t) / 2, eta * (1 - t) / 2, 1 - eta])
    minus = p[[1, 0, 2]]
    for shots in range(1, 6):
        direct = sum(min(np.prod(p[list(word)]), np.prod(minus[list(word)])) / 2
                     for word in product(range(3), repeat=shots))
        np.testing.assert_allclose(flagged_error(shots, eta, t), direct, atol=2e-15)


def check_switch_gauge(r, eta):
    """Explicit Kraus derivative for phase angle, before integrating from -chi to +chi."""
    q = eta * r**2
    z = np.diag([1.0, -1.0])
    embed = np.eye(3, 2)
    erase = np.eye(3)[:, 2:3]
    kraus = np.array([sqrt(eta * (1 + r) / 2) * embed,
                      sqrt(eta * (1 - r) / 2) * embed @ z,
                      sqrt(1 - eta) * erase @ np.array([[1.0, 0]]),
                      sqrt(1 - eta) * erase @ np.array([[0, 1.0]])])
    gauge = np.zeros((4, 4))
    gauge[0, 1] = gauge[1, 0] = sqrt(1 - r**2) / (2 * (1 - q))
    gauge[2, 2] = 1 / (2 * (1 - q))
    gauge[3, 3] = -gauge[2, 2]
    derivative = -1j * kraus @ z / 2 + 1j * np.einsum("ij,jab->iab", gauge, kraus)
    np.testing.assert_allclose(sum(k.T.conj() @ dk for k, dk in zip(kraus, derivative)),
                               np.zeros((2, 2)), atol=2e-12)
    np.testing.assert_allclose(sum(dk.T.conj() @ dk for dk in derivative),
                               np.eye(2) * q / (4 * (1 - q)), rtol=2e-12)


def log_affinity(survival, bias):
    """Log affinity of the two ternary laws. Rationalize 1-sqrt(1-bias^2)."""
    deficit = survival * bias**2 / (1 + sqrt(1 - bias**2))
    return log1p(-deficit)


def ordinary_gram(chi, h):
    labels = list(product(range(2), repeat=2))
    return np.array([
        [h**(abs(n - u) + abs(m - v)) * np.exp(0.5j * chi * (n + u) * (m - v))
         for u, v in labels] for n, m in labels])


def ordinary_threshold(chi, h):
    """Largest singular value after separating even and odd late-port parity."""
    edges = np.array([[1, h], [h, 1]])
    angles = chi * np.array([[0, 0.5], [0.5, 1]])
    plus = np.linalg.cholesky(edges * (1 + h * np.cos(angles)))
    minus = np.linalg.cholesky(edges * (1 - h * np.cos(angles)))
    link = edges * (h * np.sin(angles))
    partial = np.linalg.solve(plus, link)
    normalized = np.linalg.solve(minus, partial.T).T
    t = np.linalg.svd(normalized, compute_uv=False)[0]
    gram = ordinary_gram(chi, h)
    for factor, positive in [(1.00001, True), (0.99999, False)]:
        endpoint = gram.real + 1j * gram.imag / (factor * t)
        assert (np.linalg.eigvalsh(endpoint)[0] > 0) == positive
    return float(t)


def certify_rounded_endpoint():
    """Verify PSD at t=.00411 using rational Taylor polynomials and all leading minors."""
    F = Fraction
    t = F(411, 100000)
    h = sum((-F(1, 200))**k / factorial(k) for k in range(9)) / 5
    plus, minus, link = [], [], []
    for n in range(2):
        rows = [[], [], []]
        for u in range(2):
            angle = F(n + u, 100)
            c = sum((-1)**(k // 2) * angle**k / factorial(k) for k in range(0, 9, 2))
            s = sum((-1)**((k - 1) // 2) * angle**k / factorial(k) for k in range(1, 9, 2))
            edge = h**abs(n - u)
            rows[0].append(edge * (1 + h * c))
            rows[1].append(edge * (1 - h * c))
            rows[2].append(edge * h * s / t)
        plus.append(rows[0])
        minus.append(rows[1])
        link.append(rows[2])
    table = [plus[j] + link[j] for j in range(2)] + [link[j] + minus[j] for j in range(2)]
    # Every elementary Taylor remainder is <= .02^9 / 9!. Each entry uses
    # at most three factors of modulus <=1; 4/t safely covers their errors.
    # Four times that entry bound dominates the operator norm of the error.
    safety = F(1, 10**12)
    assert (16 / t) * F(1, 50)**9 / factorial(9) < safety
    for i in range(4):
        table[i][i] -= safety
    for size in range(1, 5):
        determinant = F(0)
        for order in permutations(range(size)):
            inversions = sum(order[i] > order[j] for i in range(size) for j in range(i + 1, size))
            determinant += (-1)**inversions * prod(table[i][order[i]] for i in range(size))
        assert determinant > 0


def rational_majority_bracket(n, bias):
    """Bound an odd binomial tail by directed integer recurrence relative to its mode."""
    assert n % 2
    p = (1 + bias) / 2
    a, b = p.numerator, p.denominator - p.numerator
    mode = (n + 1) * a // (a + b)
    unit = 10**35
    total_lo = total_hi = unit
    tail_lo = tail_hi = unit if mode <= n // 2 else 0
    for direction in (-1, 1):
        lo = hi = unit
        j = mode
        while 0 <= j + direction <= n:
            numerator, denominator = ((j * b, (n - j + 1) * a) if direction < 0
                                      else ((n - j) * a, (j + 1) * b))
            lo = lo * numerator // denominator
            hi = (hi * numerator + denominator - 1) // denominator
            j += direction
            total_lo += lo
            total_hi += hi
            if j <= n // 2:
                tail_lo += lo
                tail_hi += hi
    return Fraction(tail_lo, total_hi), Fraction(tail_hi, total_lo)


def certify_flagged_majority(length, shots, visibility, survival):
    """Upper-bound the block error by an exact ternary majority with a slightly smaller bias."""
    F = Fraction
    x = F(length, 50)
    sine = sum((-1)**((k - 1) // 2) * x**k / factorial(k) for k in range(1, 15, 2))
    damping = sum((-x)**k / factorial(k) for k in range(15))
    remainder = x**15 / factorial(15)
    bias_lower = visibility**length * (sine - remainder) * (damping - remainder)
    assert bias_lower > 0
    grid = 10**9
    degraded = F(int(grid * bias_lower), grid)
    eta = survival**length
    weights = (eta * (1 + degraded) / 2, 1 - eta, eta * (1 - degraded) / 2)
    denominator = lcm(*(w.denominator for w in weights))
    a, b, c = (int(w * denominator) for w in weights)
    # Coefficients of (c + b*x + a*x^2)^shots. Their index is the
    # observed sign sum plus shots. Logarithmic differentiation gives the recurrence.
    prev, curr = 0, c**shots
    left = 0
    for k in range(shots):
        left += curr
        numerator = b * (shots - k) * curr + a * (2 * shots - k + 1) * prev
        following, residue = divmod(numerator, c * (k + 1))
        assert residue == 0
        prev, curr = curr, following
    error_upper = F(2 * left + curr, 2 * denominator**shots)
    assert error_upper < F(1, 20)
    return float(error_upper)


def check_gaussian_simulator(chi, h):
    """Integrate the early Gaussian instrument and late controlled phase at each sign."""
    variance = -2 * log(h)
    independent = variance - chi**2 / (4 * variance)
    assert independent >= -1e-14
    nodes, weights = np.polynomial.hermite.hermgauss(72)
    normal = sqrt(2) * nodes
    weights = weights / sqrt(pi)
    # The derivative of a square-root Gaussian density is the amplitude times
    # the score below. Its cross term vanishes before any subsequent operation.
    for n in (0, 1):
        score = chi * n * normal / (2 * sqrt(variance))
        np.testing.assert_allclose(weights @ score, 0, atol=1e-14)
        np.testing.assert_allclose(weights @ score**2, chi**2 * n**2 / (4 * variance),
                                   atol=1e-15)
    labels = list(product(range(2), repeat=2))
    for sign in (-1, 1):
        target = ordinary_gram(sign * chi, h)
        for i, (n, m) in enumerate(labels):
            for j, (u, v) in enumerate(labels):
                # Complete the square in the product of early Kraus amplitudes.
                delta = (n - u) * chi
                y = sqrt(variance) * normal + sign * chi * (n + u) / 2
                early = exp(-delta**2 / (8 * variance) - independent * (n - u)**2 / 2)
                result = early * (weights @ np.exp(1j * (m - v) * y))
                np.testing.assert_allclose(result, target[i, j], atol=5e-14)


def main():
    chi, target, local_visibility = 0.02, 0.05, 0.2
    angle = asin(1 - 2 * target)
    h = local_visibility * exp(-chi / 4)
    check_flag_likelihood()
    for r, eta in [(0.96 * exp(-chi), 0.97), (0.72, 1), (1, 0.7), (0.95, 0.01)]:
        check_switch_gauge(r, eta)
    check_gaussian_simulator(chi, h)
    for visibility, eta in [(1, 1), (0.96, 0.97)]:
        r = visibility * exp(-chi)
        t = switch_chord(chi, visibility)
        print(f"Switch v={visibility:g}, eta={eta:g}: endpoint bias {t:.10f}, "
              f"single-packet Y bias {r * sin(chi):.10f}")
    order_bias = ordinary_threshold(chi, h)
    order_coin_packets = first_majority(order_bias, target)
    certify_rounded_endpoint()
    rounded = Fraction(411, 100000)
    certified_floor = 160165
    lower, _ = rational_majority_bracket(certified_floor - 2, rounded)
    _, upper = rational_majority_bracket(certified_floor, rounded)
    assert lower > Fraction(1, 20) > upper
    variance = -2 * log(h)
    gaussian_floor = ceil(variance * angle**2 / chi**2)
    assert gaussian_floor == 10122
    print(f"Ordinary t*={order_bias:.10f}, endpoint-coin floor {order_coin_packets:,}, "
          f"Gaussian floor {gaussian_floor:,}")
    print(f"Certified finite ordinary floor at t=.00411: {certified_floor:,}")

    length, repeats = 39, 25
    ideal_bias = exp(-length * chi) * sin(length * chi)
    error = majority_error(repeats, ideal_bias)
    np.testing.assert_allclose(error, 0.0471488747342134, rtol=2e-13)
    print(f"Ideal switch {length} x {repeats} = {length * repeats} packets, "
          f"majority error {error:.10f}")
    ideal_upper = certify_flagged_majority(23, 33, Fraction(1), Fraction(1))
    print(f"Ideal switch 23 x 33 = 759 packets, certified error <= {ideal_upper:.10f}")

    visibility, eta, length = 0.96, 0.97, 6
    r = visibility * exp(-chi)
    q = eta * r**2
    ce_floor = ceil((1 - q) * angle**2 / (q * chi**2))
    assert ce_floor == 515
    survival = eta**length
    block_bias = r**length * sin(length * chi)
    log_bc = log_affinity(survival, block_bias)
    repeats = ceil(log(2 * target) / log_bc)
    assert repeats == 798
    upper = exp(repeats * log_bc) / 2
    exact = flagged_error(repeats, survival, block_bias)
    assert exact < upper < target < exp((repeats - 1) * log_bc) / 2
    print(f"Lossy switch {length} x {repeats} = {length * repeats:,} launches, "
          f"exact majority error {exact:.10f}, affinity upper {upper:.10f}, "
          f"adaptive channel-extension floor {ce_floor}")
    loss_upper = certify_flagged_majority(6, 469, Fraction(96, 100), Fraction(97, 100))
    assert flagged_error(469, survival, block_bias) <= loss_upper
    print(f"Lossy switch 6 x 469 = 2,814 launches, certified error <= {loss_upper:.10f}")

    # Small-chi tests cover fixed local loss and the joint limit lambda -> 1.
    for local in (0.01, 0.2, 0.8):
        weak = 1e-7
        denom = sqrt(1 - local**2)
        slope = local * (1 + 1 / denom) / (2 * denom)
        t = ordinary_threshold(weak, local * exp(-weak / 4))
        np.testing.assert_allclose(t / weak, slope, rtol=2e-6)
    # Matrix condition numbers increase near ideal routing. Use moderate chi
    # for the numerical check; V/chi = 1/2 identically when lambda=1.
    for weak in (0.02, 0.005):
        for local in (0.01, 0.95, 1.0):
            edge = local * exp(-weak / 4)
            check_gaussian_simulator(weak, edge)
            t = ordinary_threshold(weak, edge)
            print(f"chi={weak:g}, lambda={local:g}: ordinary t*={t:.8f}, "
                  f"Gaussian floor {ceil(-2 * log(edge) * angle**2 / weak**2):,}")
    weak = 1e-8
    np.testing.assert_allclose(switch_chord(weak, 1) / sqrt(weak / 2), 1, rtol=2e-8)
    np.testing.assert_allclose(switch_chord(weak, 0.96) / weak, 0.96 / sqrt(1 - 0.96**2),
                               rtol=2e-7)


if __name__ == "__main__":
    main()
