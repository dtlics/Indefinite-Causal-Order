"""Check the four-sector spin example using Python 3 and its standard library.

Time is in units of 1/omega. X_theta has lower-left entry exp(i theta).
Spectral weights use the transform integral exp(+i nu t) C(t) dt/(2 pi).
The raw-trial classifier counts erasures and randomizes at likelihood ties.
"""

import cmath
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import product
from math import comb, pi


I = ((1, 0), (0, 1))
THETA = tuple(pi / 4 + j * pi / 2 for j in range(4))
SIGN = (1, -1, 1, -1)


def mul(a, b):
    return tuple(tuple(sum(x * y for x, y in zip(row, col))
                       for col in zip(*b)) for row in a)


def adjoint(a):
    return tuple(tuple(x.conjugate() for x in col) for col in zip(*a))


def spin_flip(theta, time):
    phase = cmath.exp(1j * (theta - time))
    return ((0, phase.conjugate()), (phase, 0))


def expect(operator, polarization):
    return ((1 + polarization) * operator[0][0]
            + (1 - polarization) * operator[1][1]) / 2


def close(a, b, tolerance=2e-12):
    assert abs(a - b) < tolerance, (a, b)


def order_word(order, first_count, second_count):
    return (order[0],) * first_count + (order[1],) * second_count


def chronological_harmonics():
    # In an even spin-flip word the angular exponent alternates sign. Each
    # contiguous B block contributes by parity alone, independent of dwell times.
    # Traversal is along the ket and then backward along the bra.
    harmonics = set()
    for order in ("AB", "BA"):
        for a, b, c, d in product(range(5), repeat=4):
            word = order_word(order, a, b) + order_word(order, c, d)[::-1]
            if len(word) % 2:
                continue  # Off-diagonal, with zero trace in every sector.
            k = sum((-1)**i for i, port in enumerate(word) if port == "B")
            assert abs(k) <= 1
            harmonics.add(k)
    assert harmonics == {-1, 0, 1}
    for k in harmonics:
        close(sum(u * cmath.exp(1j * k * th) for u, th in zip(SIGN, THETA)), 0)
    for j, th in enumerate(THETA):
        close(cmath.exp(2j * th), 1j * SIGN[j])


def history(order, n, m, theta, times):
    result = I
    for port, count, grid in zip(order, (n, m), times):
        for time in grid[:count]:
            pulse = spin_flip(0 if port == "A" else theta, time)
            result = mul(pulse, result)
    return result


def verify_grams(m, lam):
    # Each branch has its own nonuniform clock times within each window.
    bra_times = ((0.03, 0.16, 0.31), (0.94, 1.06, 1.32))
    ket_times = ((0.05, 0.19, 0.28), (0.87, 1.14, 1.28))
    lengths = tuple(product(range(4), repeat=2))
    for order in ("AB", "BA"):
        bra = {n: [history(order, *n, th, bra_times) for th in THETA] for n in lengths}
        ket = {n: [history(order, *n, th, ket_times) for th in THETA] for n in lengths}
        for p, q in product(lengths, repeat=2):
            products = [mul(adjoint(b), a) for b, a in zip(bra[p], ket[q])]
            thermal = sum(expect(op, m) for op in products) / 4
            perturbed = sum(expect(op, m + lam * u)
                            for op, u in zip(products, SIGN)) / 4
            close(thermal, perturbed)


def verify_switch(m, lam):
    for time in (0., 0.29, 1.73, 5.19):
        fringe = 0j
        for th, u in zip(THETA, SIGN):
            late_b = mul(spin_flip(th, time), spin_flip(0, 0))
            late_a = mul(spin_flip(0, time), spin_flip(th, 0))
            relative = mul(adjoint(late_b), late_a)
            close(relative[0][0], cmath.exp(2j * th))
            close(relative[1][1], cmath.exp(-2j * th))
            fringe += expect(relative, m + lam * u) / 4
        close(fringe, 1j * lam)


def verify_finite_pulses():
    """Independent lab-frame finite SU(2) pulses, arbitrary free evolution."""
    for flip, spin_phase, transverse_phase, delay in product(
            (.2,.6,.98,1.), (.1,1.4), (.3,2.1), (0.,.87,3.)):
        a = (1-flip)**.5 * cmath.exp(1j*spin_phase)
        b = flip**.5 * cmath.exp(1j*transverse_phase)
        def pulse(theta):
            entry = b * cmath.exp(-1j*theta)
            return ((a, entry), (-entry.conjugate(), a.conjugate()))
        f = cmath.exp(-.5j*delay)
        free = ((f,0),(0,f.conjugate()))
        for lam in (0.,.4):
            fringe = 0j
            for theta, u in zip(THETA, SIGN):
                early_a = mul(pulse(theta), mul(free, pulse(0)))
                early_b = mul(pulse(0), mul(free, pulse(theta)))
                fringe += expect(mul(adjoint(early_a), early_b), -.5+lam*u)/4
            close(fringe.imag, lam * flip**2)


def verify_spectra(m, lam):
    # Evaluate the correlators in the time domain and Fourier transform one
    # exact period. These spin operators have only harmonics +1 and -1.
    period = 16
    bw_minus = wb_plus = 0j
    for j in range(period):
        time = 2 * pi * j / period
        bw = wb = 0j
        for th, u in zip(THETA, SIGN):
            def w(t):
                a, b = spin_flip(0, t), spin_flip(th, t)
                return mul(mul(a, b), a)

            close(w(time)[1][0], spin_flip(-th, time)[1][0])
            bw += expect(mul(spin_flip(th, time), w(0)), m + lam * u) / 4
            wb += expect(mul(w(time), spin_flip(th, 0)), m + lam * u) / 4
        bw_minus += cmath.exp(-1j * time) * bw / period
        wb_plus += cmath.exp(1j * time) * wb / period
    ratio = (1 + m) / (1 - m)
    close(bw_minus, -1j * lam / 2)
    close(wb_plus, 1j * lam / 2)
    close(bw_minus - ratio * wb_plus, -1j * lam * (1 + ratio) / 2)


def conditional_errors(n, contrast):
    """Exact ML decision for R retained shots with K positive scores.

    The alternative likelihood divided by the null likelihood is
    (1+contrast)^K (1-contrast)^(R-K). Under both models the same raw
    shot is erased with probability 1/5.
    """
    plus = contrast.denominator + contrast.numerator
    minus = contrast.denominator - contrast.numerator
    denom = contrast.denominator
    total0 = total1 = 0
    # Null raw weights (positive, negative, erased) are (2,2,1)/5.
    # Alternative weights are (2*plus,2*minus,denom)/(5*denom).
    for r in range(n + 1):
        placements = comb(n, r)
        null_weight = placements * 2**r
        alt_weight = null_weight * denom**(n - r)
        threshold = denom**r
        for k in range(r + 1):
            numerator = plus**k * minus**(r - k)
            twice_guess1 = 2 if numerator > threshold else int(numerator == threshold)
            multiplicity = comb(r, k)
            total0 += multiplicity * null_weight * twice_guess1
            total1 += multiplicity * alt_weight * numerator * (2 - twice_guess1)
    return F(total0, 2 * 5**n), F(total1, 2 * (5 * denom)**n)


def first_ml_budget(lam, expected_budget):
    contrast = F(9, 10) * lam
    for n in range(1, expected_budget + 1):
        errors = conditional_errors(n, contrast)
        if max(errors) <= F(1, 20):
            assert n == expected_budget
            return n, tuple(map(float, errors))
    raise AssertionError("The predicted error target was not reached")


def verify_biased_sign(m, lam, expected_lower):
    """Classical genie reveals (u,z) on a fraction b of fresh packets.

    The complementary rates have a fair independent sign, hence identical
    ordered combs. The genie gives more information than an ordered receiver,
    including when it keeps a quantum memory between packets.
    """
    bias = F(1, 20)
    for signed_bias in (bias, -bias):
        fringe = 0j
        for u, r in product((-1, 1), repeat=2):
            sign_prob = (1 + signed_bias * r) / 2
            deterministic = int(r == (1 if signed_bias > 0 else -1))
            assert sign_prob == (1 - bias) / 2 + bias * deterministic
            th = u * pi / 4 + (pi if r == -1 else 0)
            close(spin_flip(th, 0)[1][0], r * spin_flip(u * pi / 4, 0)[1][0])
            a, b = spin_flip(0, 0), spin_flip(th, 0)
            relative = mul(adjoint(mul(b, a)), mul(a, b))
            fringe += float(sign_prob / 2) * expect(relative, float(m + lam * u))
        close(fringe, 1j * float(lam))

    def dec(x):
        return Decimal(x.numerator) / Decimal(x.denominator)

    with localcontext() as ctx:
        ctx.prec = 75
        # Joint distributions P(u,z) under each specimen ensemble.
        affinity = Decimal(0)
        for u, z in product((-1, 1), repeat=2):
            joint_null = (1 + z * m) / 4
            joint_alt = (1 + z * (m + lam * u)) / 4
            affinity += dec(joint_null * joint_alt).sqrt()
        raw_affinity = 1 - dec(bias) * (1 - affinity)
        # Equal-prior error <= 5% requires TV >= 0.9, while TV^2 <= 1-F^2.
        squared_limit = Decimal("0.19")
        assert raw_affinity ** (2 * (expected_lower - 1)) > squared_limit
        assert raw_affinity ** (2 * expected_lower) <= squared_limit
        print(f"  full-state affinity={affinity:.11f}  bias={float(bias):.2f}"
              f"  ordered packets required >= {expected_lower}")


if __name__ == "__main__":
    chronological_harmonics()
    verify_finite_pulses()
    examples = ((F(-1, 5), F(3, 5), F(2, 3), 43, 297),
                (F(-1, 2), F(2, 5), F(1, 3), 102, 500))
    for m, lam, ratio, expected, expected_lower in examples:
        assert (1 + m) / (1 - m) == ratio
        assert all(abs(m + lam * u) <= 1 for u in SIGN)
        for strength in (F(0), lam):
            verify_grams(float(m), float(strength))
            verify_switch(float(m), float(strength))
            verify_spectra(float(m), float(strength))
        n, (alpha, beta) = first_ml_budget(lam, expected)
        print(f"m={float(m):.1f}  lambda={float(lam):.1f}  Gibbs ratio={ratio}"
              f"  first ML budget={n}  false positive={alpha:.9f}  false negative={beta:.9f}")
        verify_biased_sign(m, lam, expected_lower)
    finite = conditional_errors(109, F(9,10)*F(2,5)*F(49,50)**2)
    assert max(finite) < F(1,20)
    print("109 raw trials with 98% pulse transfer: " + ", ".join(f"{float(e):.9f}" for e in finite))
    print("Chronological histories, switched phase, KMS weights, raw errors and biased signs verified.")
