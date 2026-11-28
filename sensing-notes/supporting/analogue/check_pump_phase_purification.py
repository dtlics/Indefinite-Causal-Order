"""Check the chronological two-squeezer receiver with a thermal purification.

Run with Python's standard library. Each packet makes one visit to each
squeezer. The uniformly random common pump phase is refreshed for every packet.
"""

from cmath import exp as cexp
from math import comb, fsum, isclose, pi, sin, sqrt


def parameters(gain, occupation, epsilon):
    # z=G-(G-1)exp(i epsilon). Write its real increment and |v|² using
    # sin²(epsilon/2), so weak kicks avoid subtraction near unity.
    sine_half = sin(epsilon / 2)
    z = complex(1 + 2 * (gain - 1) * sine_half**2, -(gain - 1) * sin(epsilon))
    generated = 4 * gain * (gain - 1) * sine_half**2
    initial_vacuum = 1 / (1 + occupation)
    h = initial_vacuum + generated
    q = generated / h
    # f is the normalized root fidelity of the k=0 conditional states.
    f = h / abs((z - 1) * (z + 1) + initial_vacuum)
    return z, q, f


def tagged_success(packets, q, f, last_count=14):
    """Collectively measure the retained idlers and purifiers after counting the signals."""
    weights = [comb(packets + k - 1, k) * (1 - q)**packets * q**k
               for k in range(last_count + 1)]
    # For the cases below bound the omitted negative-binomial tail by a
    # geometric series. Each successive ratio is no larger than the first.
    ratio = q * (packets + last_count) / (last_count + 1)
    assert ratio < 1
    tail_bound = weights[-1] * ratio / (1 - ratio)
    assert tail_bound < 1e-30
    return (1 + fsum(w * sqrt(1 - f**(2 * (packets + k)))
                     for k, w in enumerate(weights))) / 2


def fock_check(gain, occupation, epsilon, last_occupation=48000, last_count=6):
    """Independent amplitude sum with both pump signs; retain all phases in each k sector."""
    z, q, f = parameters(gain, occupation, epsilon)
    lam = occupation / (occupation + 1)
    # An arbitrary common pump phase multiplies all amplitudes in a given
    # k sector by the same phase. Set it to a nonzero value as a check.
    common = cexp(0.731j)
    v = sqrt(gain * (gain - 1)) * (1 - cexp(1j * epsilon))
    plus_step = common * v / z
    minus_step = common * v.conjugate() / z.conjugate()
    plus_zero = sqrt(1 - lam) / z
    minus_zero = plus_zero.conjugate()
    n_step = sqrt(lam) / z
    norms_plus = [0.0] * (last_count + 1)
    norms_minus = [0.0] * (last_count + 1)
    overlaps = [0j] * (last_count + 1)
    for n in range(last_occupation + 1):
        plus, minus = plus_zero, minus_zero
        for k in range(last_count + 1):
            positive, negative = abs(plus)**2, abs(minus)**2
            # With n known and k measured, each conditional optical output
            # is the same number ray |k,n+k>. The pair of phases is global.
            assert isclose(positive, negative, rel_tol=1e-14, abs_tol=1e-24)
            norms_plus[k] += positive
            norms_minus[k] += negative
            overlaps[k] += minus.conjugate() * plus
            factor = sqrt((n + k + 1) / (k + 1))
            plus *= factor * plus_step
            minus *= factor * minus_step
        plus_zero *= n_step
        minus_zero *= n_step.conjugate()
    assert lam**(last_occupation + 1) < 2e-21
    for k, (plus, minus, inner) in enumerate(zip(norms_plus, norms_minus, overlaps)):
        predicted = (1 - q) * q**k
        assert isclose(plus, predicted, rel_tol=5e-11)
        assert isclose(minus, predicted, rel_tol=5e-11)
        assert isclose(abs(inner), predicted * f**(k + 1), rel_tol=1e-10)
    # Roots-of-unity averaging implements the common-phase twirl on the
    # displayed k range, removing each k≠k' element for an unpurified tag.
    phases = [cexp(2j * pi * j / 17) for j in range(17)]
    for delta in range(-last_count, last_count + 1):
        assert abs(sum(root**delta for root in phases) / len(phases) - (delta == 0)) < 1e-14


def main():
    gain, occupation, epsilon = 2, 1000, 0.001
    _, q, f = parameters(gain, occupation, epsilon)
    p0 = 1 - q
    vac_bias = sqrt(1 - f**2)
    p_conditional = (1 + vac_bias) / 2
    p_abort = (1 + p0 * vac_bias) / 2
    one = tagged_success(1, q, f)
    two = tagged_success(2, q, f)
    assert isclose(p0, 0.9980020001621753, abs_tol=5e-13, rel_tol=0)
    assert isclose(f, 0.447750561214969, abs_tol=5e-13, rel_tol=0)
    assert isclose(p_conditional, 0.947079253301828, abs_tol=5e-13, rel_tol=0)
    assert isclose(p_abort, 0.946185989026236, abs_tol=5e-13, rel_tol=0)
    assert isclose(one, 0.947164739406905, abs_tol=5e-13, rel_tol=0)
    assert isclose(two, 0.989881324560180, abs_tol=5e-13, rel_tol=0)
    direct_two = (1 + fsum((1 - q)**2 * q**(j + k) * sqrt(1 - f**(2 * (2 + j + k)))
                          for j in range(12) for k in range(12))) / 2
    assert isclose(direct_two, two, abs_tol=2e-15, rel_tol=0)
    fock_check(gain, occupation, epsilon)
    print(f"Vacuum signal probability {p0:.12f}, conditional root fidelity {f:.12f}")
    print(f"Vacuum conditional success {p_conditional:.12f}, fair abort success {p_abort:.12f}")
    print(f"All signal counts, joint conditional measurement: one {one:.12f}, two {two:.12f}")
    print("A classical initial-number tag gives identical outputs for these two signs "
          "in the unmodified chronological circuit after common-phase averaging.")

    # Even if an external phase reference preserved coherence across k, the
    # k>0 terms could cancel at most their total weight in the pure overlap.
    worst_overlap = max(0.0, p0 * f - q)
    untagged_ceiling = (1 + sqrt(1 - worst_overlap**2)) / 2
    assert one < untagged_ceiling < 0.95 < two
    print(f"One-specimen success upper bound for this circuit with known phase: "
          f"{untagged_ceiling:.12f}")
    for n in (1032, 1033):
        _, q_n, f_n = parameters(gain, n, epsilon)
        success = tagged_success(1, q_n, f_n)
        assert (success >= 0.95) == (n == 1033)
        print(f"Mean initial occupation {n}, all-count one-specimen success {success:.12f}")


if __name__ == "__main__":
    main()
