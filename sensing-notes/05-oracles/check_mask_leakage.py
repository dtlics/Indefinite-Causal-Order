"""Reproduce the moving-mask ordinary comparator and its calibration-record bound.

Run with standard Python 3.10+. All spectra and finite thresholds use exact arithmetic.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product


HALF = Fraction(1, 2)


def parity(value):
    return value.bit_count() % 2


def majority_three(first, second, third):
    return (first & second) | (first & third) | (second & third)


def check_moving_masks():
    # s is one of two moving sites and the candidate signal swaps the two masks.
    masks = (1, 4)
    hard_signal = masks[0] ^ masks[1]
    for first_port in ("A", "B"):
        histogram = []
        for signal in (0, hard_signal):
            values = [s ^ signal if first_port == "A" else s for s in masks]
            histogram.append(sorted(values))
        assert histogram[0] == histogram[1] == list(masks)

    # With n uniformly moving sites and exactly one flip, three ordinary A-then-B
    # Fourier readouts have an erroneous majority iff some chosen site repeats.
    for n in range(2, 10):
        label = (1 << (n - 1)) ^ 1
        wrong = 0
        for i, j, k in product(range(n), repeat=3):
            observed = majority_three(label ^ (1 << i), label ^ (1 << j), label ^ (1 << k))
            wrong += observed != label
        assert Fraction(wrong, n**3) == Fraction(3 * n - 2, n**2)


def check_nonlinear_pair():
    # f_h(x)=x3*x4 XOR h*(x1 XOR x2). The signal carrier is nonlinear in both cases.
    spectra = []
    for hypothesis in (0, 1):
        amplitudes = {}
        for index in range(16):
            total = 0
            for x in range(16):
                common = ((x >> 2) & 1) * ((x >> 3) & 1)
                f = common ^ (hypothesis * parity(3 & x))
                total += (-1)**(f ^ parity(x & index))
            if total:
                amplitudes[index] = Fraction(total, 16)
        assert set(amplitudes) == {k ^ (3 * hypothesis) for k in (0, 4, 8, 12)}
        assert all(abs(v) == HALF for v in amplitudes.values())
        spectra.append(amplitudes)
    assert set(spectra[0]).isdisjoint(spectra[1])
    for site, hypothesis in product((1, 2), (0, 1)):
        for k in spectra[hypothesis]:
            raw_fourier = k ^ site
            assert raw_fourier & 3 == site ^ (3 * hypothesis)


def check_continuous_phase_pair():
    # Use a+b*zeta for zeta=e^(i*pi/3), so |a+b*zeta|^2=a^2+a*b+b^2.
    supports = []
    for hypothesis in (0, 1):
        nonzero = set()
        for index in range(16):
            components = [0, 0]
            for x in range(16):
                phase_bit = ((x >> 2) & 1) * ((x >> 3) & 1)
                components[phase_bit] += (-1)**(hypothesis * parity(x & 3) ^ parity(x & index))
            a, b = (Fraction(count, 16) for count in components)
            norm_squared = a**2 + a * b + b**2
            if norm_squared:
                nonzero.add(index)
                expected = Fraction(13, 16) if index == 3 * hypothesis else Fraction(1, 16)
                assert norm_squared == expected
        assert nonzero == {k ^ (3 * hypothesis) for k in (0, 4, 8, 12)}
        supports.append(nonzero)
    assert supports[0].isdisjoint(supports[1])


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def first_visit(address, mode, route, first_port, disclosed_bit, hypothesis, masks):
    # Both hypotheses use the same second profile and route in the genie coupling.
    raw_bit = disclosed_bit ^ hypothesis if first_port == "A" else disclosed_bit
    first_profile = masks[disclosed_bit ^ hypothesis]
    if mode == route:
        return (address, 0), (-1)**parity(address & first_profile), raw_bit
    output = route if mode == 0 else mode
    return (address, output), 1, raw_bit


def check_cross_isometry(weights, tags):
    # Real normalized purifications with common overlap c suffice for this audit.
    assert sum(weights) == 1
    assert all(dot(tag, tag) == 1 for tag in tags)
    c = dot(*tags)
    masks = (1, 2)
    tested_norms = []
    physical_inputs = list(product(range(4), range(len(weights) + 1)))
    for first in ("A", "B"):
        max_deviation = 0
        for left, right in product(physical_inputs, repeat=2):
            overlap = Fraction(0)
            for route, weight in enumerate(weights, 1):
                for disclosed in range(2):
                    out0, amp0, raw0 = first_visit(*left, route, first, disclosed, 0, masks)
                    out1, amp1, raw1 = first_visit(*right, route, first, disclosed, 1, masks)
                    if out0 == out1:
                        overlap += HALF * weight * amp0 * amp1 * dot(tags[raw0], tags[raw1])
            if left != right:
                assert overlap == 0
                continue
            address, mode = left
            routed_mass = weights[mode - 1] if mode and parity(address & 3) else 0
            assert overlap == (c if first == "A" else 1) * (1 - 2 * routed_mass)
            max_deviation = max(max_deviation, abs(1 - overlap))
        tested_norms.append(max_deviation)
    assert tested_norms == [(1 - c) + 2 * c * max(weights), 2 * max(weights)]


def tagged_readout(hypothesis, exposure):
    # Ordinary A-then-B readout gives y=r XOR h. A classical monitor either
    # names r exactly or returns "?" with an outcome independent of r.
    law = defaultdict(Fraction)
    for raw_bit in (0, 1):
        y = raw_bit ^ hypothesis
        law[y, raw_bit] += HALF * exposure
        law[y, "?"] += HALF * (1 - exposure)
    return law


def check_record_readout():
    exposure = Fraction(2, 7)
    for n in range(1, 5):
        p0, p1 = (tagged_readout(h, exposure) for h in (0, 1))
        all_outputs = set(p0) | set(p1)
        error = Fraction(0)
        for sequence in product(all_outputs, repeat=n):
            mass0 = mass1 = Fraction(1)
            for output in sequence:
                mass0 *= p0[output]
                mass1 *= p1[output]
            error += HALF * min(mass0, mass1)
        assert error == HALF * (1 - exposure)**n


def packet_floor(route_peak, record_fidelity, error):
    step = max(2 * route_peak, 1 - record_fidelity + 2 * record_fidelity * route_peak)
    budget = 0
    while True:
        overlap = 1 - budget * step
        if overlap <= 0 or overlap**2 <= 4 * error * (1 - error):
            return budget
        budget += 1


def binary_task_upper(route_peak, exposure, error):
    # Use either a guessed-route exact parity readout or the ordinary tagged
    # Fourier readout. Guess fairly if the selected protocol never resolves h.
    hit = max(route_peak, exposure)
    budget, residual = 0, HALF
    while residual > error:
        residual *= 1 - hit
        budget += 1
    return budget


if __name__ == "__main__":
    check_moving_masks()
    check_nonlinear_pair()
    check_continuous_phase_pair()
    pure_tags = [(1, 0), (Fraction(3, 5), Fraction(4, 5))]
    erasure_tags = [(Fraction(4, 5), Fraction(3, 5), 0),
                    (Fraction(4, 5), 0, Fraction(3, 5))]
    for route_weights in ([Fraction(1, 3)] * 3, [Fraction(3, 4), Fraction(1, 4)]):
        for tags in (pure_tags, erasure_tags, [(1,), (1,)], [(1, 0), (0, 1)]):
            check_cross_isometry(route_weights, tags)
    check_record_readout()
    print("Verified the two-site XOR symmetry and the exact three-vote failure (3n-2)/n^2.")
    print("Verified two genuinely nonlinear four-sparse phase masks have disjoint heavy spectra.")
    print("Verified the pi/3 phase-image pair, with squared Walsh magnitudes 13/16 and 1/16.")
    print("Verified all overlap matrix entries for both chronological choices under four tag models.")
    print("Verified ordinary tagged-readout error (1-eta)^N/2 for independent classical erasures.")
    d, error = 64, Fraction(1, 20)
    for eta, floor, sufficient in [(0, 19, 147), (Fraction(1, 64), 13, 147),
                                    (Fraction(1, 8), 4, 18), (1, 1, 1)]:
        p = Fraction(1, d)
        assert packet_floor(p, 1 - eta, error) == floor
        assert binary_task_upper(p, eta, error) == sufficient
        print(f"d={d}, binary task at 95%, eta={eta}: "
              f"ordinary lower bound {floor}, explicit ordinary budget {sufficient}.")
