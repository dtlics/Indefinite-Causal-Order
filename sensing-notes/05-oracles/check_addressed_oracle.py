"""Exact finite checks for the addressed phase oracle. Requires standard Python 3.10+."""

from fractions import Fraction
from itertools import product
from math import comb


def sign(bit):
    return 1 - 2 * bit


def value(table, address):
    return (table >> address) & 1


def apply_port(mode, route, returning_phase):
    if mode == route:
        return 0, returning_phase
    if mode == 0:
        return route, 1
    return mode, 1


def switched(address, order, table, route, mask, carrier=1):
    phase_a = carrier * sign(mask * (address & 1))
    phase_b = phase_a * sign(value(table, address))
    first, second = (phase_a, phase_b) if order else (phase_b, phase_a)
    mode, p = apply_port(0, route, first)
    mode, q = apply_port(mode, route, second)
    assert mode == 0
    return p * q


def corrected(address, response, table, routes, masks):
    amplitude = 1
    for frozen_bit, (route, mask) in enumerate(zip(routes, masks)):
        physical_address = (address & ~1) | frozen_bit
        order = response * ((address & 1) == frozen_bit)
        amplitude *= switched(physical_address, order, table, route, mask)
    return amplitude


def check_switch_and_learning():
    size = 8
    tested = 0
    for table, address, response in product(range(1 << size), range(size), range(2)):
        for mask_bits in product(range(2), repeat=2):
            # The second slice contributes a common sign even when the two masks differ.
            target = sign(mask_bits[1]) * sign(response * value(table, address))
            for routes in product((1, 2), repeat=2):
                assert corrected(address, response, table, routes, mask_bits) == target
                tested += 1
    for label in range(size):
        table = sum(((label & x).bit_count() % 2) << x for x in range(size))
        for mask_bits in product(range(2), repeat=2):
            amplitudes = [corrected(x, 1, table, (1, 2), mask_bits) for x in range(size)]
            for readout in range(size):
                walsh_sum = sum(p * sign((x & readout).bit_count() % 2)
                                for x, p in enumerate(amplitudes))
                assert walsh_sum == size * sign(mask_bits[1]) * (readout == label)
    return tested


def chronological_slice(order, route, guess, phase_a, phase_b):
    # Physical branch is flipped so the inactive logical branch has phase A on a hit.
    branch = 1 - order
    memory = guess
    mode = guess if branch else 0
    mode, p = apply_port(mode, route, phase_a)
    hit = (branch == 0 and mode == guess) or (branch == 1 and mode == 0)
    if hit:
        mode, q = apply_port(mode, route, phase_b)
        if branch:
            assert mode == guess
            mode = 0  # Known controlled swap between guess and hub.
    else:
        if branch:
            assert mode == guess
            mode = 0
        else:
            mode, memory = memory, mode
        mode, q = apply_port(mode, route, phase_b)
        if branch:
            mode, memory = memory, mode
    return hit, mode, memory, p * q


def check_chronological():
    for route, guess, response, bit in product(range(1, 6), range(1, 6), range(2), range(2)):
        for phase_a in (1, -1, 1j, -1j):
            phase_b = phase_a * sign(bit)
            observed = chronological_slice(response, route, guess, phase_a, phase_b)
            expected = ((True, 0, guess, phase_a * sign(response * bit))
                        if route == guess else (False, guess, route, 1))
            assert observed == expected
            # With no index mask, chronological A then B gives the raw phase oracle.
            mode, p = apply_port(0, route, phase_a)
            mode, q = apply_port(mode, route, phase_b)
            assert (mode, p * q) == (0, phase_b)


def check_genie(weights):
    # Under a fixed second-port bit, the first profile is that bit XOR h in either order.
    # Off-diagonal overlaps vanish because every flagged port permutes the modes.
    deviations = []
    for mode, address_bit in product(range(len(weights) + 1), range(2)):
        overlap = Fraction(0)
        for route, weight in enumerate(weights, 1):
            for disclosed in range(2):
                out0, p0 = apply_port(mode, route, sign(address_bit * disclosed))
                out1, p1 = apply_port(mode, route, sign(address_bit * (1 - disclosed)))
                assert out0 == out1
                overlap += weight * p0 * p1 / 2
        target = 1 - (2 * weights[mode - 1] if address_bit and mode else 0)
        assert overlap == target
        deviations.append(abs(1 - overlap))
    assert max(deviations) == 2 * max(weights)


def packet_floor(weights, error):
    # Integer comparison with the squared overlap threshold, without rounding a square root.
    budget = 0
    while True:
        overlap_lower = 1 - 2 * budget * max(weights)
        if overlap_lower <= 0 or overlap_lower**2 <= 4 * error * (1 - error):
            return budget
        budget += 1


def ordinary_deadline(d, error):
    hit = Fraction(1, d)
    budget = 2
    while sum(comb(budget, j) * hit**j * (1 - hit)**(budget-j) for j in (0, 1)) > error:
        budget += 1
    return budget


def linear_label_deadline(d, error):
    # One Fourier packet gets the other n-1 bits. Guess the last bit on timeout.
    miss = 1 - Fraction(1, d)
    remaining_error = Fraction(1, 2)
    budget = 1
    while remaining_error > error:
        remaining_error *= miss
        budget += 1
    return budget


if __name__ == "__main__":
    n_checks = check_switch_and_learning()
    check_chronological()
    check_genie([Fraction(1, 5)] * 5)
    check_genie([Fraction(j, 10) for j in (1, 2, 3, 4)])
    print(f"Verified {n_checks:,} two-slice basis identities for all 256 three-bit truth tables.")
    print("Verified the exact Walsh output for every three-bit label and fresh mask pair.")
    print("Verified chronological hit/miss maps, common-baseline phases and two genie spectra.")
    for d, error, expected_floor, label_budget in [
        (64, Fraction(1, 20), 19, 148), (256, Fraction(1, 3), 8, 105)
    ]:
        lower = packet_floor([Fraction(1, d)] * d, error)
        assert lower == expected_floor
        assert linear_label_deadline(d, error) == label_budget
        print(f"d={d}, required success={1-error}: switch 2, ordinary at least {lower}, "
              f"ordinary label protocol uses {label_budget}, ordinary full-oracle protocol "
              f"uses {ordinary_deadline(d, error)} packets at the same confidence.")
