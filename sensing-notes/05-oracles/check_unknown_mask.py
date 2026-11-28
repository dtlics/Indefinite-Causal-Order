"""Enumerate the unknown-site linear decoder and its Walsh-sparse extension, exactly."""

from itertools import product
from fractions import Fraction
from math import ceil, log


def parity(x):
    return x.bit_count() & 1


def signs(table, size):
    return [1 - 2 * ((table >> x) & 1) for x in range(size)]


def spectrum(phase):
    size = len(phase)
    return [sum(p * (1 - 2 * parity(x & z)) for x, p in enumerate(phase)) for z in range(size)]


def check_linear(n):
    masks = [0] + [1 << j for j in range(n)]
    checks = 0
    for u, initial_mask, new_mask in product(range(1 << n), masks, masks):
        y = u ^ initial_mask
        residual = u ^ y
        assert parity(residual) == (residual != 0)
        if not residual:
            continue
        hits = []
        for role in (0, 1):
            reported = new_mask ^ (residual if role else 0)
            assert reported.bit_count() <= 2
            hit = parity(reported & residual)
            hits.append(hit)
            if hit:
                first = reported & -reported
                found = first if parity(first & residual) else reported ^ first
                assert y ^ found == u
        assert sum(hits) == 1
        checks += 1
    # Exact non-randomized syndrome: zero and n location codewords are distinct.
    width = n.bit_length()
    rows = [sum(1 << j for j in range(n) if ((j+1) >> b) & 1) for b in range(width)]
    syndromes = [sum(parity(v & line) << b for b, line in enumerate(rows)) for v in masks]
    assert syndromes == list(range(n + 1))
    return checks


def check_walsh():
    n = 3
    size = 1 << n
    masks = [0] + [1 << j for j in range(n)]
    checks = 0
    for table in range(1 << size):
        phase = signs(table, size)
        scores = spectrum(phase)
        support = [z for z, score in enumerate(scores) if score]
        assert sum(s*s for s in scores) == size**2
        denominator = 1 << max(0, len(support).bit_length() - 2)
        assert all((score * denominator) % size == 0 for score in scores)
        for mask in masks:
            observed = spectrum([p * (1-2*parity(mask & x)) for x, p in enumerate(phase)])
            assert observed == [scores[y ^ mask] for y in range(size)]
        for z, initial_mask, fresh_mask in product(support, masks[1:], masks):
            pilot = z ^ initial_mask
            # Starting with raw Y=s for role zero, all squared amplitudes sum to size**2.
            eligible_mass = size**2 if fresh_mask & initial_mask else 0
            for z_new in support:
                residual = fresh_mask ^ z_new ^ pilot  # Offline recentering of role-one Y.
                if residual.bit_count() <= 2 and residual & initial_mask:
                    eligible_mass += scores[z_new]**2
            # The total mass has denominator 2*size**2 since the two roles are equiprobable.
            assert eligible_mass >= scores[z]**2
            checks += 1
        # Exact full support and signed coefficients reconstruct the Boolean object.
        assert spectrum(scores) == [size * p for p in phase]
    return checks


def check_nonlinear_pair():
    size = 16
    base = [(-1)**(((x >> 2) & 1) * ((x >> 3) & 1)) for x in range(size)]
    shifted = [p * (1 - 2 * parity(x & 3)) for x, p in enumerate(base)]
    support = [{z for z, score in enumerate(spectrum(g)) if score} for g in (base, shifted)]
    assert support == [{0, 4, 8, 12}, {3, 7, 11, 15}]
    for mask in (1, 2):
        shifted_mask = mask ^ 3
        assert shifted_mask in (1, 2)
        assert [p * (1-2*parity(x & mask)) for x, p in enumerate(base)] == [
            p * (1-2*parity(x & shifted_mask)) for x, p in enumerate(shifted)]


def finite_budgets(k, failure):
    denominator = 1 << max(0, k.bit_length() - 2)
    power = 1 / denominator**2
    pilots = ceil(log(3*k/failure) / power)
    mixed = ceil(2*log(3*k/failure) / power)
    candidates = pilots * (1+2*mixed)
    fixed = ceil(8*log(6*candidates/failure) / power)
    return pilots, mixed, fixed


if __name__ == "__main__":
    linear_checks = sum(check_linear(n) for n in (1, 3, 6))
    walsh_checks = check_walsh()
    check_nonlinear_pair()
    print(f"Verified {linear_checks:,} linear hit probabilities and every corresponding decoding.")
    print(f"Verified {walsh_checks:,} candidate probability bounds over all 256 three-bit objects,")
    print("all fresh one-bit masks, exact Fourier shifts, granularity, and complete reconstruction.")
    print("Nonlinear four-line hard pair verified: disjoint supports; identical masked phase profiles.")
    budgets = finite_budgets(4, 0.05)
    assert budgets == (22, 44, 396)
    d = 2048
    overlap_target_squared = Fraction(19, 100)
    assert (1 - Fraction(2 * 577, d))**2 > overlap_target_squared
    assert (1 - Fraction(2 * 578, d))**2 <= overlap_target_squared
    print(f"K=4 at 95%: conservative {budgets[0]} pilots + {budgets[1]} role samples + "
          f"{budgets[2]} fixed-address responses = {sum(budgets)} packets.")
    print("At d=2,048 uniform routes the ordinary nonlinear binary test needs at least 578.")
