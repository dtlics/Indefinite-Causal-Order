"""Exact outward error bounds for deterministic frequency-loss mask schedules.

Each coefficient rounds down to a multiple of 2^-72. The missing probability
is charged to the final upper bound using exact rational arithmetic. Each row
reports the number of attempted independent broadband specimens, including
erasures. All K bands experience every source dwell; each belongs to half the
programmed phase masks. Run with Python 3.10+ beside frequency_loss_masks.py.
"""
from functools import lru_cache
from fractions import Fraction as F
from math import ceil, comb
from time import perf_counter

from frequency_loss_masks import mask_schedule, paired_law, spectrum

BITS = 72
UNIT = 2**BITS
DIGIT = 2*BITS//8 + 1


def crop(offset, values):
    low, high = 0, len(values)
    while low < high and not values[low]:
        low += 1
    while high > low and not values[high-1]:
        high -= 1
    return offset + low, values[low:high]


def encode(values):
    return int.from_bytes(b"".join(v.to_bytes(DIGIT, "little") for v in values),
                          "little")


def convolution(first, second):
    """Exact product of packed integer polynomials, then dyadic floor."""
    a, x = first
    b, y = second
    product = encode(x) * encode(y)
    length = len(x) + len(y) - 1
    raw = product.to_bytes(DIGIT*length, "little")
    # Each integer coefficient is at most UNIT^2, below the digit base.
    result = [int.from_bytes(raw[i:i+DIGIT], "little") >> BITS
              for i in range(0, len(raw), DIGIT)]
    return crop(a+b, result)


@lru_cache(maxsize=250)
def distribution(n):
    if n == 0:
        return 0, [UNIT]
    if n == 1:
        base = paired_law()
        return -12, [int(base.get(i,F(0))*UNIT) for i in range(-12,13)]
    return convolution(distribution(n//2), distribution(n-n//2))


def error_bound(bands, pairs):
    # X_i is oriented in favor of the true label. Two labels at paired distance
    # h tie or reverse order according to the sum U on those h positions.
    # Given the total S, cap the sum of competitor probabilities at one.
    offset, total = distribution(pairs)
    assert sum(total) <= UNIT
    union = {}
    remainder = F(UNIT-sum(total), UNIT)
    for h, count in spectrum(bands, pairs).items():
        start, differ = distribution(h)
        other_offset, agree = distribution(pairs-h)
        tail = []
        for i, p in enumerate(differ, start):
            tail.append(p if i < 0 else p//2 if i == 0 else 0)
        left, error = convolution(crop(start,tail), (other_offset,agree))
        for i, value in enumerate(error, left):
            union[i] = union.get(i,0) + count*value
        # A pairwise half-tie can be coupled to a shared uniform tie permutation.
        # Its downward rounding loses at most one additional dyadic quantum.
        missing = F(UNIT-sum(differ)+1,UNIT) + F(UNIT-sum(agree),UNIT)
        missing += F(len(tail)+len(agree),UNIT)
        remainder += count * missing
    clipped = sum(min(p,union.get(i,0)) for i,p in enumerate(total,offset))
    return F(clipped,UNIT) + remainder


def health_screen(bands, attempts, threshold):
    """Charge both missed screens and localization errors on the same captures."""
    half = attempts // 2
    assert 2*half == attempts
    def counts(n, denominator):
        return [comb(n,k)*(denominator-1)**(n-k) for k in range(threshold)]
    healthy = counts(attempts,25)
    false_alarm = 1-F(sum(healthy),25**attempts)
    inside, outside = counts(half,10), counts(half,25)
    outside_cdf = []
    cumulative = 0
    for count in outside:
        cumulative += count
        outside_cdf.append(cumulative)
    missed = F(sum(count*outside_cdf[threshold-1-i] for i,count in enumerate(inside)),
               250**half)
    signal_error = missed+error_bound(bands,half)
    assert false_alarm < F(1,10) and signal_error < F(1,10)
    print(f"{bands} bands or healthy, {attempts} captures, threshold {threshold}: "
          f"false alarm <= {ceil(false_alarm*10**9)/10**9:.9f}, "
          f"signal error <= {ceil(signal_error*10**9)/10**9:.9f}")


def verify():
    start = perf_counter()
    cases = [(64,384,199112), (64,496,99728), (64,601,49912),
             (256,504,199122), (256,630,99526), (256,745,49779)]
    for bands,pairs,millionths in cases:
        visits = [0]*bands
        for mask in mask_schedule(bands,pairs):
            assert len(mask) == bands//2
            for i in mask:
                visits[i] += 1
        assert visits == [pairs]*bands
        bound = error_bound(bands,pairs)
        assert bound < F(millionths,10**6)
        upper = ceil(bound*10**9)/10**9
        print(f"{bands} bands, {2*pairs} attempted captures: worst error <= {upper:.9f}")
    health_screen(64,1000,49)
    health_screen(256,1260,60)
    print(f"Verified six schedules and two health screens in {perf_counter()-start:.1f}s.")


if __name__ == "__main__":
    verify()

