"""Deterministic balanced parity masks and decoder for broadband loss localization.

Pass an even number of independent broad-band acquisitions to decode(). Each
pair applies a hyperplane mask followed by its complement. All K bands are
present during both acquisitions. Any tie in decoding is resolved uniformly.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache


def parity(x):
    return x.bit_count() % 2


@lru_cache(None)
def directions(bands):
    """Fixed ordering of nonzero binary vectors; smaller integer wins a tie."""
    if bands < 2 or bands & (bands - 1):
        raise ValueError("The number of bands must be a power of two.")
    distances = [0] * (bands - 1)
    unused = list(range(1, bands))
    result = []
    for _ in range(bands - 1):
        highest = max(distances)
        weights = [1 << (4 * (highest - h)) for h in distances]

        def priority(g):
            return sum(w for difference, w in enumerate(weights, 1)
                       if parity(g & difference))

        g = max(unused, key=priority)
        unused.remove(g)
        result.append(g)
        distances = [h + parity(g & difference)
                     for difference, h in enumerate(distances, 1)]
    return tuple(result)


def mask_schedule(bands, pairs):
    """Yield each physical row as a tuple of the selected zero-based band labels."""
    if pairs < 0:
        raise ValueError("The number of mask pairs must be nonnegative.")
    order = directions(bands)
    for t in range(pairs):
        g = order[t % len(order)]
        for bit in (1, 0):
            yield tuple(i for i in range(bands) if parity(g & i) == bit)


def spectrum(bands, pairs):
    order = directions(bands)
    full_cycles, remainder = divmod(pairs, bands - 1)
    prefix = order[:remainder]
    return Counter(full_cycles * (bands // 2)
                   + sum(parity(g & difference) for g in prefix)
                   for difference in range(1, bands))


ROW_SCORE = {"dark": 11, "bright": -1, "erased": 0}


def decode(bands, readings, rng):
    """Return one label, selecting uniformly among the maximum-score labels.

    readings are in the order returned by mask_schedule(). Use any rng with
    choice(), e.g. random.SystemRandom(). No randomness is used for the masks.
    """
    if len(readings) % 2:
        raise ValueError("The decoder requires two readings per complementary pair.")
    order = directions(bands)
    scores = [0] * bands
    for t in range(len(readings) // 2):
        g = order[t % len(order)]
        contrast = ROW_SCORE[readings[2*t]] - ROW_SCORE[readings[2*t+1]]
        for label in range(bands):
            scores[label] += contrast if parity(g & label) else -contrast
    maximum = max(scores)
    return rng.choice([i for i, score in enumerate(scores) if score == maximum])


def paired_law():
    """Law of score on the true addressed row minus score on its complement."""
    F = Fraction
    outside = {11: F(1,25), -1: F(19,25), 0: F(1,5)}
    inside = {11: F(1,10), -1: F(7,10), 0: F(1,5)}
    probabilities = Counter()
    for i, pi in inside.items():
        for j, pj in outside.items():
            probabilities[i-j] += pi*pj
    assert sum(probabilities.values()) == 1
    return dict(probabilities)
