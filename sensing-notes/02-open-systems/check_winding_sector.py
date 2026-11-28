"""Exact binary winding discrimination from one noisy square-torus edge snapshot.

Hypotheses are equally likely. An unknown uniform sum of plaquette boundaries is
added to the true winding, then every edge is flipped independently with rate q.
All outcome masses and decisions below use integers, with floats only for printing.
"""

from fractions import Fraction
from itertools import product
from math import ceil, log, log1p, sqrt


def xor_rank(columns):
    pivots = {}
    for column in columns:
        while column:
            high = column.bit_length() - 1
            if high not in pivots:
                pivots[high] = column
                break
            column ^= pivots[high]
    return len(pivots)


def square_torus(length):
    vertices = length**2
    syndrome_bits = vertices - 1
    horizontal_winding = 1 << syndrome_bits
    vertical_winding = horizontal_winding << 1

    def vertex_bit(row, col):
        vertex = (row % length) * length + col % length
        return 1 << vertex if vertex < syndrome_bits else 0

    def edge(row, col, vertical):
        return 2 * ((row % length) * length + col % length) + vertical

    columns = []
    for row, col in product(range(length), repeat=2):
        vertex = vertex_bit(row, col)
        columns.append(vertex ^ vertex_bit(row, col + 1) ^
                       (horizontal_winding if col == length - 1 else 0))
        columns.append(vertex ^ vertex_bit(row + 1, col) ^
                       (vertical_winding if row == length - 1 else 0))

    plaquettes = []
    for row, col in product(range(length), repeat=2):
        cycle = (edge(row, col, 0), edge(row, col + 1, 1),
                 edge(row + 1, col, 0), edge(row, col, 1))
        projected = 0
        for i in cycle:
            projected ^= columns[i]
        assert projected == 0
        plaquettes.append(sum(1 << i for i in cycle))
    assert xor_rank(plaquettes) == vertices - 1
    assert xor_rank(columns) == vertices + 1
    loop = [edge(0, col, 0) for col in range(length)]
    projected_loop = 0
    for i in loop:
        projected_loop ^= columns[i]
    assert projected_loop == horizontal_winding
    return columns, horizontal_winding, vertical_winding, plaquettes, sum(1 << i for i in loop)


def quotient_masses(columns, size, rate):
    """Add each independent edge through its syndrome and two seam-parity bits."""
    bad, total = rate.numerator, rate.denominator
    good = total - bad
    masses = [0] * size
    masses[0] = 1
    for column in columns:
        masses = [good * value + bad * masses[outcome ^ column]
                  for outcome, value in enumerate(masses)]
    assert sum(masses) == total**len(columns)
    return masses


def verify_brute(columns, masses, rate):
    """Directly enumerate each individual edge-noise string on the two-by-two torus."""
    counts = [0] * len(masses)
    bad, good = rate.numerator, rate.denominator - rate.numerator
    for flags in product(range(2), repeat=len(columns)):
        weight = sum(flags)
        word = 0
        for flag, col in zip(flags, columns):
            if flag:
                word ^= col
        counts[word] += bad**weight * good**(len(columns) - weight)
    assert counts == masses


def binary_success(masses, shift):
    shifted_overlap = sum(min(mass, masses[i ^ shift]) for i, mass in enumerate(masses))
    error = Fraction(shifted_overlap, 2 * sum(masses))
    return 1 - error, error


def verify_erasure(columns, masses, shift, plaquettes, loop, rate):
    """Compare the exact BSC posterior variance and erased coset experiment."""
    keep = (1 - 2 * rate)**2
    wrap = Fraction(0)
    for retained in range(1 << len(columns)):
        span = [face & retained for face in plaquettes]
        if xor_rank(span + [loop & retained]) > xor_rank(span):
            n = retained.bit_count()
            wrap += keep**n * (1 - keep)**(len(columns) - n)
    variance = Fraction(0)
    for i, a in enumerate(masses):
        b = masses[i ^ shift]
        if a + b:
            variance += Fraction((a - b)**2, 2 * (a + b) * sum(masses))
    correct, _ = binary_success(masses, shift)
    assert (2 * correct - 1)**2 <= variance <= wrap


def verify_finite_budgets():
    length = 8
    delta = Fraction(1, 20)
    contrast = Fraction(2, 5)
    keep = contrast**2
    # For q=.30, a=1/4 solves  a = p(1+2a+a²).
    a = Fraction(1, 4)
    assert a == keep * (1 + 2*a + a*a)
    rho = length * a**length
    assert rho == Fraction(1, 8192)
    threshold = 4 * delta * (1 - delta)
    necessary = ceil(log(threshold) / log1p(-float(rho)))
    assert (1 - rho)**necessary <= threshold < (1 - rho)**(necessary - 1)
    ordinary_majority = ceil(2 * log(2 * delta) /
                             (length * log1p(-float(contrast**(2 * length)))))
    visibility = survival = Fraction(4, 5)
    sqrt_one_minus_v2 = Fraction(3, 5)
    assert sqrt_one_minus_v2**2 == 1 - visibility**2
    affinity = 1 - survival + survival * sqrt_one_minus_v2
    assert affinity**6 / 2 <= delta < affinity**5 / 2
    good = survival * (1 + visibility) / 2
    bad = survival - good
    erased = 1 - survival
    margin = {0: Fraction(1)}
    errors = []
    for n in range(1, 5):
        margin = {k: good * margin.get(k - 1, 0) + bad * margin.get(k + 1, 0)
                  + erased * margin.get(k, 0) for k in range(-n, n + 1)}
        errors.append(sum(prob for k, prob in margin.items() if k < 0) + margin[0] / 2)
    assert errors[2:] == [Fraction(2073, 31250), Fraction(6509, 156250)]
    assert errors[3] <= delta < errors[2]
    cold_ratio = 6 * sqrt(.01 * .99)
    cold_error = length / 9 * cold_ratio**length / (1 - cold_ratio)
    rate_fi_ratio = survival * visibility**2 / rho
    assert necessary == 13604 and ordinary_majority == 1340281
    print(f"95% at L=8, q=.30: ordinary at least {necessary}, "
          f"straight-loop majority sufficient {ordinary_majority}, switch sufficient 4.")
    print(f"Exact noisy switch error, 3 and 4 attempts: "
          f"{float(errors[2]):.9f}, {float(errors[3]):.9f}.")
    print(f"Cold q=.01, L=8 ordinary error at most {cold_error:.9f}.")
    print(f"Balanced slip-rate FI ratio at least {float(rate_fi_ratio):.3f}.")


def main():
    rates = [Fraction(1, 20), Fraction(1, 10), Fraction(1, 5), Fraction(3, 10),
             Fraction(9, 20), Fraction(1, 2)]
    print(" L    q       correct (binary)     wrong (binary)")
    for length in (2, 3, 4):
        columns, horizontal, vertical, plaquettes, loop = square_torus(length)
        for rate in rates:
            masses = quotient_masses(columns, 2 * vertical, rate)
            if length == 2:
                verify_brute(columns, masses, rate)
                verify_erasure(columns, masses, horizontal, plaquettes, loop, rate)
            correct, wrong = binary_success(masses, horizontal)
            assert (correct, wrong) == binary_success(masses, vertical)
            assert correct + wrong == 1
            assert (correct == Fraction(1, 2)) == (rate == Fraction(1, 2))
            print(f"{length:2}  {str(rate):>4}  {float(correct):19.14f}  {float(wrong):17.14f}")
    verify_finite_budgets()


if __name__ == "__main__":
    main()
