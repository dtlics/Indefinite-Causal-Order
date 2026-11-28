"""Finite ringdown decisions: conservative rational bounds, with no simulation."""

from fractions import Fraction as F
from math import factorial, isqrt, prod


def sqrt_bounds(x):
    scale = 10**16
    low = isqrt(x.numerator * scale**2 // x.denominator)
    return F(low, scale), F(low+1, scale)


def decay_bounds(x):
    # 0 <= x <= 1. Truncate the decreasing alternating series on either side.
    lower = sum((-x)**k / factorial(k) for k in range(14))
    return lower, lower + x**14/factorial(14)


def sin_bound(x, terms):
    return sum((-1)**k * x**(2*k+1)/factorial(2*k+1) for k in range(terms))


def score_error_upper(contrasts, weights, records):
    # Lower-round the favorable probability. The wrong-sign decision is a
    # decreasing event in every observation, including a half error on ties.
    scale = 10**6
    probabilities = [int(scale*F(2,5)*(1+c)) for c in contrasts]
    counts, center = [1], 0
    for _ in range(records):
        for positive, weight in zip(probabilities, weights):
            zero = scale//5
            negative = scale-zero-positive
            next_counts = [0]*(len(counts)+2*weight)
            for index,value in enumerate(counts):
                next_counts[index] += value*negative
                next_counts[index+weight] += value*zero
                next_counts[index+2*weight] += value*positive
            counts = next_counts
            center += weight
    total = scale**(records*len(weights))
    assert sum(counts)==total
    return F(2*sum(counts[:center])+counts[center], 2*total)


def peak_only_error(contrast, eta, n):
    # Coefficients a_k of (negative + zero*x + positive*x^2)^n obey
    # p(x) A'(x) = n p'(x) A(x), directly comparing coefficients.
    scale = 10**6
    zero = int(scale*(1-eta))
    assert zero == scale*(1-eta)
    positive = int(scale*eta*(1+contrast)/2)
    negative = scale-zero-positive
    previous, current = 0, negative**n
    below = current
    for k in range(1,n+1):
        numerator = (n-k+1)*zero*current+(2*n-k+2)*positive*previous
        next_value, remainder = divmod(numerator,k*negative)
        assert remainder==0
        previous,current = current,next_value
        if k<n:
            below += current
    return F(2*below+current,2*scale**n)


def test():
    bins = [0, 1, 3, 4, 5, 7]
    amplitude = F(1,4)
    eta, visibility = F(4,5), F(9,10)
    coefficients, contrasts = [], []
    energy_upper = F(0)
    for j in bins:
        decay_lo, decay_hi = decay_bounds(F(j,8))
        cos_lo, cos_hi = sqrt_bounds(F(1,2)) if j % 2 else (1,1)
        abs_lo, abs_hi = decay_lo*cos_lo, decay_hi*cos_hi
        contrast_lo = visibility*sin_bound(amplitude*abs_lo,4)
        contrasts.append(contrast_lo)
        coefficients.append(1-eta+eta*sqrt_bounds(1-contrast_lo**2)[1])
        energy_upper += abs_hi**2
    # Round each bound upward to keep exponentiation compact.
    denominator = 10**12
    block = F(-(-prod(coefficients)*denominator // 1),denominator)
    error_upper = block**52 / 2
    assert error_upper < F(47963,10**6)
    print(f"52 six-visit records, 312 packets: each sign error <= {float(error_upper):.9f}")
    score_error = score_error_upper(contrasts,[8,5,4,5,3,2],31)
    peak_score_error = score_error_upper(contrasts[:1],[1],67)
    assert score_error < F(47272,10**6)
    assert peak_score_error < F(49676,10**6)
    print(f"31 six-sample records, 186 packets: each sign error <= {float(score_error):.9f}")
    print(f"67 peak-only records, 67 packets: each sign error <= {float(peak_score_error):.9f}")
    low_throughput = F(1,5)
    low_block = prod(1-low_throughput+low_throughput*sqrt_bounds(1-c**2)[1] for c in contrasts)
    low_error = F(-(-low_block*denominator // 1),denominator)**206/2
    assert low_error < F(496,10000)
    very_low_error = peak_only_error(contrasts[0], F(1,20),1100)
    assert very_low_error < F(1,20)
    print(f"20% survival, 1236 six-bin launches: each sign error <= {float(low_error):.9f}")
    print(f"5% survival, 1100 peak-only launches: each sign error <= {float(very_low_error):.9f}")

    # If p_success >= .95, the trace distance is >= .90. The sine is
    # increasing through both angles below; use its alternating upper bound.
    fixed_grid_angle = 2*amplitude*sqrt_bounds(577*energy_upper)[1]/16
    best_time_angle = 2*amplitude*sqrt_bounds(F(1283))[1]/16
    for number, angle in [(577, fixed_grid_angle), (1283, best_time_angle)]:
        assert angle < F(6,5)
        distance_upper = sin_bound(angle,7)
        assert distance_upper < F(9,10)
        print(f"{number} records (fixed grid) or packets (best time), as applicable: "
              f"distance <= {float(distance_upper):.9f}")
    # Matched peak alone gives a simple classical sign count at detection,
    # certified with the same conservative single-pulse exponent.
    peak_error = coefficients[0]**114/2
    assert peak_error < F(1,20)
    print(f"114 peak-only records, 114 packets: each sign error <= {float(peak_error):.9f}")


if __name__ == "__main__":
    test()
