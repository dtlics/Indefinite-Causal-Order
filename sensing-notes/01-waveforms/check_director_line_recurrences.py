"""Finite-cap three-line minimax recurrence calculation. Python standard library."""

from fractions import Fraction as F
from math import factorial, isqrt


def atan_bounds(x):
    """Successive alternating partial sums bound atan(x) for 0 < x < 1."""
    terms = 15
    partial = sum((-1)**j * x**(2*j+1) / (2*j+1) for j in range(terms))
    other = partial + (-1)**terms * x**(2*terms+1) / (2*terms+1)
    return min(partial, other), max(partial, other)


def pi_bounds():
    a, b = atan_bounds(F(1, 5))
    c, d = atan_bounds(F(1, 239))
    # Machin's identity. Round outward to keep later rational powers small.
    scale = 10**15
    lo = (16*a-4*d) * scale
    hi = (16*b-4*c) * scale
    return F(lo.__floor__(), scale), F(hi.__ceil__(), scale)


def sqrt_bounds(x):
    scale = 10**15
    k = isqrt(x.numerator * scale**2 // x.denominator)
    return F(k, scale), F(k+1, scale)


def cos_bounds(x):
    terms = 17
    partial = sum((-1)**k * x**(2*k) / factorial(2*k) for k in range(terms))
    # Taylor remainder with all derivatives of cosine bounded by one.
    err = x**(2*terms-1) / factorial(2*terms-1)
    return partial-err, partial+err


def contrast(i, j, m, s, pi_interval):
    """The frequencies are proportional to sqrt(i), sqrt(j)."""
    lo, hi = sqrt_bounds(F(i, j))
    lo, hi = m*lo, m*hi
    nearest = (lo+F(1, 2)).__floor__()
    assert nearest == (hi+F(1, 2)).__floor__()
    lo, hi = lo-nearest, hi-nearest
    assert lo*hi > 0
    if hi < 0:
        lo, hi = -hi, -lo
    assert 0 < lo <= hi < F(1, 2)
    a, b = pi_interval
    # cos decreases on [0,pi]. Every interval here lies strictly inside it.
    assert 2*b*hi < a
    zlo = (1-cos_bounds(2*a*lo)[1])/2
    zhi = (1-cos_bounds(2*b*hi)[0])/2
    assert 0 < zlo <= zhi < 1 and s <= F(1, 2)
    return 4*s*zlo*(1-s*zlo), 4*s*zhi*(1-s*zhi)


def optimum(cutoff):
    """Lag is at most cutoff times the period of the slowest line."""
    s, pr = F(1, 4), pi_bounds()
    h_lo, h_hi, indices = [], [], []
    for i in (1, 2, 3):
        lprod, uprod = F(1), F(1)
        for j in (1, 2, 3):
            if i == j:
                continue
            # floor(cutoff sqrt(j)) for a positive integer cutoff.
            count = isqrt(cutoff**2 * j)
            choices = [contrast(i, j, m, s, pr) for m in range(1, count+1)]
            best = max(range(count), key=lambda k: choices[k][0])
            assert all(k == best or choices[k][1] < choices[best][0]
                       for k in range(count))
            indices.append(best+1)
            lprod *= choices[best][0]
            uprod *= choices[best][1]
        h_lo.append(lprod)
        h_hi.append(uprod)
    geom_lo = 1 / sum(1/v for v in h_lo)
    geom_hi = 1 / sum(1/v for v in h_hi)
    return geom_lo, geom_hi, indices


def check_number(interval, decimal):
    # decimal is a value rounded to eight decimal places, checked outward.
    lo, hi = interval
    value = F(decimal)
    assert value-F(1, 2*10**8) < lo <= hi < value+F(1, 2*10**8)


def main():
    lo, hi, indices = optimum(2)
    assert indices == [2, 1, 1, 3, 2, 2]
    for q, expected in ((F(3,4), ("0.05578774", "0.01765159", "0.01898333")),
                        (F(2,3), ("0.03482801", "0.01101980", "0.01101980"))):
        standard = F(9, 16)
        coherent = standard if q <= F(2, 3) else 1/(4*q)+1/(16*(1-q))
        for name, factor, decimal in zip(
            ("switch", "ordinary", "coherent forward upper"),
            (F(1), standard, coherent), expected
        ):
            interval = q**4 * factor**2 * lo, q**4 * factor**2 * hi
            check_number(interval, decimal)
            print(f"q={q}, {name}: {float(interval[0]):.9f}")
    lo, hi, _ = optimum(1)
    check_number((F(3,4)**4*lo, F(3,4)**4*hi), "0.02388730")
    assert (F(16, 9))**2 == F(256, 81)


if __name__ == "__main__":
    main()
