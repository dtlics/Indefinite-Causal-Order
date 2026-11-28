"""Exact finite power of an ordinary two-burst spin experiment.

Each burst has K simultaneous forward spin-1/2 contacts with independent fair
polarities and a common director. Each contact has Pauli-kick probability 3/4.
The lag uses the half-sine distribution from the single-pair experiment.
Run python check_high_spin_bursts.py. Only the Python standard library is used.
"""
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial, log


@lru_cache(None)
def conditional_sectors(k):
    """Legendre coefficients of U_k(x)/(k+1), conditional on k active kicks."""
    if k == 0:
        return (Fraction(1),)
    if k == 1:
        return (Fraction(0), Fraction(1))
    # U_k = 2x U_(k-1) - U_(k-2). Multiplication by x is tridiagonal
    # in Legendre polynomials. This keeps the sector probabilities rational.
    result = [Fraction(0)]*(k+1)
    for j, prob in enumerate(conditional_sectors(k-1)):
        result[j+1] += Fraction(2*k*(j+1), (k+1)*(2*j+1))*prob
        if j:
            result[j-1] += Fraction(2*k*j, (k+1)*(2*j+1))*prob
    for j, prob in enumerate(conditional_sectors(k-2)):
        result[j] -= Fraction(k-1, k+1)*prob
    assert min(result) >= 0 and sum(result) == 1
    return tuple(result)


def sector_law(kmax):
    result = [Fraction(0)]*(kmax+1)
    for k in range(kmax+1):
        prob = Fraction(comb(kmax, k)*3**k, 4**kmax)
        for j, conditional in enumerate(conditional_sectors(k)):
            result[j] += prob*conditional
    second_moment = sum(j*(j+1)*p for j, p in enumerate(result))
    q = Fraction(3, 4)
    assert second_moment == Fraction(2, 3)*(kmax**2*q*q + kmax*q*(3-q))
    assert sum(result) == 1
    return result


def phase_averaged_power(kmax, s):
    """Uniform-phase average, a lower bound at every frequency in the band."""
    law = sector_law(kmax)
    tail = Fraction(1)
    minimum_law = []
    for p in law:
        minimum_law.append(tail**2 - (tail-p)**2)
        tail -= p
    assert sum(minimum_law) == 1

    # Fourier coefficients of P_j(1-s+s*cos(x)) are nonnegative and sum to 1.
    # Arrays hold coefficients at -j,...,j in integer units 1/base^j.
    # The degree-j contribution to twice the mean alarm is one minus the
    # sum of their squared magnitudes, by Parseval's identity.
    base = 4*s.denominator
    center = int(base*(1-s))
    side = int(base*s/2)
    previous, current = [], [1]
    denominator = 1
    power = Fraction(0)
    for j, prob in enumerate(minimum_law):
        assert sum(current) == denominator and min(current) >= 0
        spin_squared = j*(j+1)
        x = spin_squared*s
        second = Fraction(sum((i-j)**2*a for i, a in enumerate(current)), denominator)
        fourth = Fraction(sum((i-j)**4*a for i, a in enumerate(current)), denominator)
        assert second == x/2
        assert fourth == x/2 + 3*spin_squared*(spin_squared-2)*s*s/8
        constant = Fraction(sum(a*a for a in current), denominator**2)
        if x >= Fraction(4, 3):
            assert 1-constant >= Fraction(1, 2)
        power += prob * (1-constant)/2
        if j == kmax:
            break
        numerator = [0]*(len(current)+2)
        for i, value in enumerate(current):
            numerator[i] += side*(2*j+1)*value
            numerator[i+1] += center*(2*j+1)*value
            numerator[i+2] += side*(2*j+1)*value
        for i, value in enumerate(previous):
            numerator[i+2] -= j*base**2*value
        assert all(n % (j+1) == 0 for n in numerator)
        previous, current = current, [n//(j+1) for n in numerator]
        denominator *= base
    return power


def forbidden_weight(a, b, m):
    """Independent Racah formula for sum of squared CG(a0,bm|Lm) of odd parity."""
    total = Fraction(0)
    for ell in range(abs(a-b)+1, a+b+1, 2):
        if ell < m:
            continue
        numerator = ((2*ell+1)*factorial(a+b-ell)*factorial(a-b+ell)*factorial(-a+b+ell)
                     * factorial(a)**2*factorial(b+m)*factorial(b-m)*factorial(ell-m)*factorial(ell+m))
        amplitude = Fraction(0)
        for t in range(max(0, b-ell, a+m-ell), min(a+b-ell, a, b+m)+1):
            denominator = (factorial(t)*factorial(a+b-ell-t)*factorial(a-t)*factorial(b+m-t)
                           * factorial(ell-b+t)*factorial(ell-a-m+t))
            amplitude += Fraction((-1)**t, denominator)
        total += Fraction(numerator, factorial(a+b+ell+1))*amplitude**2
    return total


def necessary_bell_contacts(s):
    """A preprogrammed Bell direction-state comparison misses with probability >=(1-qs)^n."""
    base = 1 - Fraction(3, 4)*s
    n = int(log(0.05)/log(float(base))) + 1
    assert base**(n-1) > Fraction(1, 20) >= base**n
    return n


def main():
    # For the smaller sector b, every nonzero magnetic index splits equally
    # between the parities. Thus the alarm is [1-P_b(n1.n2)^2]/2.
    for a in range(10):
        for b in range(a+1):
            assert forbidden_weight(a, b, 0) == 0
            assert all(forbidden_weight(a, b, m) == Fraction(1, 2) for m in range(1, b+1))

    for k in (2, 4, 8, 12, 20):
        broad = phase_averaged_power(k, Fraction(1, 16))
        sectors = sector_law(k)
        print(f"s=1/16, K={k:2d}: mean spin={float(sum(i*p for i,p in enumerate(sectors))):.6f}, "
              f"Pr(spin >= K/2)={float(sum(sectors[(k+1)//2:])):.6f}, alarm >= {float(broad):.9f}")
    for k, denom, repeats in ((61, 1024, 10), (64, 1024, 10), (123, 4096, 10), (128, 4096, 10)):
        s = Fraction(1, denom)
        shot = phase_averaged_power(k, s)
        success = 1 - (1-shot)**repeats
        bell = necessary_bell_contacts(s)
        paid = 2*k*repeats
        print(f"s=1/{denom}, K={k}, {repeats} trials: per-trial alarm >= {float(shot):.9f}, "
              f"power >= {float(success):.9f}, paid contacts={paid}, Bell comparison needs >= {bell}")
        assert success > Fraction(95, 100)
        assert bell > 3*paid


if __name__ == "__main__":
    main()
