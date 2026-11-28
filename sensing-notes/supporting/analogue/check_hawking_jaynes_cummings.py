"""Verify the two-contact receiver directly in a finite Fock basis. Standard library only."""

from collections import defaultdict
from math import cos, fsum, isclose, log, ceil, pi, sin, sqrt


def jc_contact(state, mode, angle, max_mode_number):
    """Apply finite-dimensional exp[-i angle (a sigma_+ + a† sigma_-)]."""
    result = defaultdict(complex)
    for (qubit, a, b), amplitude in state.items():
        number = (a, b)[mode]
        other_number = number + (1 if qubit else -1)
        if not 0 <= other_number <= max_mode_number:
            result[qubit, a, b] += amplitude
            continue
        phase = angle * sqrt(number + qubit)
        result[qubit, a, b] += amplitude * cos(phase)
        other_a, other_b = (other_number, b) if mode == 0 else (a, other_number)
        result[1 - qubit, other_a, other_b] -= 1j * amplitude * sin(phase)
    return result


def excited_probability(lam, sign, cutoff):
    normalization = sqrt(fsum(lam ** (2 * n) for n in range(cutoff + 1)))
    state = {(0, n, n): (sign * lam) ** n / normalization for n in range(cutoff + 1)}
    max_mode_number = cutoff + 1  # A qubit excitation can add one photon at B.
    state = jc_contact(state, 0, pi / 2, max_mode_number)
    state = {(1 - q, a, b): amplitude for (q, a, b), amplitude in state.items()}
    state = jc_contact(state, 1, pi / 4, max_mode_number)
    assert isclose(fsum(abs(v) ** 2 for v in state.values()), 1, abs_tol=4e-14, rel_tol=0)
    return fsum(abs(v) ** 2 for (q, _, _), v in state.items() if q == 1)


def success(lam, cutoff):
    return (1 - excited_probability(lam, 1, cutoff) + excited_probability(lam, -1, cutoff)) / 2


def series_bias(lam, terms):
    coefficient = lambda m: cos(pi * sqrt(m) / 2) * sin(pi * sqrt(m + 1) / 2) ** 2
    return lam * (1 - lam**2) * fsum(lam ** (2 * m) * coefficient(m) for m in range(terms))


if __name__ == "__main__":
    for lam in (0.0, 0.2, 0.7, 1.0):
        optimal = 0.5 + lam / (1 + lam**2)
        assert isclose(success(lam, 1), optimal, rel_tol=0, abs_tol=1e-14)
    print("All four single-rail inputs attain the Helstrom success probability.")
    print("lambda  cutoff   JC success    Helstrom      gap       state tail bound")
    for lam in (0.05, 0.1, 0.2, 0.4, 0.7, 0.9):
        cutoff = max(2, ceil(log(1e-12) / log(lam)))
        direct = success(lam, cutoff)
        bias = series_bias(lam, cutoff)
        # Only original Fock levels m and m+1 can interfere in the energy readout.
        predicted_finite = 0.5 + bias / (1 - lam ** (2 * (cutoff + 1)))
        assert isclose(direct, predicted_finite, rel_tol=0, abs_tol=4e-14)
        state_tail = lam ** (cutoff + 1)
        series_tail = lam ** (2 * cutoff + 1)
        assert abs(direct - (0.5 + bias)) <= state_tail + series_tail + 4e-14
        optimal = 0.5 + lam / (1 + lam**2)
        gap = optimal - direct
        assert -state_tail - 4e-14 <= gap <= 2 * lam**5 + state_tail + 4e-14
        print(f"{lam:5.2f}  {cutoff:6d}   {direct:.9f}   {optimal:.9f}   "
              f"{gap:.3e}  {state_tail:.2e}")
