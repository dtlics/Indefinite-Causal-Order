"""One-mode-pair Sakharov phase readout and passive-dwell circuit.

Python 3 standard library. Fisher information is per complex Fourier
coefficient for one independent momentum pair, in inverse square radians.
"""

from cmath import exp as cexp
from math import acos, cos, exp, factorial, isclose, pi, sin, sqrt


def spectrum(pair_strength, thermal, eta):
    factor = 2*thermal + 1
    a = 1 - eta + eta*factor*(1 + 2*pair_strength)
    b = 2*eta*factor*sqrt(pair_strength*(1 + pair_strength))
    return a, b


def information(a, b):
    nu2 = (a-b)*(a+b)
    return b*b/nu2, 2*b*b/(nu2+1)


def thermal_spectral_qfi(a, b, cutoff=75):
    """Direct spectral sum over transitions (j,k) to (j+1,k+1)."""
    nu = sqrt((a-b)*(a+b))
    q = (nu-1)/(nu+1)
    squared_cosh_sinh = (b/(2*nu))**2
    total = 0.0
    for j in range(cutoff):
        for k in range(cutoff):
            lower = (1-q)**2 * q**(j+k)
            upper = lower*q*q
            if lower:
                total += 4*lower*((1-q*q)**2/(1+q*q)) * squared_cosh_sinh*(j+1)*(k+1)
                assert upper <= lower
    return total


def gamma_survival(count, scaled_threshold):
    return exp(-scaled_threshold)*sum(scaled_threshold**j/factorial(j) for j in range(count))


def equal_errors(count, ratio):
    lo, hi = 0.0, 10*count*ratio
    for _ in range(75):
        t = (lo+hi)/2
        false_large = gamma_survival(count, t)
        false_small = 1 - gamma_survival(count, t/ratio)
        if false_large > false_small:
            lo = t
        else:
            hi = t
    return t, false_large, false_small


def check_measurement():
    for strength, thermal, eta in ((0.5, 0, 1), (0.5, 0, 0.8), (0.5, 0.25, 0.8)):
        a, b = spectrum(strength, thermal, eta)
        snap, quantum = information(a, b)
        angle = acos(-b/a)
        local = (b*sin(angle)/(a+b*cos(angle)))**2
        assert isclose(local, snap, rel_tol=5e-14)
        assert isclose(thermal_spectral_qfi(a, b), quantum, rel_tol=2e-13)
        assert snap <= quantum*(1+1e-14)
        print(f"n={strength:g}, thermal={thermal:g}, eta={eta:g}: "
              f"density FI {snap:.8f}, output QFI {quantum:.8f}")
    assert isclose(snap, 108/61) and isclose(quantum, 108/43)
    delta = pi/6
    angle = acos(-b*cos(delta)/a)
    large, small = (a+b*cos(angle-delta)), (a+b*cos(angle+delta))
    ratio = large/small
    w = b*sin(delta)/sqrt(a*a-(b*cos(delta))**2)
    assert isclose(ratio, (1+w)/(1-w))
    for count, expected in ((7, 0.05459334976628), (8, 0.043018598779074)):
        threshold, low_error, high_error = equal_errors(count, ratio)
        assert isclose(low_error, high_error, abs_tol=1e-14)
        assert isclose(low_error, expected, abs_tol=1e-13)
    print(f"60-degree phase separation: variance ratio {ratio:.9f}, "
          f"8-image threshold {threshold:.9f} times the smaller variance, "
          f"each conditional error {low_error:.9f}")


def check_routed_vacuum():
    # Pair Fock states |n,n>, n=0,...,5, with a normalized test input U|0>.
    # The order is entangled with a reference, and the dwell has a vacuum phase.
    size = 6
    amplitudes = [(0.53*cexp(0.67j))**n for n in range(size)]
    norm = sqrt(sum(abs(a)**2 for a in amplitudes))
    amplitudes = [a/norm for a in amplitudes]
    phases = [cexp(1j*(0.43 - 1.17*n)) for n in range(size)]
    control_reference = ((0.3, 0.4j), (sqrt(0.35), -sqrt(0.4)))
    assert isclose(sum(abs(x)**2 for row in control_reference for x in row), 1)
    switched, routed = {}, {}
    mean_switch, mean_routed = 0.0, 0.0
    for order, ref_row in enumerate(control_reference):
        for ref, weight in enumerate(ref_row):
            for n, amplitude in enumerate(amplitudes):
                # Order 0 exposes the created pair to R. Order 1 exposes vacuum.
                switched[order, ref, n, 0] = weight*amplitude*phases[n if order == 0 else 0]
                data, spare = n, 0
                if order == 1:
                    data, spare = spare, data
                value = weight*amplitude*phases[data]
                mean_routed += 2*data*abs(value)**2
                if order == 1:
                    data, spare = spare, data
                routed[order, ref, data, spare] = value
                if order == 0:
                    mean_switch += 2*n*abs(weight*amplitude)**2
    assert switched == routed and isclose(mean_switch, mean_routed)
    print("routed vacuum spare restored: all control/reference/target amplitudes and dwell exposure agree")


if __name__ == "__main__":
    check_measurement()
    check_routed_vacuum()
