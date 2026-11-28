"""Check circulation calibration and the two returned OAM-mode interferometers."""

import cmath
import math


def dispersion(k, depth, tension_over_density):
    return math.sqrt((9.81*k + tension_over_density*k**3)*math.tanh(k*depth))


def fixed_frequency_k(omega, current, depth, tension_over_density, guess):
    lo, hi = guess/2, 2*guess
    for _ in range(70):
        k = (lo+hi)/2
        if dispersion(k, depth, tension_over_density) + current*k < omega:
            lo = k
        else:
            hi = k
    return (lo+hi)/2


def shift(mode, charge):
    return {m+charge: amplitude for m, amplitude in mode.items()}


def mirror(mode, angle):
    return {-m: amplitude*cmath.exp(2j*m*angle) for m, amplitude in mode.items()}


def sample(mode, coeff):
    return {m: amplitude*coeff(m) for m, amplitude in mode.items()}


def phase_info(weight, eta_plus, eta_minus):
    detected = weight*eta_plus + (1-weight)*eta_minus
    return 4*weight*(1-weight)*eta_plus*eta_minus/detected


def main():
    depth, wavelength, a = .05, .08, .072/1000
    k = 2*math.pi/wavelength
    omega = dispersion(k, depth, a)
    th = math.tanh(k*depth)
    cg = ((9.81+3*a*k**2)*th+(9.81*k+a*k**3)*depth*(1-th**2))/(2*omega)
    u = 1e-7
    dk = (fixed_frequency_k(omega, u, depth, a, k)
          - fixed_frequency_k(omega, -u, depth, a, k))/(2*u)
    assert abs(dk + k/cg) < 2e-6
    print(f"c_p={omega/k:.6f}, c_g={cg:.6f} m/s, |d phase/d circulation|={k/cg:.6f}.")
    alpha = -.21
    ab = lambda m: cmath.exp(1j*math.pi*(abs(m)-abs(m-alpha)))
    model = lambda m: (.38 + .16*math.cos(m))*cmath.exp(1j*(.07*m*m-.31*m))
    for q in (1, 2, 5):
        assert abs(ab(q)*ab(-q).conjugate() - cmath.exp(2j*math.pi*alpha)) < 1e-13
        for m in (-3, 0, 2):
            psi = {m: 1}
            forward = shift(sample(shift(psi, q), model), -q)
            reverse = shift(sample(shift(psi, -q), model), q)
            for bias in (.12, 1.13, 2.54):
                sw = abs(forward[m] + cmath.exp(1j*bias)*reverse[m])**2/4
                modes = sample({m+q: 1/math.sqrt(2), m-q: 1/math.sqrt(2)}, model)
                fixed = abs(modes[m+q] + cmath.exp(1j*bias)*modes[m-q])**2/2
                assert abs(sw-fixed) < 1e-13
            angle_a, angle_b = .23, -.41
            first = mirror(sample(mirror(psi, angle_a), model), angle_b)[m]
            other = mirror(sample(mirror(psi, angle_b), model), angle_a)[m]
            assert abs(first/other - cmath.exp(4j*m*(angle_a-angle_b))) < 1e-13
    for ep, em in ((.64, .25), (.1, .95), (1, 1)):
        weight = math.sqrt(em)/(math.sqrt(ep)+math.sqrt(em))
        target = 4*ep*em/(math.sqrt(ep)+math.sqrt(em))**2
        assert abs(phase_info(weight, ep, em)-target) < 1e-13
        assert max(phase_info(j/5000, ep, em) for j in range(5001)) <= target+1e-13
    print("Grating return, conventional mode fringe, mirror phase and loss optimum agree.")


if __name__ == "__main__":
    main()
