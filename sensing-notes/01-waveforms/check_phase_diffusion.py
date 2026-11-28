"""Verify the phase-channel dilation, finite-time decisions, and timing controls."""
from cmath import exp as cexp
from math import asin, comb, e, exp, isclose, pi, sin, sqrt


def binomial_tail(n, p, threshold):
    return sum(comb(n, k)*p**k*(1-p)**(n-k) for k in range(threshold, n + 1))


def check_horizontal(z, derivative):
    remainder = 1 - abs(z)**2
    overlap = z.conjugate()*derivative
    # Derivative of sqrt(1-|z|^2) times a locally chosen phase.
    env_derivative = (-overlap.real - 1j*overlap.imag)/sqrt(remainder)
    assert abs(overlap + sqrt(remainder)*env_derivative) < 1e-12
    assert isclose(abs(derivative)**2 + abs(env_derivative)**2,
                   abs(derivative)**2/remainder, rel_tol=1e-12)


def shape_overlap_deficit(x):
    a, b = exp(-x), exp(-x*x)
    return 1 - a*b - sqrt((1-a*a)*(1-b*b))


if __name__ == "__main__":
    d, eta, visibility = 128, 0.8, 0.9
    for t in (0.01, 0.1, 0.5, 1.0, 2.0):
        for omega in (-0.25, 0.0, 0.75):
            z = cexp((-1+1j*omega)*t)
            for dz in (1j*t*z, -t*z, (0.3j-0.7)*t*z):
                check_horizontal(z, dz)
            assert t*abs(z)**2/(1-abs(z)**2) < 0.5
    for i in range(-800, 401):
        x = 10**(i/100)
        assert -3e-15 <= shape_overlap_deficit(x) <= x + 3e-15

    angular_gap, t = 1.0, 0.5  # time units D^-1
    p = (1 + eta*visibility*exp(-t)*sin(angular_gap*t/2))/2
    frequency_success = binomial_tail(61, p, 31)
    frequency_lower = 2*d*asin(0.6)**2/angular_gap**2
    assert isclose(frequency_success, 0.8022792579722775)
    assert isclose(frequency_lower, 106.00798131665576)
    print(f"Line center: success {frequency_success:.9f} in 30.5/D; ordinary >= {frequency_lower:.6f}/D")
    surviving_p = (1 + visibility*exp(-t)*sin(angular_gap*t/2))/2
    flagged_success = 0
    for k in range(50):
        surviving_weight = comb(49, k)*eta**k*(1-eta)**(49-k)
        tie = comb(k, k//2)*(surviving_p*(1-surviving_p))**(k//2) if k % 2 == 0 else 0
        flagged_success += surviving_weight * (binomial_tail(k, surviving_p, k//2+1) + tie/2)
    assert isclose(flagged_success, 0.8019271932555265)
    print(f"Flag-aware votes: {flagged_success:.9f} in 24.5/D, including every attempt.")

    x, n, threshold = 0.2, 85, 7
    dark_diffusion = eta*(1 - visibility*exp(-x))/2
    dark_frozen = eta*(1 - visibility*exp(-x*x))/2
    success = (binomial_tail(n, dark_diffusion, threshold),
               1-binomial_tail(n, dark_frozen, threshold))
    assert isclose(success[0], 0.8034180296108456)
    assert isclose(success[1], 0.8232939768794592)
    shape_lower = d*(1-2*sqrt(0.8*0.2))
    print(f"Line shape: success {success} in 17 t0; ordinary >= {shape_lower:.6f} t0")

    local_ratio = d*eta*visibility**2/(4*e)
    assert isclose(local_ratio, 7.62834809213103)
    print(f"Local line-center information per unit exposure ratio >= {local_ratio:.6f}")
    diffusion, wavevector, residence = 0.5, 2.0, 0.25
    phase_rate = diffusion*wavevector**2
    drift_rate = eta*visibility**2/(2*e*diffusion)
    localization = sqrt((e/(eta*visibility**2)-1)*diffusion*residence)
    camera_rate = residence/(2*(diffusion*residence+0.10**2))
    assert isclose(1/(2*phase_rate), residence)
    assert 0.631 < localization < 0.633 and 0.925 < camera_rate < 0.927
    print(f"Tracer example: {49*residence:.2f} versus >= {frequency_lower/phase_rate:.3f} s.")
    print(f"Localization threshold {localization:.4f} um; rates {drift_rate:.4f}, {camera_rate:.4f}")
    # The same physical endpoint phase on two ordinary queries cancels under X echo.
    for y1, y2 in ((pi/3, pi/7), (0.0, pi), (1.12, -2.3)):
        # X P(y2) X P(y1) has these diagonal entries.
        diagonal = (cexp(1j*y2), cexp(1j*y1))
        assert abs(diagonal[1]/diagonal[0] - cexp(1j*(y1-y2))) < 3e-15
