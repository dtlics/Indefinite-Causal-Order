"""Fourier bins, spectral self phase, and ordinary simulation of the two-window switch."""
import cmath
import math


def evolve(initial, orientation, alpha, self_phase):
    z, phase = initial
    w = orientation * alpha
    return z+w, phase+self_phase+(w*z.conjugate()).imag


def number_rotation(state, angle):
    return cmath.exp(1j*angle)*state[0], state[1]


def distance(a, b):
    return abs(a[0]-b[0]) + abs(cmath.exp(1j*a[1])-cmath.exp(1j*b[1]))


def sampled_pulse(offset, radius, phase, pieces=8192):
    # Exact displacements for each subinterval with its scalar set to zero.
    # Error after composition is the sum of internal subinterval-loop phases.
    state = (0j, 0.)
    start = radius*cmath.exp(1j*phase)
    angular_rate = 2*math.pi*offset
    if angular_rate == 0:
        one_step = start / pieces
    else:
        one_step = start*(cmath.exp(1j*angular_rate/pieces)-1)/(1j*angular_rate)
    for index in range(pieces):
        state = evolve(state, cmath.exp(1j*angular_rate*index/pieces), one_step, 0.)
    return state


if __name__ == "__main__":
    radius = math.sqrt(math.pi/2)
    phi = .53
    for offset in (-7,-1,0,1,6):
        scalar = radius**2/(2*math.pi*offset) if offset else 0.
        alpha = radius*cmath.exp(1j*phi) if offset == 0 else 0j
        approx = sampled_pulse(offset, radius, phi)
        assert distance(approx, (alpha,scalar)) < 2e-6
        initial = (.3-.4j, -.2)
        ab = evolve(evolve(initial,1,alpha,scalar), 1j, alpha,scalar)
        ba = evolve(evolve(initial,1j,alpha,scalar), 1,alpha,scalar)
        # On one branch dress the two fixed-time unknown gates by known rotations.
        routed = number_rotation(initial,-math.pi/2)
        routed = evolve(routed,1,alpha,scalar)
        routed = number_rotation(routed,math.pi)
        routed = evolve(routed,1j,alpha,scalar)
        routed = number_rotation(routed,-math.pi/2)
        assert distance(routed,ba) < 1e-12
        assert abs(ab[0]-ba[0]) < 1e-12
        assert abs(cmath.exp(1j*(ab[1]-ba[1]))-cmath.exp(2j*abs(alpha)**2)) < 1e-12
        state = (0j,0.)
        for orientation in (1,1j,-1,-1j):
            state = evolve(state,orientation,alpha,scalar)
        desired_phase = math.pi if offset == 0 else 1/offset
        assert distance(state,(0j,desired_phase)) < 2e-12
        print(f"offset={offset:+2d}, one-window self phase={scalar:.8f}, "
              f"closed-square address phase={state[1]:.8f}")
    for n in (0,1,5):
        print(f"two-window oscillator overlap, initial occupation={n}: "
              f"{math.exp(-(2*n+1)*radius**2):.9g}")
    # Unknown-strength flag preparation, randomized calibrated attenuation.
    for theta in (math.pi, 2*math.pi, 3.3*math.pi, 20*math.pi):
        levels = 2048
        average = sum(math.cos((j+.5)*theta/(2*levels))**2 for j in range(levels))/levels
        integral = (1+math.sin(theta)/theta)/2
        assert abs(average-integral) <= theta/(8*levels)
        assert integral <= (1+1/math.pi)/2 + 1e-14
    radius_bound = math.sqrt((1+1/math.pi)/2)
    guaranteed = math.sin(13*math.asin(1/8))**2 - 12*radius_bound**27
    assert .95338 < guaranteed < .95339
    print(f"Unknown strength on 64 grid points: 324 shaped pulses, success >= {guaranteed:.8f}")
    print("Direct drive integration, full conjugated histories and square phases passed.")
