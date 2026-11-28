"""Persistent-role mark repair from two stationary Bell probes. Python 3 stdlib."""

from cmath import exp
from itertools import product
from math import asin, cos, isclose, sin, sqrt


# Flattened 2-by-2 matrices, in I,X,Y,Z order.
PAULI = ((1, 0, 0, 1), (0, 1, 1, 0), (0, -1j, 1j, 0), (1, 0, 0, -1))


def axis(direction):
    return tuple(sum(direction[k]*PAULI[1+k][i] for k in range(3)) for i in range(4))


def add_scaled(a, c, b, d):
    return tuple(c*x + d*y for x, y in zip(a, b))


def choi_coordinates(matrix):
    # |U>>/sqrt(2) in the known normalized Bell-Pauli basis.
    return tuple(sum(x.conjugate()*u for x, u in zip(p, matrix))/2 for p in PAULI)


def two_ports(z_axis, g_axis, drive, sign, role, address_phase, piston):
    phase = exp(1j*address_phase)
    rotation = add_scaled(PAULI[0], cos(drive), g_axis,
                          (1 if role else -1)*1j*sign*sin(drive))
    a, b = (rotation, z_axis) if role else (z_axis, rotation)
    left = choi_coordinates(tuple(phase*x for x in a))
    right = choi_coordinates(tuple(exp(1j*piston)*phase.conjugate()*x for x in b))
    return tuple(x*y for x in left for y in right)


def measure_grade_and_swap(choi, grade, mask_flag):
    # Grade zero has exactly one identity Choi vector. Grade one has neither.
    # A swap-odd result corresponds to mask_flag XOR grade equal to one.
    parity = (-1)**(grade ^ mask_flag)
    result = []
    for i, j in product(range(4), repeat=2):
        active = (i != 0 and j != 0) if grade else ((i == 0) != (j == 0))
        result.append((choi[4*i+j] + parity*choi[4*j+i])/2 if active else 0j)
    return result


def check_physical_amplitudes():
    frames = (
        ((0, 0, 1), (1, 0, 0)),
        ((1/3, 2/3, 2/3), (2/sqrt(5), -1/sqrt(5), 0)),
    )
    for z, g in frames:
        assert abs(sum(x*y for x, y in zip(z, g))) < 1e-15
        z_axis, g_axis = axis(z), axis(g)
        for drive, piston in product((0.0, -0.7, 0.31, 1.3), (0.13, -1.7)):
            base = two_ports(z_axis, g_axis, drive, 1, 0, 0.0, piston)
            for grade, flag in product(range(2), repeat=2):
                reference = measure_grade_and_swap(base, grade, flag)
                expected = (sin(drive)**2 if grade else cos(drive)**2)/2
                assert isclose(sum(abs(x)**2 for x in reference), expected, abs_tol=2e-14)
                for sign, role, x in product((-1, 1), range(2), (0.25, -1.17)):
                    raw = two_ports(z_axis, g_axis, drive, sign, role, x, piston)
                    output = measure_grade_and_swap(raw, grade, flag)
                    multiplier = sign**grade * (-1)**(role*flag)
                    assert max(abs(a - multiplier*b) for a, b in zip(output, reference)) < 2e-14
    print("all four flag combinations preserve the same output trash across addresses")


def residence(q):
    # Remaining waiting times when the accumulated mark parity is zero or
    # when it is one with an outstanding private mask. The target is (1,0).
    start, odd_with_mask = 1/q+2, 4
    assert isclose(start, 1+(1-q)*start + q*odd_with_mask/2)
    assert isclose(odd_with_mask, 1+q*start + (1-q)*odd_with_mask/2)
    p, o, tail_sum = 1.0, 0.0, 0.0
    for _ in range(5000):
        tail_sum += p+o
        p, o = (1-q)*p+q*o, (q*p+(1-q)*o)/2
    assert isclose(tail_sum, start, abs_tol=3e-12)
    return start


def drift_visibility(q, flip_probability):
    # Weight each unfinished boundary with odd accumulated role parity by z.
    # On such a boundary two different pixels have independent bit flips.
    z = (1-2*flip_probability)**2
    alpha = (1+z)/2
    p = 1-q
    det = (1-p*alpha)*(1-p*z/2) - q*q*alpha*z/2
    x = ((q/2)*(1-p*z/2) + (q*z/2)*(p/2))/det
    y = ((1-p*alpha)*(p/2) + q*alpha*(q/2))/det
    assert isclose(x, p*alpha*x + q*(1+z*y)/2, abs_tol=2e-14)
    assert isclose(y, q*alpha*x + p*(1+z*y)/2, abs_tol=2e-14)
    # Independent weighted absorption calculation without a deadline.
    even, odd, done = 1.0, 0.0, 0.0
    for _ in range(5000):
        incoming_odd = (q*even+p*odd)/2
        done += incoming_odd
        even, odd = alpha*(p*even + q*odd), z*incoming_odd
    assert isclose(x, done, abs_tol=5e-14)
    return x


def search_deadline(m, iterations, q, flip_probability=0.0):
    # p[k],o[k] track unfinished parity classes after k completed clean gates.
    p, o = [1.0]+[0.0]*(iterations-1), [0.0]*iterations
    done = 0.0
    z = (1-2*flip_probability)**2
    alpha = (1+z)/2
    ideal = sin((2*iterations + 1)*asin(1/sqrt(m)))**2
    for attempts in range(1, 10000):
        next_p, next_o = [0.0]*iterations, [0.0]*iterations
        for k in range(iterations):
            next_p[k] += alpha*((1-q)*p[k] + q*o[k])
            hit = (q*p[k] + (1-q)*o[k])/2
            next_o[k] += z*hit
            if k == iterations-1:
                done += hit
            else:
                next_p[k+1] += hit
        p, o = next_p, next_o
        assert done+sum(p)+sum(o) <= 1 + 2e-13
        if not flip_probability:
            assert isclose(done+sum(p)+sum(o), 1, abs_tol=2e-13)
        if done*ideal >= 0.95:
            return attempts, done*ideal
    raise AssertionError("deadline exceeded")


def main():
    check_physical_amplitudes()
    term = bessel = 1.0
    for k in range(1, 35):
        term *= -(0.7/k)**2
        bessel += term
    q = (1-bessel)/2
    print(f"q={q:.9f}, mean waiting time for a clean mark={residence(q):.9f}")
    for m, it, deadline in ((1024, 25, 215), (4096, 50, 400)):
        attempts, success = search_deadline(m, it, q)
        assert attempts == deadline
        print(f"M={m}, {it} clean marks: {attempts} raw packets, success {success:.9f}")
    delta = 1e-5
    assert isclose(drift_visibility(q, 0.5), q/(1+q))
    visibility = drift_visibility(q, delta)
    assert 1-visibility <= 2*delta*residence(q)
    print(f"per-pixel drift {delta:g}: completed-gate coherence {visibility:.12f}")
    for m, it, deadline in ((1024, 25, 216), (4096, 50, 403)):
        attempts, success = search_deadline(m, it, q, delta)
        assert attempts == deadline
        print(f"M={m}, {it} repaired marks with drift: {attempts} packets, "
              f"success at least {success:.9f}")


if __name__ == "__main__":
    main()
