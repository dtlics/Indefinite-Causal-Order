"""Check the optical search filters, optimized ring, and finite example.

Standard library only. The finite example and closed forms are deterministic.
The seeded complex-amplitude tests independently evaluate the loss-binomial
overlaps, detector equations, and ring scattering on finite time-bin packets.
"""

import cmath
import math
import random


def close(left, right, tol=1e-9):
    assert abs(left-right) <= tol * max(1, abs(left), abs(right)), (left, right)


def random_amplitude(rng):
    return cmath.rect(rng.uniform(0.07, 0.98), rng.uniform(-math.pi, math.pi))


def material(t0, t1):
    return 1-abs(t0)**2, 1-abs(t1)**2, abs(t1-t0)**2


def check_filter(t0, t1):
    p0, p1, contrast = material(t0, t1)
    a = 1-t0.conjugate()*t1
    b = math.sqrt(p0*p1)
    c = b/a.conjugate()
    z = t0.conjugate()*t1+b*c
    v = 1-p1*(1-abs(c)**2)
    coefficient = abs(1-z)**2/(1-v)
    close(coefficient, contrast/p1)
    assert abs(c)<1 and abs(z)**2<=v+1e-12
    for n in (1, 3, 11, 31):
        # Expand each marked loss-number record before taking overlaps.
        cross = 0j
        kept = 0.
        for ell in range(n+1):
            weight = math.sqrt(math.comb(n, ell))
            null = weight*t0**(n-ell)*p0**(ell/2)
            alternative = weight*t1**(n-ell)*(math.sqrt(p1)*c)**ell
            cross += null.conjugate()*alternative
            kept += abs(alternative)**2
        close(cross, z**n)
        close(kept, v**n)
        assert abs(1-cross)**2 <= n*coefficient*(1-kept)+1e-10


def ring(t, w):
    return (t-w.conjugate())/(1-w*t)


def time_bin_ring(t, w, steps):
    """Drive a flat single-photon packet and collect all output and internal loss."""
    surviving_energy = 0.
    absorbed_energy = 0.
    cavity = 0j
    coupler = math.sqrt(1-abs(w)**2)
    incident = 1/math.sqrt(steps)
    in_mode = 0j
    for step in range(steps+1000):
        drive = incident if step<steps else 0.
        output = -w.conjugate()*drive+coupler*cavity
        to_sample = coupler*drive+w*cavity
        cavity = t*to_sample
        absorbed_energy += (1-abs(t)**2)*abs(to_sample)**2
        surviving_energy += abs(output)**2
        if step<steps:
            in_mode += incident*output
    close(surviving_energy+absorbed_energy+abs(cavity)**2, 1)
    return in_mode, absorbed_energy


def optimized_ring(k, t0, t1):
    p0, p1, contrast = material(t0, t1)
    d = 1-1/k
    x = k*p0*p1/contrast
    expected = (x+math.sqrt(x*x+4*d*x))/(2*d)
    lam = expected*d*contrast
    b = (k-1)*p0*t1+p1*t0
    c = (k-1)*p0*abs(t1)**2+p1*abs(t0)**2
    return b.conjugate()/(c+lam), expected


def optical_stats(k, t0, t1, w):
    r0, r1 = ring(t0, w), ring(t1, w)
    per_shot_dose = ((k-1)*(1-abs(r0)**2)+1-abs(r1)**2)/k
    # Directly subtract the common spatial amplitude and count dark photons.
    mean_mode = ((k-1)*r0+r1)/k
    contributions = [abs(r0-mean_mode)**2/k]*(k-1)+[abs(r1-mean_mode)**2/k]
    dark = sum(contributions)
    close(contributions[-1]/dark, 1-1/k)
    return per_shot_dose/dark, r0, r1


def check_design(k, t0, t1, rng):
    w, expected = optimized_ring(k, t0, t1)
    assert abs(w)<1
    actual, r0, r1 = optical_stats(k, t0, t1, w)
    close(actual, expected)
    for _ in range(6):
        comparison = optical_stats(k, t0, t1, random_amplitude(rng))[0]
        assert actual<=comparison+1e-9

    alpha = .35
    sample_amplitude, bypass = math.sqrt(alpha), math.sqrt(1-alpha)
    norm = abs(sample_amplitude*r0)**2+bypass**2
    marked_dark = abs(bypass*sample_amplitude*r1-sample_amplitude*r0*bypass)**2/norm
    dose = alpha*((k-1)*(1-abs(r0)**2)+1-abs(r1)**2)/marked_dark
    close(dose, (1-1/k)*expected*(1+alpha*abs(r0)**2/(1-alpha)))


def main():
    rng = random.Random(2791)
    for _ in range(100):
        t0, t1 = random_amplitude(rng), random_amplitude(rng)
        check_filter(t0, t1)
        check_design(rng.choice((4, 7, 32)), t0, t1, rng)

    t, w = .8+.15j, .67-.1j
    packet_error = []
    for length in (100, 1000, 10000):
        returned, lost = time_bin_ring(t, w, length)
        packet_error.append(abs(returned-ring(t, w))+abs(lost-(1-abs(ring(t, w))**2)))
    assert packet_error[2] < .15*packet_error[1] < .0225*packet_error[0]

    k, delta = 1024, .1
    t0, t1 = math.sqrt(.90), math.sqrt(.80)
    p0, p1, contrast = material(t0, t1)
    x, d = k*p0*p1/contrast, 1-1/k
    lower = x*(math.sqrt(d)-math.sqrt(delta))**2
    cap = 1194
    promised = cap*((math.sqrt(d)-math.sqrt(cap/x))**2-delta)
    w, upper = optimized_ring(k, t0, t1)
    check_design(k, t0, t1, rng)
    close(lower, 3248.1418303202972)
    close(promised, 289.55112019060914)
    close(upper, 6964.971861244071)
    print(f"K={k}, intensity transmissions 0.90 and 0.80: x={x:.6f}")
    print(f"Null lower at 90%: {lower:.6f}; marked lower with cap {cap}: {promised:.6f}")
    print(f"Uniform-address optimized marked dose: {upper:.6f}; feedback w={w:.9f}")
    print("Passed 100 complex-amplitude tests, Fock loss bins, spatial and local "
          "receivers, six alternative couplers per test, and a finite pulse.")


if __name__ == "__main__":
    main()
