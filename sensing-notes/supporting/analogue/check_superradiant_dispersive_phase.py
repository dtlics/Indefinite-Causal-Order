"""Finite lock-in confidence and thermally populated phase-sign interferometers."""

from math import ceil, comb, cos, exp, expm1, factorial, log, pi, sin, sqrt


def gamma_survival(shape, x):
    return exp(-x)*sum(x**k/factorial(k) for k in range(shape))


def paired_pilot_failure(pairs, alpha, photon_count, heterodyne_var, gain):
    variance = heterodyne_var/(2*photon_count)
    delta = sqrt(gain)-1
    factor = expm1(-log(alpha)/(pairs-1))
    # When both the mean error and the reported radius are below half the gap,
    # the confidence disk cannot intersect the passive unit disk.
    mean_tail = exp(-pairs*(delta/2)**2/variance)
    radius_tail = gamma_survival(pairs-1, pairs*(delta/2)**2/(variance*factor))
    return mean_tail+radius_tail


def switched_distance(n_mean, gain, vacuum_noise, phase_denominator):
    h = 1+vacuum_noise
    q = sqrt(gain)/h
    x = (n_mean/(1+n_mean))*q
    phi = pi/phase_denominator
    denominator = (1-x)**2 + 4*x*sin(phi/2)**2
    series = x*sin(phi)/denominator * (1+x**phase_denominator)/(1-x**phase_denominator)
    scale = 1/(h*(1+n_mean))
    direct = sum(x**n*abs(sin(n*phi)) for n in range(100*max(1, n_mean)))
    assert abs(series-direct)*scale < 1e-10
    return scale*series


def majority_error(count, distance):
    p = (1+distance)/2
    return sum(comb(count, k)*p**k*(1-p)**(count-k) for k in range((count+1)//2))


def verify_thermal_idler(gain, occupation):
    # Directly sum diagonal Fock amplitudes of the signal–idler squeezing unitary.
    for n in range(11):
        total = 0
        for thermal_photons in range(180):
            nt = thermal_photons
            thermal_weight = (occupation/(1+occupation))**nt/(1+occupation)
            diagonal = sum((-1)**j*comb(n,j)*comb(nt,j)*(gain-1)**j
                           for j in range(min(n,nt)+1))
            total += thermal_weight * gain**(-(n+2)/2-nt) * diagonal
        h = 1+(gain-1)*(1+occupation)
        assert abs(total-(sqrt(gain)/h)**n/h) < 1e-11


def main():
    for gain in (1.002, 1.4, 2):
        for occupation in (0, 0.7, 2):
            verify_thermal_idler(gain, occupation)
    for pairs in (32, 40):
        alpha, photons, het_var, gain = 0.05, 100, 1.5, 1.14
        tail = paired_pilot_failure(pairs, alpha, photons, het_var, gain)
        print(f"gain pilots: pairs={pairs}, coverage={1-alpha:.2f}, power>={1-tail:.8f}")
    n_mean = 64
    gain = 1+0.1/n_mean
    for idler_n in (0, 0.5, 1):
        b = (gain-1)*(idler_n+1)
        print(f"idler={idler_n}: Dswitch={switched_distance(n_mean, gain, b, 4*n_mean):.9f}")
    distance = switched_distance(n_mean, gain, 2*(gain-1), 4*n_mean)
    n_switch = next(n for n in range(1, 200, 2) if majority_error(n, distance) <= 0.05)
    theta = pi/(4*n_mean)
    root_fidelity = 1/(1+2*n_mean*sin(theta/2)**2)
    n_passive = ceil(log(1-0.9**2)/(2*log(root_fidelity)))
    assert abs(1/(1+n_mean*(1-cos(theta))) - root_fidelity) < 1e-12
    real = sqrt(gain)*cos(theta)-1
    detuning_ratio = sqrt(gain)*sin(theta)/real
    pole_strength = real*(1+detuning_ratio**2)
    z = 1+pole_strength/(1-1j*detuning_ratio)
    assert abs(z-sqrt(gain)*complex(cos(theta), sin(theta))) < 1e-12
    print(f"one-pole example: detuning/linewidth={detuning_ratio:.7f}, strength/linewidth={pole_strength:.7f}")
    print(f"switch packets={n_switch}, error={majority_error(n_switch,distance):.9f}, "
          f"passive packets>={n_passive}, one-passive-D<={sqrt(n_mean)*sin(theta):.9f}")
    for n in (2, 7, 23):
        for occupied_fraction in (0.1, 0.5, 0.91):
            overlap_sq = (1-4*occupied_fraction*(1-occupied_fraction)*sin(theta)**2)**n
            assert overlap_sq >= cos(theta)**(2*n)-1e-12


if __name__ == "__main__":
    main()
