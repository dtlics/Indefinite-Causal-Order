"""Finite correlated-triplet sensing checks. Python standard library only."""

from math import asin, ceil, comb, cos, exp, factorial, log, log1p, pi, prod, sin


def bessel(n, x):
    term = (x / 2)**n / factorial(n)
    total = term
    for k in range(1, 40):
        term *= -(x / 2)**2 / (k * (n + k))
        total += term
    return total


def triplet_mean(amplitudes, biphase=0.0, phase_sd=0.0):
    return -2 * sum(
        (-1)**((n-1)//2) * prod(bessel(n, x) for x in amplitudes)
        * cos(n * biphase) * exp(-n*n*phase_sd**2/2) for n in range(1, 20, 2)
    )


def grid_integral(amplitudes, phase, points=96):
    a, b, c = amplitudes
    t = [2*pi*j/points for j in range(points)]
    return sum(-sin(a*cos(x))*sin(b*cos(y))*sin(c*cos(x+y+phase))
               for x in t for y in t) / points**2


def majority_errors(n, bias):
    # Error for k surviving fair-prior signs. An even tie is broken fairly.
    values = [0.5]
    tie = 1.0
    for k in range(1, n+1):
        if k % 2:
            values.append(values[-1] - bias * tie / 2)
        else:
            values.append(values[-1])
            tie *= (k-1)/k * (1-bias*bias)
    return values


def parity_error(n, survival, bias):
    errors = majority_errors(n, bias)
    if survival == 1:
        return errors[-1]
    modal = int((n+1)*survival)
    numerator, mass = errors[modal], 1.0
    weight = 1.0
    for k in range(modal, 0, -1):
        weight *= k*(1-survival)/((n-k+1)*survival)
        mass += weight
        numerator += weight*errors[k-1]
    weight = 1.0
    for k in range(modal, n):
        weight *= (n-k)*survival/((k+1)*(1-survival))
        mass += weight
        numerator += weight*errors[k+1]
    return numerator/mass


def first_passing(survival, bias):
    lo, hi = 0, ceil(6/(survival*bias*bias))
    assert parity_error(hi, survival, bias) < .05
    while hi-lo > 1:
        mid = (lo+hi)//2
        if parity_error(mid, survival, bias) <= .05:
            hi = mid
        else:
            lo = mid
    return hi


def stationary_lower_bound(d, contrast):
    return ceil(.9*log(19) /
                (d**-6 * contrast * log((1+contrast)/(1-contrast))))


def sign_digitizer_contrast(phase_sd):
    if phase_sd == 0:
        return 0.5  # Integral of the triangular autocorrelation of sign(cos).
    return (16/pi**3)*sum((-1)**((n-1)//2)*exp(-n*n*phase_sd**2/2)/n**3
                          for n in range(1, 100, 2))


def brute_error(n, survival, bias):
    p = (1+bias)/2
    error = 0.0
    for k in range(n+1):
        for kplus in range(k+1):
            if 2*kplus <= k:
                probability = (comb(n,k) * survival**k * (1-survival)**(n-k)
                               * comb(k,kplus) * p**kplus * (1-p)**(k-kplus))
                error += probability * (0.5 if 2*kplus==k else 1.0)
    return error


if __name__ == "__main__":
    for amplitudes, phase in [((.7,.7,.7), 0.0), ((.52,.64,.7), .43), ((.4,.8,.6), pi)]:
        assert abs(triplet_mean(amplitudes, phase)-grid_integral(amplitudes,phase)) < 2e-14
        assert abs(triplet_mean(amplitudes,phase)+triplet_mean(amplitudes,phase+pi)) < 2e-14
    for n in (1, 2, 7, 18, 30):
        assert abs(brute_error(n, .512, .31)-parity_error(n, .512, .31)) < 2e-14
    for a in (.5, .6, .7):
        contrast = abs(triplet_mean([a]*3))
        jittered = abs(triplet_mean([a]*3, phase_sd=.35))
        ideal = first_passing(1, contrast)
        loss = first_passing(.8**3, .9**3*contrast)
        noisy = first_passing(.8**3, .9**3*jittered)
        lower = stationary_lower_bound(8, jittered)
        print(f"a={a:.1f}: C={contrast:.9f} C_jitter={jittered:.9f}; "
              f"ideal {ideal:,} noisy {loss:,} noisy+jitter {noisy:,}; "
              f"d=8 stationary necessary {lower:,}")
    assert first_passing(1, sign_digitizer_contrast(0)) == 9
    assert first_passing(1, sign_digitizer_contrast(.35)) == 11
    mu = 1.5*exp(-.35**2/2)
    variance = (465+45*exp(-2*.35**2))/16 - mu**2
    broadband = ceil(2*(variance+(27+mu)*mu/3)*log(20)/mu**2)
    assert broadband == 129
    conditional_bias = .9**3*abs(triplet_mean([.7]*3, phase_sd=.35))
    physical_contrast = abs(triplet_mean([.7]*3, phase_sd=.35))
    for d in (8, 16):
        interleaved = ceil(((d+d*d)*asin(.9)/(2*asin(physical_contrast)))**2)
        print("fixed spatial order, dimension", d, "minimum launch triplets", interleaved)
    full_triple = .8**3
    presence = ceil(-log(20)/log1p(-full_triple*(1-exp(-conditional_bias**2/8))))
    print("ordinary sign-only and broadband cube", 9, 11, broadband)
    print("routed coupled-versus-independent, simultaneous per-class 95% guarantee", presence)
    repeats = 120
    per_mode = 1 - (1-8**-2)**repeats
    block_survival = per_mode**3
    batches = first_passing(block_survival, physical_contrast)
    assert batches == 984 and batches*repeats == 118_080
    print("stationary, repeated source phase, all three heralds", block_survival,
          "consecutive errors", parity_error(batches-1, block_survival, physical_contrast),
          parity_error(batches, block_survival, physical_contrast),
          "independent source holds", batches, "launched triplets", batches*repeats)
    p = 8**-2
    same_first = p**3 * (1-(1-p)**(3*repeats)) / (1-(1-p)**3)
    for fraction, count in [(0.05, 392_221), (0.10, 98_318)]:
        bias = physical_contrast * (fraction + (1-fraction)*same_first/block_survival)
        assert parity_error(count-1, block_survival, bias) > .05
        assert parity_error(count, block_survival, bias) <= .05
        print("unflagged held-block fraction", fraction, "triplets", count*repeats)
