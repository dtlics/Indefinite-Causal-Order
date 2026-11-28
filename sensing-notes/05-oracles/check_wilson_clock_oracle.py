"""Two-time sign retrieval, finite Grover budgets, and direct frequency-sideband checks."""

from cmath import exp as cexp
from math import asin, cos, pi, sin


def j0(x):
    total = term = 1.0
    for n in range(1, 40):
        term *= -(x / (2*n))**2
        total += term
    return total


def bin_left(n, p, k):
    term = total = (1 - p)**n
    for hits in range(1, k+1):
        term *= (n - hits + 1)*p / (hits*(1-p))
        total += term
    return total


def check_herald(amplitude, mismatch, signs):
    for phi in (0.1, 0.8, 2.1):
        phase0 = amplitude*cos(phi)
        phase1 = -amplitude*cos(phi + mismatch)
        center, halfdiff = (phase0+phase1)/2, (phase0-phase1)/2
        for sector in (-1, 1):
            for s in signs:
                u, v = cexp(1j*phase0*sector*s), cexp(1j*phase1*sector*s)
                common = cexp(1j*center*sector*s)
                assert abs((u+v)/2 - common*cos(halfdiff)) < 1e-12
                assert abs((u-v)/2 - 1j*sector*s*common*sin(halfdiff)) < 1e-12


def time_bin_spectrum(M, k, a, phi, sector):
    amplitudes = [cexp(1j*sector*a*cos(2*pi*k*j/M+phi)) for j in range(M)]
    return [abs(sum(z*cexp(-2j*pi*r*j/M) for j,z in enumerate(amplitudes))/M)**2
            for r in range(M)]


if __name__ == "__main__":
    for error in (0, .03, -.04):
        check_herald(.7, error, (-1, 1))

    A, epsilon, attempts, queries, sites = .7, .03, 90, 12, 256
    p = (1-j0(2*A*cos(epsilon/2)))/2
    wrong = (1-j0(2*A*sin(epsilon/2)))/2
    grover = sin((2*queries+1)*asin(1/sites**.5))**2
    timeout = bin_left(attempts, p, queries-1)
    ideal_readout = grover*(1-timeout) - attempts*wrong
    with_loss = .9999**attempts * (ideal_readout - attempts*.0001)
    assert .960 < with_loss < .962
    assert (242+1)/256 < .95 <= (243+1)/256
    print(f"sign herald {p:.10f}, unheralded timing error {wrong:.10f}; "
          f"timeout {timeout:.8f}, noisy search success >= {with_loss:.8f}")

    # After summing over all failed attempts, the two-address coherence is
    # E(sin a_i sin a_j) / [1-E(cos a_i cos a_j)].
    for left, right in ((.68, .72), (.7, .7), (.69, .714)):
        dd, ss = j0(left-right), j0(left+right)
        stay, fire = (dd+ss)/2, (dd-ss)/2
        overlap = fire/(1-stay)
        assert abs(overlap - 1 + (1-dd)/(1-stay)) < 1e-12
        partial = sum(fire * stay**r for r in range(250))
        assert abs(partial-overlap) < 1e-12
    attempts = 110
    p_min = (1-j0(2*.68*cos(epsilon/2)))/2
    max_error = (1-j0(2*.72*sin(epsilon/2)))/2
    accepted_error = .04**2/(8*p_min)
    timeout = bin_left(attempts, p_min, queries-1)
    robust = .9999**attempts * (
        grover - timeout - queries*accepted_error - attempts*(max_error+.0001))
    assert .9578 < robust < .9579
    print(f"unequal gains, p_min {p_min:.8f}, accepted gate error <= {accepted_error:.8f}, "
          f"timeout {timeout:.8f}, success >= {robust:.8f}")

    # Bound alias amplitudes n=1±M by including all |n|>=5.
    M, amin, amax, visibility, survival = 257, .10, .12, .9, .8
    r = amax/2
    alias = 2*r**5/120/(1-r/6)
    first = amin/2-amin**3/16-alias
    other = r**2/2 + 2*r**3/6/(1-r/4)
    for k, a, phi in [(8,.1,.13), (17,.12,1.7), (39,.11,.85)]:
        for sector in (-1,1):
            values = time_bin_spectrum(M,k,a,phi,sector)
            assert abs(sum(values)-1)<1e-12
            assert values[k]+values[-k] >= 2*first**2
            assert max(values[l]+values[-l] for l in range(8,40) if l!=k) <= 2*other**2
    floor = survival*2*(1-visibility)/M
    correct = floor+survival*visibility*2*first**2
    leakage = floor+survival*visibility*2*other**2
    alarm = 32*(1-bin_left(4000,floor,9))
    miss = bin_left(4000,correct,9) + 31*(1-bin_left(4000,leakage,9))
    assert alarm<.00856 and miss<.0368
    print(f"fixed-route Fourier: false alarm <= {alarm:.8f}, "
          f"wrong or missed active label <= {miss:.8f}")
