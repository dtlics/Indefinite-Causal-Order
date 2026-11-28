"""Exact residue and envelope-peak certificates, plus an independent oscillator integration."""
from collections import defaultdict
from fractions import Fraction as F
from math import ceil, cos, isqrt, pi, prod, sin, sqrt


def design(highest_offset, length, direct):
    """Return frequencies in units 1/T and positive rational phase weights."""
    eta = F(1, length)
    indices = range(1, highest_offset + 1)
    common = 4 * prod((1 + eta / index)**2 for index in indices)
    center = -eta if direct else F(0)
    if direct:
        common *= eta
    poles = sorted([center] + [sign * (j + eta) for j in indices for sign in (-1, 1)])
    weights = {
        p: common * prod(p*p - j*j for j in indices)
        / prod(p-other for other in poles if other != p) for p in poles
    }
    assert all(value > 0 for value in weights.values())
    assert sum(weights.values()) == common
    if not direct:
        assert weights.pop(F(0)) == 4
    return weights


def phase_slope(weights, offset):
    return sum(weight / (offset - pole) for pole, weight in weights.items())


def verify_energy_lower_bound(weights, highest_offset, length, direct):
    """Verify the dual rational certificate and equality at the designed spectrum."""
    eta = F(1,length)
    roots = range(1,highest_offset+1)
    value_at_zero = prod((1+eta/j)**2 for j in roots)
    residues = {}
    for i in roots:
        top = prod(i*i-(j+eta)**2 for j in roots)
        bottom = 2*i*prod(i*i-j*j for j in roots if j != i)
        residues[i], residues[-i] = top/bottom, -top/bottom
    if direct:
        residues = {k:(1+eta/k)*v for k,v in residues.items()}
        residues[0] = eta*value_at_zero
        assert sum(residues.values()) == eta
        # Removing the leftmost shifted factor drops the sum of residues to zero.
        relaxed = {k:v*(k+highest_offset)/(k+highest_offset+eta)
                   for k,v in residues.items()}
        assert sum(relaxed.values()) == 0
        assert relaxed[0] == eta*value_at_zero/(1+eta/highest_offset)
        assert sum(weights.values()) == 4*residues[0]  # direct case before common pi.
    else:
        assert sum(residues.values()) == 0
        assert 4+sum(weights.values()) == 4*value_at_zero
    for pole in weights:
        assert 1+sum(v/(pole-k) for k,v in residues.items()) == 0
    for probe in (F(-2*highest_offset)+eta, F(1)-eta, F(2)+2*eta):
        assert 1+sum(v/(probe-k) for k,v in residues.items()) >= 0


def sign_of_tone(harmonic, length):
    index = abs(harmonic) // length
    return (-1)**((index & (index >> 1)).bit_count())


def rational_peak_bound(weights, length):
    """Bound |sum a_m exp(-imx)| by autocorrelation and exact sqrt enclosures."""
    scale = 10**12
    coeff = {}
    for pole, weight in weights.items():
        index = pole * length
        assert index.denominator == 1
        i = int(index)
        square = weight / length
        lower = isqrt(square.numerator*scale**2 // square.denominator)
        assert F(lower**2, scale**2) <= square < F((lower+1)**2, scale**2)
        coeff[i] = sign_of_tone(i,length) * lower
    autocorr = defaultdict(int)
    for i, a in coeff.items():
        for j, b in coeff.items():
            if i >= j:
                autocorr[i-j] += a*b
    sum_abs = autocorr[0] + 2*sum(abs(v) for k,v in autocorr.items() if k)
    root = isqrt(sum_abs)
    if root**2 < sum_abs:
        root += 1
    return F(root + len(coeff), scale)


def finite_certificate(highest_offset, length, direct):
    weights = design(highest_offset, length, direct)
    verify_energy_lower_bound(weights, highest_offset, length, direct)
    for k in range(-highest_offset, highest_offset + 1):
        for pole in weights:
            cycles = length*(k-pole)
            assert cycles.denominator == 1 and cycles != 0
        slope = phase_slope(weights, k)
        if direct:
            assert slope == (4 if k == 0 else 0)
        else:
            assert slope == (-F(4,k) if k else 0)
    peak = rational_peak_bound(weights, length)
    power = sum(weights.values())
    if direct:
        # The direct design multiplies all weights by pi to equal the square's mark.
        assert F(22,7)*peak**2 < F(938,1000)**2
        peak_display = sqrt(float(F(22,7)*peak**2))
        power_display = float(power)*pi
    else:
        assert peak < F(969,1000)
        peak_display = float(peak)
        power_display = float(power)
    name = "standalone I/Q" if direct else "real correction"
    print(f"{name}: protected offsets +/-{highest_offset}, length {length}T, "
          f"{len(weights)} mixer tones, integral power/T {power_display:.9f}, "
          f"certified amplitude < {ceil(peak_display*10000)/10000:.4f}")


def oscillator_integral(highest_offset, length, direct):
    """Integrate the closed path from the actual modulated force, in units f=T=1."""
    weights = design(highest_offset, length, direct)
    scale = sqrt(pi) if direct else 1.
    tones = [(float(pole), scale * sign_of_tone(int(pole*length),length)
              * sqrt(float(weight)/length)) for pole,weight in weights.items()]
    samples = 16000
    dt = length / samples
    for k in (-highest_offset, 0, 1, highest_offset):
        oscillators = []
        for pole, coeff in tones:
            step = 2*pi*(k-pole)*dt
            oscillators.append([coeff*complex(cos(step/2),sin(step/2)),
                                complex(cos(step),sin(step))])
        amplitude = 0j
        phase = 0.
        for _ in range(samples):
            delta = dt*sum(pair[0] for pair in oscillators)
            phase += (delta*amplitude.conjugate()).imag
            amplitude += delta
            for pair in oscillators:
                pair[0] *= pair[1]
        if not direct:
            phase += 4/(2*pi*k) if k else 2
        assert abs(amplitude) < 1e-10
        assert abs(phase - (2 if k == 0 else 0)) < 3e-6, (direct,k,phase)


if __name__ == "__main__":
    finite_certificate(64,28,False)
    finite_certificate(64,17,True)
    oscillator_integral(4,6,False)
    oscillator_integral(4,6,True)
    print("All exact rational identities and independent time-domain checks passed.")
