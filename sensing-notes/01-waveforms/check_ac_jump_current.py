"""Two-window lock-in sensing, checked against an explicit event-count model."""

from cmath import exp as cexp
from math import cos, exp, pi, sin, sqrt


def poisson_weights(mean, cutoff=14):
    weights = [exp(-mean)]
    for count in range(1, cutoff + 1):
        weights.append(weights[-1] * mean / count)
    return weights


def window_counts(total_mean, signed_mean, overlap):
    """Subnormalized weights by signed count modulo three, including marker overlap."""
    forward = poisson_weights((total_mean + signed_mean) / 2)
    backward = poisson_weights((total_mean - signed_mean) / 2)
    weights = [0.0] * 3
    for i, pi_ in enumerate(forward):
        for j, pj in enumerate(backward):
            weights[(i - j) % 3] += pi_ * pj * overlap ** (i + j)
    return weights


def direct_count_success(total_mean, signed_mean):
    forward = poisson_weights((total_mean + signed_mean) / 2)
    backward = poisson_weights((total_mean - signed_mean) / 2)
    return sum(p * q * ((i > j) + 0.5 * (i == j))
               for i, p in enumerate(forward) for j, q in enumerate(backward))


def edge_cell(total_mean, signed_mean, omega):
    residues = window_counts(total_mean, signed_mean, 1)
    empty = exp(-total_mean)
    records = [{k: (k, sqrt(empty) * omega ** k) for k in range(3)}]
    labels = {}
    for shift in range(3):
        jumped = residues[shift] - (empty if shift == 0 else 0)
        for k in range(3):
            dest = (k + shift) % 3
            records.append({k: (dest, sqrt(jumped) * omega ** dest)})
            labels[k, shift] = jumped / 3
    labels[1, 0] += empty
    return records, labels


def edge_fringe(total, signed, omega):
    a, weights_a = edge_cell(total / 2, -signed / 2, omega)
    b, weights_b = edge_cell(total / 2, signed / 2, omega)
    # Same named bath record in both orders. Trace over a maximally mixed input.
    overlap = 0j
    for first in a:
        for second in b:
            for k in range(3):
                if k not in first or k not in second:
                    continue
                i, amp_a = first[k]
                j, amp_b = second[k]
                if i not in second or j not in first:
                    continue
                k_ab, amp_ab = second[i]
                k_ba, amp_ba = first[j]
                if k_ab == k_ba:
                    overlap += amp_a * amp_ab * (amp_b * amp_ba).conjugate() / 3
    signed_weight = sum(p * q * (0, 1, -1)[(i*n - j*m) % 3]
                        for (i, j), p in weights_a.items() for (m, n), q in weights_b.items())
    expected = 2 * exp(-1.25 * total) * sin(sqrt(3) * signed / 4)
    assert abs(abs(overlap.imag) - expected) < 3e-14
    assert abs(sqrt(3) * signed_weight / 2 - expected) < 3e-14
    return expected


def check():
    total, amplitude, width = 0.6, 0.8, pi / 6
    eta_v = 0.9 * 0.9
    omega = cexp(2j * pi / 3)
    peak_argument = sqrt(3) * total * amplitude / 2
    upper = 0.5 + exp(-1.5 * total) * sin(peak_argument) / 3
    # The envelope's first derivative changes sign beyond our total dwell.
    assert sqrt(3) * amplitude * cos(peak_argument) > 3 * sin(peak_argument)
    assert upper < 0.554728
    for phase in (0, pi / 9):
        # Integrate each actual driving window using a second numerical method.
        samples = 2000
        average = sum(cos(phase - width + 2 * width * (i + 0.5) / samples)
                      for i in range(samples)) / samples
        reference = sin(width) * cos(phase) / width
        assert abs(average - reference) < 2e-8
        signed = total * amplitude * reference
        for overlap in (0, 0.5, 0.95, 1):
            early = window_counts(total / 2, -signed / 2, overlap)
            late = window_counts(total / 2, signed / 2, overlap)
            fringe = sum(p * q * omega ** ((j - i) % 3)
                         for i, p in enumerate(early) for j, q in enumerate(late))
            formula = cexp(-(1 + overlap / 2) * total + 0.5j * sqrt(3) * signed * overlap)
            assert abs(fringe - formula) < 2e-14
            if phase > 0 and overlap == 0.95:
                assert 0.5580001 < 0.5 + 0.5 * eta_v * fringe.imag < 0.5580003
        issued = 0.5 + 0.5 * eta_v * fringe.imag
        direct = direct_count_success(total, signed)
        if phase > 0:
            assert 0.5600068 < issued < 0.5600069
            assert 0.6639709 < direct < 0.6639710
        print(f"phase {phase * 180 / pi:.0f} degrees, ideal {0.5 + 0.5 * fringe.imag:.9f}, "
              f"lossy {issued:.9f}, direct count {direct:.9f}, ordinary upper {upper:.9f}")
        edge = edge_fringe(total, signed, omega)
        c = sqrt(3) * amplitude / 2
        assert c ** 2 > 0.25 and c * total < pi / 2
        assert c * cos(c * total / 2) / 2 > 1.25 * sin(c * total / 2)
        edge_upper = 0.5 + 2 * exp(-1.25 * total) * sin(c * total / 2) / 3
        edge_sw = 0.5 + 0.5 * eta_v * edge
        if phase > 0:
            assert edge_sw > 0.5709483 > 0.564983 > edge_upper
        print(f"resolved transitions, ideal {0.5 + edge / 2:.9f}, lossy {edge_sw:.9f}, "
              f"ordinary upper {edge_upper:.9f}")


if __name__ == "__main__":
    check()
