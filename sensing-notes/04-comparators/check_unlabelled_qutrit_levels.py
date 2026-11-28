"""Level-resolving ordinary qutrit probes, with independent physical Kraus checks."""

from cmath import exp as cexp
from itertools import product
from math import cos, exp, pi, prod, sin, sqrt


OMEGA = cexp(2j * pi / 3)


def residues(total, drift):
    return [(1 + 2 * exp(-1.5 * total) * cos(sqrt(3) * drift / 2 - 2*pi*r/3)) / 3
            for r in range(3)]


def output_law(total, drift, orientation, model):
    counts = residues(total, drift)
    weight = exp(-total) if model == "edges" else counts[0]
    shifted = [counts[(orientation*r) % 3] for r in (1, 2)]
    return shifted + [(counts[0] - weight)/3 + weight*(m == orientation % 3) for m in range(3)]


def physical_measurement(total, drift, orientation, offset, phases, model):
    """Build the lab matrix for each physical record and project the target-memory pair."""
    counts = residues(total, drift)
    lab = [(orientation*k + offset) % 3 for k in range(3)]
    def dressed(shift, probability, starting_levels):
        entries = []
        for k in starting_levels:
            j = (k + shift) % 3
            amplitude = sqrt(probability) * OMEGA**j * cexp(1j * (phases[j] - phases[k]))
            entries.append((lab[j], lab[k], amplitude))
        return entries
    if model == "whole":
        records = [dressed(n, counts[n], range(3)) for n in range(3)]
    else:
        empty = exp(-total)
        records = [dressed(0, empty, range(3))]
        for n in range(3):
            prob = counts[n] - (empty if n == 0 else 0)
            records.extend(dressed(n, prob, [k]) for k in range(3))
    law = [0.0]*5
    for record in records:
        diagonal = [0j]*3
        for out, inp, amp in record:
            shift = (out-inp) % 3
            if shift:
                law[shift-1] += abs(amp)**2/3
            else:
                diagonal[inp] = amp
        for m in range(3):
            law[m+2] += abs(sum(a * OMEGA**(-m*k) for k, a in enumerate(diagonal)))**2/9
    return law


def likelihood_success(windows, model):
    tables = {(h, e): [output_law(total, h*drift, e, model) for total, drift in windows]
              for h, e in product((1, -1), repeat=2)}
    success = {1: 0.0, -1: 0.0}
    for word in product(range(5), repeat=len(windows)):
        conditional = {key: prod(t[m] for t, m in zip(ts, word)) for key, ts in tables.items()}
        contrast = sum(conditional[1, e] - conditional[-1, e] for e in (1, -1))
        vote = 0.5 if abs(contrast) < 1e-16 else float(contrast > 0)
        for e in (1, -1):
            success[e] += 0.5*(vote*conditional[1, e] + (1-vote)*conditional[-1, e])
    assert abs(success[1]-success[-1]) < 2e-13
    return success[1]


def test():
    width = pi/6
    drift = 0.3 * 0.8 * sin(width)/width * cos(pi/9)
    cases = [([(0.3, -drift), (0.3, drift)], (0.6025373581, 0.6011408956)),
             ([(0.03, 0.03), (0.57, 0.57)], (0.6212642932, 0.6210131196)),
             ([(0.2, 0.2)]*3, (0.6812921828, 0.6811166508))]
    for orientation, offset, model, phases in product(
            (-1, 1), range(3), ("whole", "edges"), [(0, 0, 0), (1.73, -0.91, 2.34)]):
        for total, bias in [(0.3, drift), (0.3,-drift), (0.57, 0.57)]:
            predicted = output_law(total, bias, orientation, model)
            observed = physical_measurement(total, bias, orientation, offset, phases, model)
            assert max(abs(a-b) for a, b in zip(predicted, observed)) < 2e-14
            assert abs(sum(observed)-1) < 2e-14
    for windows, expected in cases:
        for model, target in zip(("whole", "edges"), expected):
            value = likelihood_success(windows, model)
            assert abs(value-target) < 6e-10
            print(f"{model:5s}, {len(windows)} contacts, success {value:.10f}")
    p = residues(0.3, drift)
    vote = 2*exp(-0.3)*(p[1]-p[2])
    assert abs((1+vote)/2 - cases[0][1][1]) < 1e-10
    ideal_route = (1+sqrt(3)*vote/2)/2
    assert likelihood_success(cases[0][0], "edges") - 4*0.003 > ideal_route


if __name__ == "__main__":
    test()
