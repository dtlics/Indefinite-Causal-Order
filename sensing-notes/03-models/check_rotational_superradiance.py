"""Photon-number and no-exchange bounds for gain versus reciprocal loss."""

import math
from collections import defaultdict


def probabilities(n, gain, amplifying):
    t = 1/gain
    if not amplifying:
        return [(k, math.comb(n, k)*t**k*(1-t)**(n-k)) for k in range(n+1)]
    p = t**(n+1)
    outcomes = [(n, p)]
    for added in range(1, 401):
        p *= (1-t)*(n+added)/added
        outcomes.append((n+added, p))
        if added > 10 and p < 1e-17 and added > 2*(n+1)*(gain-1):
            break
    assert abs(sum(z for _,z in outcomes) - 1) < 2e-13
    return outcomes


def record_history(n, gains, signs):
    record = {(n,): 1.0}
    for gain, sign in zip(gains, signs):
        extended = {}
        for path, prob in record.items():
            for k, conditional in probabilities(path[-1], gain, sign):
                if prob*conditional > 1e-18:
                    extended[path+(k,)] = prob*conditional
        record = extended
    return record


def finite_decision(n, gains, signs, prior):
    opposite = [not sign for sign in signs]
    a = record_history(n, gains, signs)
    b = record_history(n, gains, opposite)
    overlap = a.keys() & b.keys()
    assert overlap == {(n,)*(len(gains)+1)}
    error = sum(min(prior*a[k], (1-prior)*b[k]) for k in overlap)
    base = math.prod(1/g for g in gains)**n
    weight = lambda pattern: math.prod(1/g for g,amplifies in zip(gains,pattern) if amplifies)
    bound = base*min(prior*weight(signs), (1-prior)*weight(opposite))
    assert abs(error-bound) < 4e-14
    if all(signs):
        outputs = []
        for law in (a,b):
            marginal = defaultdict(float)
            for path,prob in law.items():
                marginal[path[-1]] += prob
            outputs.append(marginal)
        terminal = sum(min(prior*p, (1-prior)*outputs[1][k]) for k,p in outputs[0].items())
        assert abs(terminal-bound) < 5e-14
    return 1-error


def check_information(n, gain):
    # Conditional amplifier score at fixed number input, verified from the
    # normalized negative-binomial output, including spontaneous emission.
    score = lambda k: ((k-n)/(gain-1) - (k+1)/gain)
    one = probabilities(n, gain, True)
    fi = sum(p*score(k)**2 for k,p in one)
    expected_n = sum(p*k for k,p in one)
    assert math.isclose(fi,(n+1)/(gain*(gain-1)), rel_tol=3e-12)
    full = fi+(expected_n+1)/(gain*(gain-1))
    assert math.isclose(full,(n+1)*(1+gain)/(gain*(gain-1)),rel_tol=3e-12)
    return full


if __name__ == "__main__":
    for n in (0,1,5):
        common = finite_decision(n, (1.14,1.14), (True,True), .5)
        mixed = finite_decision(n, (1.14,1.14), (True,False), .5)
        print(f"N={n}: common gain/loss success {common:.9f}, location {mixed:.9f}, gain FI {check_information(n,1.14):.9f}")
    for signs in [(True,False,True),(True,True,True),(False,True,True)]:
        finite_decision(2, (1.11,1.33,1.08), signs, .37)
    for t in (.1, .7, 1/1.14):
        ref, sig = math.sqrt(t/(1+t)), math.sqrt(1/(1+t))
        # The two unnormalised one-photon vectors after opposite residual phases.
        overlap = ref*(math.sqrt(t)*ref) - (math.sqrt(t)*sig)*(t*sig)
        assert abs(overlap) < 1e-14
    assert 1-1/(1.01**2) < .01971
