"""Enumerate the hidden signs, output matrix elements, and four-bin decision."""
from itertools import product
from math import ceil, comb, isclose, prod, sqrt


def verify_output(d, order, contrast):
    tau, c = 1 / (2 * d**2), 1 / (2 * d)
    strings = list(product((0, 1), repeat=order))
    signs = list(product((-1, 1), repeat=order))
    distribution = [(z, (1 + contrast * prod(z)) / 2**order) for z in signs]
    assert isclose(sum(p for _, p in distribution), 1)
    for size in range(1, order):
        assert abs(sum(p * prod(z[:size]) for z, p in distribution)) < 1e-12
    accepted_probability = 0
    accepted_moment = 0
    for a in strings:
        for b in strings:
            value = sum(p * prod(c * sign if i != j else (tau if i else 1 - tau)
                                 for i, j, sign in zip(a, b, z)) for z, p in distribution)
            diagonal = prod(tau if i else 1 - tau for i in a) if a == b else 0
            complementary = all(i != j for i, j in zip(a, b))
            predicted = diagonal + (contrast * c**order if complementary else 0)
            assert isclose(value, predicted, abs_tol=1e-13)
            if sum(a) * 2 == order:
                if a == b:
                    accepted_probability += value
                if complementary:
                    accepted_moment += value
    if order % 2 == 0:
        predicted_p = comb(order, order // 2) * (tau * (1 - tau))**(order / 2)
        predicted_m = contrast * (c / sqrt(tau * (1 - tau)))**order
        assert isclose(accepted_probability, predicted_p)
        assert isclose(accepted_moment / accepted_probability, predicted_m)
    return accepted_probability


def upper_tail(n, threshold, p):
    return sum(comb(n, k) * p**k * (1 - p)**(n-k) for k in range(threshold, n + 1))


if __name__ == "__main__":
    for order in (2, 3, 4, 6):
        verify_output(d=8, order=order, contrast=0.625)
    d = 16
    q = (4*d*(d+1) + d**2 * sqrt(d**2 - 1)) / ((d**2 - 1)*(d**2 - 4))
    blocks = ceil((2/3) / q**4)
    null_success = 1 - upper_tail(7, 5, 0.5)
    signal_success = upper_tail(7, 5, (1 + 0.9**4) / 2)
    assert blocks == 15838 and isclose(null_success, 0.7734375)
    assert isclose(signal_success, 0.8966527226644554)
    print(f"four-bin test: q <= {q:.10f}; ordinary >= {blocks:,} blocks")
    print(f"7 switched blocks: null {null_success:.8f}, signal {signal_success:.8f}")
    print(f"ordered balanced-sector probability: {verify_output(d, 4, 1):.11g}")
