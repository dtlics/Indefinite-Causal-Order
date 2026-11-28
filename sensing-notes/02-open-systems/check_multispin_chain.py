"""Exact enumeration of an open multispin Ising chain at tanh(K) = +/- 3/5."""
from collections import defaultdict
from itertools import combinations, product
from math import comb, isclose, prod


def signed_weights(length, order, numerator):
    denominator = 2**(order - 1) * 10**(length - order + 1)
    for spins in product((-1, 1), repeat=length):
        innovations = [prod(spins[i:i + order]) for i in range(length - order + 1)]
        weight = prod(5 + numerator * q for q in innovations)
        yield spins, innovations, weight, denominator


def verify(order, length):
    laws = [list(signed_weights(length, order, numerator)) for numerator in (3, -3)]
    denominator = laws[0][0][-1]
    assert all(sum(w for _, _, w, _ in law) == denominator for law in laws)
    for sites in combinations(range(length), order - 1):
        marginals = []
        for law in laws:
            marginal = defaultdict(int)
            for spins, _, weight, _ in law:
                marginal[tuple(spins[i] for i in sites)] += weight
            marginals.append(marginal)
        assert marginals[0] == marginals[1]
    numer = 3
    for law in laws:
        for distance in range(1, length):
            corr_num = sum(w*s[0]*s[distance] for s, _, w, _ in law)
            if distance % order:
                assert corr_num == 0
            else:
                power = 2*(distance//order)
                assert corr_num * 5**power == denominator * numer**power
        mean_parity = sum(w*u[0] for _, u, w, _ in law) / denominator
        assert isclose(abs(mean_parity), 0.6)
        joint = sum(w*u[0]*u[1] for _, u, w, _ in law) / denominator
        assert isclose(joint, mean_parity**2)


if __name__ == "__main__":
    for order, length in ((3, 9), (4, 10), (5, 10)):
        verify(order, length)
    p = (1 + 0.6 * 0.9**4) / 2
    success = sum(comb(5, j) * p**j * (1-p)**(5-j) for j in (3, 4, 5))
    assert isclose(success, 0.8327008501989954)
    print("Exact spin marginals, analytic two-point spectrum, and innovation moments agree.")
    print(f"Five switched four-spin parities identify coupling sign with {100*success:.5f}% success.")
