"""Ordinary two-packet phase comparison. Pure Python, no dependencies."""
import cmath
import math


def contrast(mean_pairs, eps, drift, other_mean=None):
    other_mean = mean_pairs if other_mean is None else other_mean
    p, q = (value / (1 + value) for value in (mean_pairs, other_mean))
    normalization = 1 / (1 + mean_pairs + other_mean)
    cutoff = math.ceil(math.log(1e-13) / math.log(max(p, q)))
    total = sum((p**d + q**d) * abs(math.sin(d * eps)) * math.exp(-.5 * (d * drift)**2)
                for d in range(1, cutoff + 1))
    return normalization * total


def majority(visibility):
    p = (1 + visibility) / 2
    for t in range(1, 1000, 2):
        if sum(math.comb(t, k) * p**k * (1-p)**(t-k) for k in range(t//2+1)) <= .05:
            return t
    raise ValueError("budget outside search range")


def independent_route_sum():
    # Direct independent thermal number and generated-pair amplitudes on the two rails.
    g, nbar, phi1, phi2 = 1.12, .5, -.17, 2.0
    hot = g*nbar + g-1
    pair_mean = (g-1)*(hot+1)
    def amplitude(k, n, phi):
        return (math.sqrt(math.comb(n+k, k)) * cmath.exp(1j*k*phi)
                * ((g-1)/g)**(k/2) * g**(-(n+1)/2))
    for k1, k2 in ((0,0), (1,2), (3,0), (2,2)):
        weighted = 0j
        for n1 in range(45):
            for n2 in range(45):
                prob = (hot/(1+hot))**(n1+n2) / (1+hot)**2
                ab = amplitude(k1, n1, phi1) * amplitude(k2, n2, phi2)
                ba = amplitude(k1, n1, phi2) * amplitude(k2, n2, phi1)
                weighted += prob * ab * ba.conjugate()
        flag = pair_mean**(k1+k2)/(1+pair_mean)**(2+k1+k2)
        assert abs(weighted / flag - cmath.exp(1j*(k1-k2)*(phi1-phi2))) < 1e-10


if __name__ == "__main__":
    independent_route_sum()
    for n in (10, 100, 1000):
        for sigma_ratio in (0, .25, 1):
            d = contrast(2*(n+1), 1/n, sigma_ratio/n)
            print(f"N={n}  sigma/eps={sigma_ratio}: d={d:.9f}, "
                  f"{majority(d)} doublets = {2*majority(d)} ordinary packets")
    assert majority(contrast(2002, .001, 0)) == 7
    for sigma in (0, .00025, .001):
        d = contrast(2002, .001, sigma, other_mean=1)
        print(f"Serial hot/vacuum, sigma={sigma}: contrast {d:.9f}, {2*majority(d)} packets")
    assert majority(contrast(2002, .001, 0, other_mean=1)) == 7
    for first, second in ((2002,2002), (2002,1)):
        angle = 2*.001
        characteristic = 1 / ((1+first*(1-cmath.exp(1j*angle))) *
                              (1+second*(1-cmath.exp(-1j*angle))))
        miss = ((1+characteristic.real)/2)**5
        print(f"Signal phase bias, second mean={second}: five-doublet miss={miss:.9f}")
        assert .04 < miss < .05
    print("Conditional qubit phases, geometric count probabilities and budgets checked.")
