"""Verify frequency-label localization with a coherently addressed parity contact."""

from fractions import Fraction as F
from itertools import product
from math import ceil, comb, expm1, log, log1p, sqrt


def parity_law(n_a, n_b, pairs, loss):
    """Thermal occupations, sinh²(squeeze) and loss probability per photon."""
    n_out_a = n_a + (1 + n_a + n_b) * pairs
    n_out_b = n_b + (1 + n_a + n_b) * pairs
    det = (1 + 2*n_a) * (1 + 2*n_b)
    pre = 1 / det
    lost = 1 / (1 + 2*loss*n_out_a)
    post = 1 / ((1 - loss)*det + loss*(1 + 2*n_out_b))
    joint = {(z, l): (1 + (-1)**z * pre + (-1)**l * lost
                      + (-1)**(z+l) * post) / 4
             for z, l in product(range(2), repeat=2)}
    assert min(joint.values()) >= 0 and sum(joint.values()) == 1
    return joint


def binom_probs(n, p):
    return [comb(n, k) * p**k * (1 - p)**(n-k) for k in range(n+1)]


def dark_x_success(k_bands, clicks, q):
    """ML selects the largest count; integrate binomially many ties."""
    noise_cdf = 0
    success = 0
    for good, noise in zip(binom_probs(clicks, F(1, 2)), binom_probs(clicks, q)):
        if noise:
            numerator = (noise_cdf + noise)**k_bands - noise_cdf**k_bands
            success += good * numerator / (k_bands * noise)
        else:
            success += good * noise_cdf**(k_bands - 1)
        noise_cdf += noise
    return success


def dark_z_success(k_bands, clicks):
    """Every decoy survives all computational-basis dark records with rate 2^-d."""
    survive = 2.0**(-clicks)
    if clicks == 0:
        return 1.0 / k_bands
    return -expm1(k_bands * log1p(-survive)) / (k_bands * survive)


def fixed_budget_success(k_bands, raw, odd):
    return sum(prob * dark_z_success(k_bands, hits)
               for hits, prob in enumerate(binom_probs(raw, float(odd / 2))))


def bernoulli_kl(p, q):
    return p * log(p / q) + (1 - p) * log((1 - p) / (1 - q))


def bypass_comparison():
    k = 16
    tau = .8
    n_out = 4
    state = parity_law(F(1), F(1), F(1), F(1,5))
    odd = float(state[0,1] + state[1,1])
    baseline = 1 - 2*(state[1,0] + state[1,1])
    assert baseline == F(1,9) and odd == float(F(4,13))
    u = float(baseline)
    d = (1 - 1/(1+n_out*(1-sqrt(tau))))/2
    info = sum((1+a*u)/2 * bernoulli_kl(d/(1+a*u), d) for a in (1, -1))
    delta = .05
    entropy = -delta*log(delta) - (1-delta)*log1p(-delta)
    bound = (log(k) - entropy - delta*log(k-1)) / info
    necessary = ceil(bound)
    assert necessary == 2250
    z_budget = ceil(log(delta/(k-1))/log1p(-odd/4))
    assert z_budget == 72
    q = (1-u)/2
    bright_q = (q-d/2)/(1-d)
    def affinity(x, y):
        return sqrt(x*y) + sqrt((1-x)*(1-y))
    pair = d * affinity(.5, q)**2 + (1-d) * affinity(bright_q, q)**2
    sufficient = ceil(log(delta/(k-1))/log(pair))
    direct_budget = ceil(log(delta)/log(1/(1+(1-tau)*n_out)))
    assert sufficient == 10547 and direct_budget == 6
    print(f"Unmarked bypass: I0={info:.12f} nats, lower={bound:.6f} "
          f"(ceil {necessary}), ML upper {sufficient}; ideal switch {z_budget}; "
          f"direct emitted-photon monitoring {direct_budget}.")
    for v, survive, target in ((.9,.8,194), (.8,.7,346), (.5,.7,1197)):
        dark_0 = (1-v)/2
        dark_1 = dark_0 + v*odd
        pair_affinity = affinity(dark_0, dark_1)
        raw = ceil(log(delta / (k-1)) / log1p(-survive*(1-pair_affinity)/2))
        assert raw == target
        print(f"Switch, visibility {v:g}, survival {survive:g}: "
              f"{raw} packets at 95%.")


def verify_dark_projection():
    # Fourier transform the raw amplitudes of dark-branch projection for K=3.
    k_bands = 3
    for hidden in range(k_bands):
        bit = 1 << hidden
        for z in range(1 << k_bands):
            dark_mass = F(0)
            for y in range(1 << k_bands):
                amp = sum((-1)**(((z ^ y) & x).bit_count()) for x in range(1 << k_bands)
                          if x & bit)
                mass = F(amp**2, 4**k_bands)
                expected = F(1, 4) if (y ^ z) & ~bit == 0 else 0
                assert mass == expected
                dark_mass += mass
            assert dark_mass == F(1, 2)


def main():
    verify_dark_projection()
    bypass_comparison()
    tuned = parity_law(F(1,2), F(1,2), F(1,2), F(1,2))
    odd = sum(tuned[z, 1] for z in range(2))
    pre = sum(tuned[1, l] for l in range(2))
    post = tuned[0, 1] + tuned[1, 0]
    assert odd == F(3, 10) and pre == post == F(3, 8)
    assert tuned[1, 1] == tuned[0, 1]
    # Same surface with square transmission 1/4 for an exact bypass calculation.
    before_sign = 1 - 2*pre
    n_out = F(3,2)
    transmission_root = F(1,2)
    g = 1 / (1 + n_out * (1 - transmission_root))
    parity_mass = {a: (1+a*before_sign)/2 for a in (1,-1)}
    conditional_dark = {a: (1 - g)/(2*(1+a*before_sign)) for a in (1,-1)}
    assert parity_mass[1]*conditional_dark[1] == parity_mass[-1]*conditional_dark[-1]
    bypass_rate = sum(parity_mass[a]*conditional_dark[a] for a in (1,-1))
    assert bypass_rate == F(3,14)
    alt = parity_law(F(1,2), F(1,2), F(1,2), 1 - transmission_root**2)
    switched_rate = (alt[0,1] + alt[1,1]) / 2
    assert bypass_rate / switched_rate == F(26,21)
    k = 64
    raw = next(n for n in range(1, 301) if fixed_budget_success(k, n, odd) >= .95)
    print(f"Matched, K={k}: q={pre}, odd={odd}, first dark-Z budget with 95% "
          f"is {raw}, success={fixed_budget_success(k, raw, odd):.9f}, "
          f"previous={fixed_budget_success(k, raw-1, odd):.9f}.")
    n_seed = F(1, 1024)
    u = 1 + 2 * n_seed
    n_pairs = (3/u - 1) / 2  # 1 + 2 N_out,a = 3
    cold = parity_law(n_seed, n_seed, n_pairs, F(1,2))
    q = cold[1,0] + cold[1,1]
    loss = cold[0,1] + cold[1,1]
    assert loss == F(1,4)
    for d in (1, 3, 5, 8):
        ok = dark_x_success(128, d, q)
        print(f"Cold mixed input, q={float(q):.8f}, K=128, {d} darks, "
              f"E[raw]={float(2*d/loss):.0f}, success={float(ok):.9f}.")
    assert dark_x_success(128, 8, q) > F(97,100)
    for d in range(5):
        expected_pure = 1 - F(1, 2)**d * (1 - F(1, 128))
        assert dark_x_success(128, d, F(0)) == expected_pure
        assert dark_x_success(128, d, F(1, 2)) == F(1, 128)


if __name__ == "__main__":
    main()
