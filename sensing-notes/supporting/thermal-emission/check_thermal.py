"""Passive thermal cell audit. Python 3 and NumPy. No untruncated Fock assumption in the determinants."""

from math import comb, cos, exp, lgamma, log, pi, sin, sqrt

import numpy as np


def cell(eta, phase, bath):
    """Number-conserving beamsplitter with a normalized bath wavepacket, after a signal phase."""
    signal = np.zeros(len(bath))
    signal[0] = 1
    r, t = sqrt(eta), sqrt(1 - eta)
    matrix = (np.eye(len(bath))
              + (r - 1) * (np.outer(signal, signal) + np.outer(bath, bath))
              + t * (np.outer(signal, bath) - np.outer(bath, signal))).astype(complex)
    matrix[:, 0] *= np.exp(1j * phase)
    return matrix


def direct(eta, h, b, x, y, overlap=1):
    """Trace both stage-specific environment outputs and their thermal purifications."""
    s = sqrt(1 - overlap**2)
    a_early, a_late = np.eye(5)[1], np.array([0, overlap, s, 0, 0])
    b_early, b_late = np.eye(5)[3], np.array([0, 0, 0, overlap, s])
    ba = cell(eta, y, b_late) @ cell(eta, x, a_early)
    ab = cell(eta, x, a_late) @ cell(eta, y, b_early)
    w = ab.conj().T @ ba
    d = np.diag([b, h, h, h, h])
    return 1 / np.linalg.det(np.eye(5) + d - d @ w)


def analytic(eta, h, b, x, y):
    r, n = sqrt(eta), (1 - eta) * h
    d0 = (1 + n)**2 - r * n * (np.exp(1j * y) + np.exp(-1j * x))
    deq = 1 + h * (1 + h) * (3 - eta**2 - 2 * eta
                                      - 2 * r * (1 - eta) * (cos(x) + cos(y)))
    return 1 / (d0 + b / h * (deq - d0))


def kappa(phase):
    k, result = 0, 0
    while result < 1 / (k + 1):
        k += 1
        result = max(result, sin(k * phase)**2 / k)
    return result


def fock_return(eta, h, x, y, maximum=25):
    """Sum the physical bath photon return amplitudes with a vacuum signal input."""
    modes = np.eye(3)
    a, b = cell(eta, x, modes[1]), cell(eta, y, modes[2])
    w = (a @ b).conj().T @ (b @ a)
    value = 0j
    for m in range(maximum + 1):
        for n in range(maximum + 1):
            amplitude = sum(comb(m, k) * comb(n, k) * w[1, 1]**(m-k)
                            * w[2, 2]**(n-k) * (w[1, 2]*w[2, 1])**k
                            for k in range(min(m, n) + 1))
            value += amplitude * (h/(1+h))**(m+n) / (1+h)**2
    return value


def switch_info(s, o):
    return ((s - o) / 2)**2 / (1 - ((s + o) / 2)**2)


def binomial_success(n, p0, p1):
    def pmf(k, p):
        return exp(lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)
                   + k * log(p) + (n - k) * log(1 - p))
    return sum(max(pmf(k, p0), pmf(k, p1)) for k in range(n + 1)) / 2


def ordinary_known_windows(eta, n, phase, w):
    gain, transmission = 1 + n, eta / (1 + n)
    t = n / gain

    def prob(m):
        p0 = t**m / gain
        p1 = 0 if m == 0 else m * t**(m - 1) / gain**2
        return (1 - w * transmission) * p0 + w * transmission * p1

    def window(m):
        q = prob(m) + prob(m + 1)
        c = sqrt(w * (1 - w) * transmission * (m + 1)) * t**m / gain**1.5
        return q, 2 * sin(phase) * c / q

    q_first, c_first = window(2)
    q_second, c_second = window(0)
    return q_first, q_first * q_second * (c_first * c_second)**2


def main():
    rng = np.random.default_rng(813)
    for eta, h, x, y in [(.66, .4, .3, -1.1), (.25, .12, 1.7, .8)]:
        tail = 2 * (h / (1 + h))**26
        assert abs(fock_return(eta, h, x, y) - analytic(eta, h, 0, x, y)) < tail + 8e-15
    for _ in range(80):
        eta, h, b, x, y = (rng.uniform(.03, .97), rng.uniform(.05, 4),
                            rng.uniform(0, 2), *rng.uniform(-3, 3, 2))
        assert abs(direct(eta, h, b, x, y) - analytic(eta, h, b, x, y)) < 6e-14
        assert abs(direct(eta, h, 0, x, y, overlap=0)
                   - (1 + h * (1 - sqrt(eta)))**-4) < 5e-14
        assert abs(analytic(eta, h, h, x, y) - analytic(eta, h, h, x, -y)) < 1e-13
    eta, h, phase, d = .9, 4., pi/4, 1024
    n = (1 - eta) * h
    for b in [0, 1e-4, .001, h]:
        s = analytic(eta, h, b, phase, phase).real
        o = analytic(eta, h, b, phase, -phase).real
        f = switch_info(s, o)
        dose = 2 * d * b + (1 - eta) * (h - b)
        bound = min(1, 4 * kappa(phase) * dose / d)
        print(f"ambient={b:.4f}, dose={dose:.5f}, same={s:.8f}, opp={o:.8f}, "
              f"Fsw={f:.8f}, Ford_ub={bound:.8f}, ratio={f / bound:.4f}")
        if b == 1e-4:
            visibility = sqrt(bound / (((s-o)/2)**2 + bound * ((s+o)/2)**2))
            print(f"independent route visibility required={visibility:.6f}")
            lo, hi = 0., 1.
            for _ in range(45):
                mid = (lo + hi) / 2
                sm = direct(eta, h, b, phase, phase, mid).real
                op = direct(eta, h, b, phase, -phase, mid).real
                if switch_info(sm, op) > bound:
                    hi = mid
                else:
                    lo = mid
            print(f"bath overlap crossing={hi:.8f}")
            for ntrials, dbins in [(100, 1024), (400, 8192)]:
                cumulative_dose = ntrials * (2 * dbins * b + (1-eta)*(h-b))
                overlap = max(0., 1 - 2 * kappa(phase) * cumulative_dose / dbins)
                usual = (1 + sqrt(1 - overlap**2)) / 2
                switched = binomial_success(ntrials, (1+s)/2, (1+o)/2)
                print(f"trials={ntrials}, d={dbins}, binary switch={switched:.7f}, "
                      f"ordinary_ub={usual:.7f}")
    q, c = ordinary_known_windows(eta, n, phase, n/2)
    print(f"ordinary candidate hit={q:.8f}/d, Fisher information {c:.8g}/d")
    biased = lambda x, y: analytic(eta, h, h, pi/2 + phase*x, pi/2 + phase*y).real
    same = (biased(1, 1) + biased(-1, -1)) / 2
    opp = (biased(1, -1) + biased(-1, 1)) / 2
    print(f"equilibrium biased means={same:.8f},{opp:.8f}, FI={switch_info(same,opp):.8f}")


if __name__ == "__main__":
    main()
