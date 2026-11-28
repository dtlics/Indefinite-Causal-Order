"""Check Gaussian, occupation-resolved and direct Fock results for intermediate loss."""

import numpy as np
from math import comb


def squeeze(matrix, pos, neg, mean_pairs, phase):
    cosh = np.sqrt(1 + mean_pairs)
    sinh = np.sqrt(mean_pairs) * np.exp(1j * phase)
    matrix[np.ix_([pos, neg], [pos, neg])] = [[cosh, sinh], [sinh.conjugate(), cosh]]


def loss_block(eta, overlap, first):
    # A different vacuum propagation mode is available for the unmatched part of each path.
    direction = np.array([1., 0.]) if first else np.array([overlap, np.sqrt(1 - overlap**2)])
    block = np.zeros((3, 3))
    block[0, 0] = np.sqrt(eta)
    block[0, 1:] = np.sqrt(1 - eta) * direction
    block[1:, 0] = -np.sqrt(1 - eta) * direction
    block[1:, 1:] = np.eye(2) + (np.sqrt(eta) - 1) * np.outer(direction, direction)
    return block


def gaussian_branch(gain, bath, delta, eta_a, eta_b, overlap_a, overlap_b, first):
    # Positive-charge modes: signal, two signal dumps, thermal purifying mode.
    # Negative-charge modes: idler, two idler dumps. Transfer acts on (p,n^dagger).
    preparation = np.eye(7, dtype=complex)
    squeeze(preparation, 3, 4, bath, 0.)
    gate_a, gate_b = np.eye(7, dtype=complex), np.eye(7, dtype=complex)
    squeeze(gate_a, 0, 4, gain - 1, 0.)
    squeeze(gate_b, 0, 4, gain - 1, delta)
    link = np.eye(7, dtype=complex)
    link[:3, :3] = loss_block(eta_a, overlap_a, first)
    link[4:, 4:] = loss_block(eta_b, overlap_b, first)
    left, right = (gate_b, gate_a) if first else (gate_a, gate_b)
    transfer = left @ link @ right @ preparation
    d = transfer[4:, 4:]
    pair_matrix = np.linalg.solve(d.T, transfer[:4, 4:].T).T
    return pair_matrix, 1 / np.linalg.det(d)


def gaussian(gain, bath, delta, eta_a=1., eta_b=1., overlap_a=1., overlap_b=1.):
    args = (gain, bath, delta, eta_a, eta_b, overlap_a, overlap_b)
    z0, amp0 = gaussian_branch(*args, first=True)
    z1, amp1 = gaussian_branch(*args, first=False)
    # Bra BA, ket AB gives the ideal phase 2(m+1) arg[G+(G-1)e^(i delta)].
    cross = z1.conj().T @ z0
    def denominator(z):
        return np.linalg.det(np.eye(3) - cross @ np.diag([z, 1., 1.])) / (amp1.conjugate() * amp0)
    constant = denominator(0.)
    return constant, constant - denominator(1.)


def cross_numbers(gain, bath, delta, eta, overlap, efficiency=1., cutoff=56000):
    constant, linear = gaussian(gain, bath, delta, eta, eta, overlap, overlap)
    # Unconditional binomial thinning of the final idler count changes only the generating variable.
    constant -= (1 - efficiency) * linear
    linear *= efficiency
    ratio = linear / constant
    cross = np.exp(np.arange(cutoff) * np.log(ratio)) / constant
    tail = abs(ratio)**cutoff / (abs(constant) * (1 - abs(ratio)))
    return cross, tail


def fock_squeezer(cut, gain, phase):
    raising = np.diag(np.sqrt(np.arange(1, cut)), -1)
    pair = np.exp(1j * phase) * np.kron(raising, raising)
    generator = pair - pair.conj().T
    energies, vectors = np.linalg.eigh(1j * generator)
    return (vectors * np.exp(-1j * np.arccosh(np.sqrt(gain)) * energies)) @ vectors.conj().T


def single_loss(cut, lost, eta):
    return np.diag([np.sqrt(comb(n, lost) * eta**(n - lost) * (1 - eta)**lost)
                    for n in range(lost, cut)], lost)


def check_fock():
    cut, gain, bath, delta = 9, 1.018, .06, 2.76
    eta_a, eta_b = .91, .84
    a, b = fock_squeezer(cut, gain, 0.), fock_squeezer(cut, gain, delta)
    initial = np.eye(cut**2)[:, :cut] * np.sqrt((bath / (1 + bath))**np.arange(cut) / (1 + bath))
    a_initial, b_initial = a @ initial, b @ initial
    z = .76
    idler_weight = np.tile(z**np.arange(cut), cut)[:, None]
    # The common environment leaves the same lost-number history available for interference.
    for overlap_a, overlap_b in [(0., 0.), (.3, .79), (1., 1.)]:
        direct = 0j
        for na in range(cut):
            for nb in range(cut):
                overlap = overlap_a**na * overlap_b**nb
                if overlap == 0:
                    continue
                loss = np.kron(single_loss(cut, na, eta_a), single_loss(cut, nb, eta_b))
                left, right = b @ loss @ a_initial, a @ loss @ b_initial
                direct += overlap * np.vdot(right, idler_weight * left)
        constant, linear = gaussian(gain, bath, delta, eta_a, eta_b, overlap_a, overlap_b)
        np.testing.assert_allclose(direct, 1 / (constant - z * linear), rtol=1e-8, atol=3e-10)


def bulk_distance(a, b):
    return abs(b) / ((a*a + b*b) * np.tanh(np.pi * a / (2 * abs(b))))


def majority_success(p, trials):
    return sum(comb(trials, wins) * p**wins * (1-p)**(trials-wins)
               for wins in range(trials//2 + 1, trials+1))


def examples():
    gain, bath, eta = 2., 1000., .999
    v = gain - 1
    reference = {(1., 1.): [.576754579, .578128553, .578095975],
                 (1., 0.): [.550029726, .550216642, .550209943],
                 (1.5, 1.): [.583236015, .590689304, .590520620],
                 (1.5, 0.): [.560040379, .561887483, .561831411]}
    for overlap in [1., 0.]:
        constant, linear = gaussian(gain, bath, np.pi, eta, eta, overlap, overlap)
        inverse = 1 / (constant - linear)
        if overlap == 1.:
            np.testing.assert_allclose(inverse, 1 / ((1 + 2*v*(1-eta))*(1 + 2*(1+bath)*v*(1-eta))), atol=2e-10)
        for theta in [1., 1.5]:
            delta = np.pi + theta / bath
            constant, linear = gaussian(gain, bath, delta, eta, eta, overlap, overlap)
            control = abs((1 / (constant - linear)).imag)
            cross, tail = cross_numbers(gain, bath, delta, eta, overlap)
            number = abs(cross.imag).sum()
            assert tail < 1e-10
            a = 1 + (v*(1+overlap) + gain*(1-overlap))
            limit = bulk_distance(a, 2*v*theta)
            assert abs(limit-number) < .003
            count_loss, _ = cross_numbers(gain, bath, delta, eta, overlap, efficiency=.3)
            successes = (1 + np.array([control, number, abs(count_loss.imag).sum()])) / 2
            np.testing.assert_allclose(successes, reference[theta, overlap], atol=1e-8, rtol=0)
            print(f'theta {theta}, overlap {overlap}: inverse visibility {inverse.real:.8f}, successes {successes}')
            if theta == 1.:
                trials = 109 if overlap == 1. else 267
                p = successes[1]
                assert majority_success(p, trials-2) < .95 <= majority_success(p, trials)
                print(f'{trials} packets with majority: {majority_success(p,trials):.9f}')

    for m in [0, 1, 5]:
        delta = 1.2
        c, l = gaussian(2., 3., delta)
        counted = (l/c)**m/c
        ideal = np.exp(2j*(m+1)*np.angle(2 + np.exp(1j * delta)))
        np.testing.assert_allclose(counted / abs(counted), ideal, atol=1e-11)

    for eta_b in [.82, .95, .999]:
        c, l = gaussian(gain, bath, np.pi, 1., eta_b)
        predicted = 1 + 2*v*(1-eta_b) + 2*v*gain*(bath+1)*(1-np.sqrt(eta_b))**2
        np.testing.assert_allclose(c-l, predicted, atol=1e-9)

    theta = 1.5
    for size in [150., 500., 1600.]:
        dat = gaussian(2., size, np.pi+theta/size, 1-1/size, 1-1/size, .4, .4)
        s = .47
        x = 1/(dat[0] - np.exp(-s/size)*dat[1])
        prediction = 1/(1+s+(1.4+1.2)+3j)
        assert abs(x-prediction) < 1.5/size


if __name__ == '__main__':
    check_fock()
    examples()
    print('Fock overlap with shared and tagged losses, inverse visibility, bulk and detection checks passed.')
