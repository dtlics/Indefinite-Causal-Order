"""Cross-check ordinary histories, spin-switch fringes and rectangular pulses."""

import itertools
import math


I = (1, 0, 0, 1)
X = (0, 1, 1, 0)
Y = (0, -1j, 1j, 0)
Z = (1, 0, 0, -1)
PAULI = (I, X, Y, Z)
SIGNS = tuple(itertools.product((-1, 1), repeat=2))


def product(a, b):
    return tuple(sum(a[2*i+k] * b[2*k+j] for k in range(2))
                 for i in range(2) for j in range(2))


def adjoint(a):
    return tuple(a[i].conjugate() for i in (0, 2, 1, 3))


def trace(a):
    return a[0] + a[3]


def history_kernel():
    # Each controlled contact expands in the identity and its named Pauli.
    # Check arbitrary coherent bypass/time histories within a definite order.
    impulse_maps = {"A": X, "B": Z}
    for order in ["AB", "BA"]:
        histories = [(), ("A",), ("B",), tuple(order)]
        for v, w in itertools.product(histories, repeat=2):
            def word(labels):
                result = I
                for label in labels:
                    result = product(impulse_maps[label], result)
                return result
            q = trace(product(adjoint(word(w)), word(v))) / 2
            classical = sum(sx**(v.count("A") + w.count("A")) *
                            sz**(v.count("B") + w.count("B"))
                            for sx, sz in SIGNS) / 4
            assert abs(q - classical) < 1e-14


def instantaneous(decay_time):
    r = math.exp(-decay_time)
    weights = ((1 + 3*r) / 4,) + ((1-r) / 4,) * 3
    q = c = 0j
    for prob, p in zip(weights, PAULI):
        ab = product(Z, product(p, X))
        ba = product(X, product(p, Z))
        q += prob * trace(product(adjoint(ba), ab)) / 2
        sx = trace(product(product(p, X), product(p, X))) / 2
        sz = trace(product(product(p, Z), product(p, Z))) / 2
        c += prob * sx * sz
    assert abs(q + r) < 1e-14 and abs(c - r) < 1e-14
    return (1 - q.real) / 2


def exponential_action(generator, initial):
    # The generator norm induced by the Euclidean (Hilbert-Schmidt) norm
    # is at most pi + 1 at all listed points.
    # The exponential Taylor tail after degree 68 is below 1e-52.
    term = list(initial)
    partial = term.copy()
    for degree in range(1, 69):
        term = [z / degree for z in generator(term)]
        partial = [a + b for a, b in zip(partial, term)]
    return partial


def rectangle(x):
    area = math.pi / 2

    def spin_generator(left, right):
        def action(a):
            l, r = product(left, a), product(a, right)
            return [(-1j * area * (l[j] - r[j]) +
                     x * (trace(a) * I[j] / 2 - a[j])) for j in range(4)]
        return action

    def field_generator(direction):
        def action(a):
            mean = sum(a) / 4
            return [(-1j * area * direction * (sx-sz) * z + x * (mean-z))
                    for (sx, sz), z in zip(SIGNS, a)]
        return action

    spin = exponential_action(spin_generator(X, Z), [0.5, 0, 0, 0.5])
    spin = exponential_action(spin_generator(Z, X), spin)
    field = exponential_action(field_generator(1), [0.25] * 4)
    field = exponential_action(field_generator(-1), field)
    dark_spin = (1 - trace(spin).real) / 2
    dark_field = (1 - sum(field).real) / 2
    assert dark_spin >= math.exp(-1.5*x) - 1e-14
    variance = 2 * (x + math.expm1(-x)) / x**2
    covariance = (math.expm1(-x) / x)**2
    ceiling = math.sin(min(math.pi, math.pi * math.sqrt(variance - covariance)) / 2)**2
    assert dark_field <= ceiling + 1e-13
    return dark_spin, dark_field, ceiling


if __name__ == "__main__":
    history_kernel()
    print(f"Instantaneous matched-pair success: {instantaneous(.1):.9f}")
    for x in (.05, .1, .2, .3, .5, .75, 1):
        q, c, upper = rectangle(x)
        print(f"lambda*w={x:.2f}  spin={q:.8f}  hard classical={c:.8f}  "
              f"classical ceiling={upper:.8f}  worst P>={(1+q-upper)/2:.8f}  "
              f"lossy worst P>={(1+.72*(q-upper))/2:.8f}")
    for x in (.1, .2):
        q, _, _ = rectangle(x)
        filtered_difference = 2 * (x + math.expm1(-x)) / x**2 - (math.expm1(-x)/x)**2
        nominal = math.pi**2 * filtered_difference
        allowable = (2 * math.asin(math.sqrt(q - 1/(3*.72))))**2
        free_cross = math.sin(math.sqrt(2*nominal)/2)**2
        success = (1 + .72 * (q - free_cross)) / 2
        if x == .1:
            assert success > .73963
        else:
            assert allowable / nominal > 1.7826
        print(f"x={x}: allowed phase second moment / nominal = {allowable/nominal:.6f}; "
              f"success with unrestricted cross-correlations >= {success:.8f}")
