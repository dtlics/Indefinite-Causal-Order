"""Finite two-local-probe and live-field checks. Run with Python 3 -B."""
from fractions import Fraction as F
from itertools import product
from math import isclose, log, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "03-models"))
from check_elliptical_filter_axes import eye, permute, symmetric


def check_parallel_active():
    identity = eye(16)
    triplets = symmetric(2).kron(symmetric(2))
    odd = F(1, 2) * triplets @ (identity - permute([2, 3, 0, 1]))
    input_singlet = F(1, 2) * (identity - permute([2, 1, 0, 3]))
    assert odd @ odd == odd
    assert sum(odd.get((i, i), 0) for i in range(16)) == 3
    assert odd @ input_singlet @ odd == F(1, 2) * odd
    for fraction in (F(1, 6), F(1, 4), F(2, 5), F(3, 4)):
        inverse_norm = (1 / fraction) * input_singlet + 3 / (1 - fraction) * (identity - input_singlet)
        scale = 2 * fraction * (1 - fraction) / (1 + 2 * fraction)
        assert scale * odd @ inverse_norm @ odd == odd
    optimum_fraction = 1 / (1 + sqrt(3))
    optimum_scale = 2 * optimum_fraction * (1 - optimum_fraction) / (1 + 2 * optimum_fraction)
    assert isclose(2 * optimum_scale, 4 - 2 * sqrt(3))
    return 2 * optimum_scale


def multiply(a, b):
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)) for i in range(2))


def spin_kick(q, sign, vector):
    x, y, z = vector
    a, b = sqrt(1 - q), -1j * sign * sqrt(q)
    return ((a + b*z, b*(x - 1j*y)), (b*(x + 1j*y), a - b*z))


def dark_probability(left, right):
    # Balanced interferometer and an unpolarized input.
    return sum(abs(left[i][j] - right[i][j])**2 for i, j in product(range(2), repeat=2)) / 8


def adjoint(a):
    return tuple(tuple(a[j][i].conjugate() for j in range(2)) for i in range(2))


def check_teleportation():
    # Test all target/control matrix units. A Pauli orbit already has the
    # required symmetry. Use noncommuting rotations with nonreal entries.
    paulis = (((1, 0), (0, 1)), ((0, 1), (1, 0)),
              ((0, -1j), (1j, 0)), ((1, 0), (0, -1)))
    a = spin_kick(.25, 1, (2/3, 1/3, 2/3))
    b = spin_kick(.4, -1, (1/3, 2/3, -2/3))
    singlet = ((0, 1/sqrt(2)), (-1/sqrt(2), 0))
    conjugate = lambda v: tuple(tuple(z.conjugate() for z in row) for row in v)
    close = lambda v, w: max(abs(v[i][j]-w[i][j]) for i, j in product(range(2), repeat=2)) < 2e-14
    assert close(multiply(multiply(a, singlet), conjugate(b)), multiply(multiply(a, b), singlet))
    orders = (multiply(b, a), multiply(a, b))
    def controlled_block(gate0, gate1, i, j):
        return [[gate0[u][i]*gate1[v][j].conjugate() for v in range(2)] for u in range(2)]
    for k, l, i, j in product(range(2), repeat=4):
        expected, teleported = [[0j]*2 for _ in range(2)], [[0j]*2 for _ in range(2)]
        for field_rotation in paulis:
            v, w = (multiply(multiply(field_rotation, orders[o]), field_rotation) for o in (k, l))
            ideal = controlled_block(v, w, i, j)
            for row, col in product(range(2), repeat=2):
                expected[row][col] += ideal[row][col]/4
            for correction in paulis:
                # Bell bra on reference/input after the fixed singlet-to-Phi
                # basis change. Each conditional branch carries amplitude 1/2.
                c, d = (multiply(multiply(correction, op), conjugate(correction)) for op in (v, w))
                result = controlled_block(c, d, i, j)
                for row, col in product(range(2), repeat=2):
                    teleported[row][col] += result[row][col]/16
        assert close(expected, teleported)



def check_live_and_stored():
    for q in (0.15, 0.25, 0.8):
        for cosine in (-1., -0.4, 0., 0.6, 1.):
            first = (0., 0., 1.)
            second = (0., sqrt(1 - cosine*cosine), cosine)
            stored, device_tag, additive, time_tag = 0., 0., 0., 0.
            for e, f in product((-1, 1), repeat=2):
                ea, fb = spin_kick(q, e, first), spin_kick(q, f, second)
                left = multiply(fb, ea)
                stored += dark_probability(left, multiply(ea, fb)) / 4
                reordered_tags = multiply(spin_kick(q, e, second), spin_kick(q, f, first))
                device_tag += dark_probability(left, reordered_tags) / 4
                time_tag += dark_probability(left, left) / 4
                additive += dark_probability(ea, fb) / 4
            assert isclose(stored, q*q*(1 - cosine*cosine), abs_tol=2e-15)
            assert isclose(device_tag, q*(1-q)*(1-cosine), abs_tol=2e-15)
            assert isclose(additive, q/2, abs_tol=2e-15)
            assert time_tag == 0.


def independent_bell_rate(q, z):
    t = F(2, 3) * (1-z)
    masses = ((1-t)/3, t/2, (4-t)/6)
    tangent = (F(-1, 3), F(1, 2), F(-1, 6))
    assert sum(masses) == 1 and sum(tangent) == 0
    info = q*q*sum(d*d/p for d, p in zip(tangent, masses))
    return F(4, 9) * -log(z) * z*z * info


if __name__ == "__main__":
    coefficient = check_parallel_active()
    check_live_and_stored()
    check_teleportation()
    q, z = F(1, 4), F(9, 10)
    t = F(2, 3)*(1-z)
    assert q*q*t == F(1, 240)
    assert F(9, 16)*q*q*t == F(3, 1280)
    print("Stationary active-probe dark coefficient:", coefficient)
    print("Dark probabilities (two local Bells, optimal parallel, causal adaptive, switch):",
          float(q*q*t/2), coefficient*float(q*q*t), float(F(9, 16)*q*q*t), float(q*q*t))
    print("Local Bell-pair dimensionless information rate:", independent_bell_rate(q, z))
    print("Stored vs live sign-tag and singly routed fringe identities verified.")
    print("Inverse-wing simulation verified for the full Pauli-orbit switched channel.")

