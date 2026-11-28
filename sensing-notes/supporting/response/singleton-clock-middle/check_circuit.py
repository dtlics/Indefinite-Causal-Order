"""Simulate three physical qutrits in the clock, noisy clock, clock order.

Python 3, standard library only. The shared decoder is one directory above.
The noisy middle gate is Z X^s; s is its jump residue modulo three.
"""

from cmath import exp
from fractions import Fraction
from itertools import permutations, product
from math import cos, pi, sin, sqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_singlet_clock_receiver import FOUR_E, MINUS, PLUS, norm_squared, permutation_sign, real_inner


OMEGA = exp(2j*pi/3)
LEVELS = range(3)
TRIPLES = tuple(product(LEVELS, repeat=3))

# R_j^dagger R_j = E_j. These real square-root factors implement the
# same address instrument; using them fixes the detection basis as well.
TWICE_R = (
    ((1, 1, 0), (1, 0, 1), (0, 0, 0)),
    ((1, -1, 0), (0, 1, 0), (0, 0, 1)),
    ((1, 0, -1), (0, 0, 1), (0, 1, 0)),
)


def check_small(x, tolerance=4e-12):
    assert abs(x) < tolerance, x


def diagonal(xs):
    return [[x*int(i == j) for j in LEVELS] for i, x in enumerate(xs)]


def adjoint(a):
    return [[a[j][i].conjugate() for j in LEVELS] for i in LEVELS]


def multiply(a, b):
    return [[sum(a[i][k]*b[k][j] for k in LEVELS) for j in LEVELS] for i in LEVELS]


def rotate(h, a):
    return multiply(multiply(h, a), adjoint(h))


def shift(s):
    return [[int(i == (j+s) % 3) for j in LEVELS] for i in LEVELS]


def phase_equivalent(a, b):
    phase = sum(x*y.conjugate() for row, col in zip(a, b) for x, y in zip(row, col))/3
    check_small(abs(phase)-1)
    for row, col in zip(a, b):
        for x, y in zip(row, col):
            check_small(x-phase*y)


def gate(state, k, operation):
    """Apply one physical qutrit operator to a 27-component state vector."""
    result = {}
    for triple, amplitude in state.items():
        for i in LEVELS:
            out = triple[:k] + (i,) + triple[k+1:]
            result[out] = result.get(out, 0j) + amplitude*operation[i][triple[k]]
    return result


def swap_unselected(triple, address):
    i, j = (k for k in LEVELS if k != address)
    out = list(triple)
    out[i], out[j] = out[j], out[i]
    return tuple(out)


def virtual(j, displacement, phase):
    state = {}
    for m in LEVELS:
        triple = tuple((m+displacement*int(i == j)) % 3 for i in LEVELS)
        state[triple] = OMEGA**((m*phase) % 3)/sqrt(3)
    return state


def singlet():
    return {t: permutation_sign(t)/sqrt(6) for t in permutations(LEVELS)}


def verify_routing():
    # Check the first singlet excitation and the last controlled swap in the
    # actual 27-state basis, for every virtual position and both phase signs.
    first = gate(singlet(), 0, shift(1))
    v1, v2 = virtual(1, 1, 0), virtual(2, 1, 0)
    phase = sum(first.get(t, 0)*a.conjugate() for t, a in v1.items())*sqrt(2)
    check_small(abs(phase)-1)
    for t in TRIPLES:
        check_small(first.get(t, 0)-phase*(v1.get(t, 0)-v2.get(t, 0))/sqrt(2))
    for s, j, k in product((-1, 1), LEVELS, LEVELS):
        before = virtual(j, 1, s)
        after = gate(before, k, shift(1))
        want = virtual(j, -1, s)
        factor = OMEGA**((-s+s*int(k == j)) % 3)
        for t in TRIPLES:
            check_small(after.get(t, 0)-factor*want.get(swap_unselected(t, k), 0))


def template(row):
    # A normalized address-memory vector after two ideal signed queries.
    return [OMEGA**row[j]*sum(TWICE_R[j][r][k]*OMEGA**row[k] for k in LEVELS)/(2*sqrt(3))
            for j in LEVELS for r in LEVELS]


def inner(x, y):
    return sum(a.conjugate()*b for a, b in zip(x, y))


def subspace_weight(control_states, rows):
    left, right = (template(row) for row in rows)
    gram = inner(left, right)
    check_small(gram-0.25)
    total = 0.
    for control in control_states.values():
        a, b = inner(left, control), inner(right, control)
        total += (abs(a)**2+abs(b)**2-2*(a.conjugate()*gram*b).real)/(1-abs(gram)**2)
    return total


def exact_zero_weights():
    # In the Fourier frame the three zero-jump calls all equal X. Strip the
    # common input/route coefficient 1/(2 sqrt(18)); the amplitudes are integers.
    blocks = {t: [0]*9 for t in TRIPLES}
    for initial in permutations(LEVELS):
        for k, j in product(LEVELS, repeat=2):
            final = tuple((v+(i == 0)+(i == k)+(i == j)) % 3 for i, v in enumerate(initial))
            output = blocks[swap_unselected(final, j)]
            for r in LEVELS:
                output[3*j+r] += permutation_sign(initial)*TWICE_R[j][r][k]
    def overlap(block, row):
        # Strip also the template's factor 1/(2 sqrt(3)), collecting powers of omega.
        sums = [0, 0, 0]
        for j, r, k in product(LEVELS, repeat=3):
            sums[(-row[j]-row[k]) % 3] += block[3*j+r]*TWICE_R[j][r][k]
        return sums[0]-sums[2], sums[1]-sums[2]
    for rows in (PLUS, MINUS):
        total = Fraction(0)
        for block in blocks.values():
            a, b = (overlap(block, row) for row in rows)
            total += (16*(norm_squared(a)+norm_squared(b))-8*real_inner(a, b))/(15*16*54)
        assert total == Fraction(9,20)


def receiver(a, b):
    # Physical gates, coherent address, isometry, and final controlled rail
    # permutation. No hidden displacement or phase is passed to this receiver.
    early = gate(singlet(), 0, a)
    middle = [gate(early, k, b) for k in LEVELS]
    controls = {t: [0j]*9 for t in TRIPLES}
    for j, r in product(LEVELS, repeat=2):
        block = {t: sum(TWICE_R[j][r][k]*middle[k].get(t, 0) for k in LEVELS)/(2*sqrt(3))
                 for t in TRIPLES}
        for t, amplitude in gate(block, j, a).items():
            controls[swap_unselected(t, j)][3*j+r] = amplitude
    check_small(sum(inner(v, v) for v in controls.values())-1)
    return [subspace_weight(controls, rows) for rows in (PLUS, MINUS)]


def main():
    verify_routing()
    exact_zero_weights()
    for j, k, l in product(LEVELS, repeat=3):
        assert sum(TWICE_R[j][r][k]*TWICE_R[j][r][l] for r in LEVELS) == FOUR_E[j][k][l]
    z = diagonal([1, OMEGA, OMEGA**2])
    fourier = [[OMEGA**((-i*j) % 3)/sqrt(3) for j in LEVELS] for i in LEVELS]
    tilt = [[cos(.37),sin(.37),0],[-sin(.37),cos(.37),0],[0,0,1]]
    h_complex = multiply(multiply(fourier, tilt), diagonal([exp(.23j), 1, exp(-.23j)]))
    for s in (-1, 0, 1):
        noisy = multiply(z, shift(s))
        if s:
            shear = diagonal([OMEGA**((-s*j*(j+1)//2) % 3) for j in LEVELS])
            frame = multiply(fourier, shear)
            phase_equivalent(rotate(frame, z), shift(1))
            phase_equivalent(rotate(frame, noisy), diagonal([OMEGA**((-s*j) % 3) for j in LEVELS]))
        for h in (shift(0), h_complex):
            plus, minus = receiver(rotate(h, z), rotate(h, noisy))
            # The recovered phase sign t is minus the physical jump sign s.
            if s:
                check_small(plus-int(s == -1))
                check_small(minus-int(s == 1))
            else:
                check_small(plus-minus)
            plus_verdict = plus+(1-plus-minus)/2
            check_small(plus_verdict-(1-s)/2)
        print(f'Jump {s:+d}: phase +, phase -, remainder = {plus:.8f}, {minus:.8f}, {1-plus-minus:.8f}')
    print('Verified the physical three-qutrit circuit in two common frames, including the zero-jump case.')


if __name__ == '__main__':
    main()
