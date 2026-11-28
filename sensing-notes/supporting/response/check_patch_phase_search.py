"""Check spatial patch jitter, contraction bounds and coherent search. Python 3."""

import cmath
import itertools
import math


def close(left, right, tol=2e-10):
    assert abs(left-right) <= tol * max(1, abs(left), abs(right)), (left, right)


def phase_table(blocks, width, c, z, mark):
    """Averaged matrix-unit multipliers, with the bypass in position zero."""
    size = blocks*width + 1
    gram = [[0j for _ in range(size)] for _ in range(size)]
    for signs in itertools.product((-1, 1), repeat=blocks):
        mass = math.prod((1+c*sign)/2 for sign in signs)
        vector = [1] + [signs[j//width] * (z if j == mark else 1)
                        for j in range(size-1)]
        for i in range(size):
            for j in range(size):
                gram[i][j] += mass*vector[i]*vector[j].conjugate()
    return gram


def check_channel():
    for width in (1, 2, 3):
        for c in (0, .19, .94, 1):
            for angle in (.23, math.pi):
                z = cmath.exp(1j*angle)
                table = phase_table(3, width, c, z, 0)
                for i, row in enumerate(table):
                    for j, observed in enumerate(row):
                        patch_i = (i-1)//width if i else None
                        patch_j = (j-1)//width if j else None
                        atten = 1 if patch_i == patch_j else c if not i or not j else c*c
                        phase = (z if i == 1 else 1)*(z.conjugate() if j == 1 else 1)
                        close(observed, atten*phase)
                if c == 0 and (width == 1 or width == 2 and angle == math.pi):
                    other = phase_table(3, width, c, z, 1)
                    for left, right in zip(table, other):
                        for a, b in zip(left, right):
                            close(a, b)


def check_progress():
    for width in (1, 2, 3, 19, 64):
        for c in (0, .2, .9, .98):
            p = 1-c*c
            xi = c*c/p
            for angle in (.07, .91, -2.8, math.pi):
                z = cmath.exp(1j*angle)
                a = abs(1-z)
                optimum = (xi*a*a+math.sqrt((xi*a*a)**2+4*(width-1)*a*a))/2
                if optimum == 0:  # singleton and fully erased
                    continue
                center = (width-1+z.conjugate()+xi*optimum)/(width+optimum/p)
                for lam in (0, .65j, -.89, .43+.64j, (center-c*c)/p):
                    assert abs(lam) < 1
                    v = c*c + p*lam
                    penalty = p*(1-abs(lam)**2)
                    numer = (width-1)*abs(1-v)**2 + abs(1-z*v)**2
                    close(numer-optimum*penalty, (width+optimum/p)*abs(v-center)**2)
                t = min(1, a/(p*math.sqrt(width)))
                simple = width*p*t/(2-t) + a*a*(1-p*t)/(p*t*(2-t))
                assert optimum <= simple + 1e-10
                assert simple <= 2*max(a*math.sqrt(width), a*a/p) + 1e-10


def check_matched_search():
    for size in (3, 4, 7, 23, 64, 129):
        for angle in (.028, .3, -.62, 2, math.pi):
            z = cmath.exp(1j*angle)
            a = abs(1-z)
            theta = 2*math.asin(a/(2*math.sqrt(size)))
            steps = math.floor(math.pi/(2*theta))
            s0 = 1/math.sqrt(size)
            s1 = math.sqrt(1-s0*s0)
            mark, rest = s0, s1
            for _ in range(steps):
                mark *= z
                overlap = s0*mark+s1*rest
                mark += (z-1)*s0*overlap
                rest += (z-1)*s1*overlap
            analytic = (math.cos(steps*theta) + (1-z.conjugate()-a*a/(2*size))
                        *math.sin(steps*theta)/math.sin(theta))*s0
            close(mark/(z**steps), analytic)
            assert abs(mark)**2 >= 4/81 - 1e-12
            repeats = math.ceil(math.pi/(2*abs(angle)))
            dark = abs((1-z**repeats)/2)**2
            assert dark >= .5 - 1e-12
            close(abs(z**repeats-z.conjugate()**repeats)/2, abs(math.sin(repeats*angle)))


def check_residual_fringes():
    for u in (.29, .7, .98):
        for candidate in range(4):
            others = [j for j in range(4) if j != candidate][:2]
            means = [0., 0.]
            for signs in itertools.product((-1, 1), repeat=4):
                mass = math.prod((1+u*s)/2 for s in signs)
                # The actual mark is zero; the common patch sign cancels.
                signed = [-signs[0], *signs[1:]]
                for i, ref in enumerate(others):
                    means[i] += mass*signed[candidate]*signed[ref]
            close(max(means), -u*u if candidate == 0 else u*u)


def exact_steps(width):
    return math.ceil(math.pi/(4*math.asin(1/math.sqrt(width-1))) - .5)


def check_exact_scan():
    for width in range(3, 501):
        steps = exact_steps(width)
        amp = math.sin(math.pi/(4*steps+2))
        left = 1-(width-1)*amp*amp
        assert left >= -1e-12
        # Vector simulation in the marked and aggregated unmarked subspace.
        init = (amp, math.sqrt(1-amp*amp))
        marked, unmarked = init
        for _ in range(steps):
            dot = -marked*init[0] + unmarked*init[1]
            marked, unmarked = 2*dot*init[0]+marked, 2*dot*init[1]-unmarked
        close(marked**2, 1)
        for defect in (None, 0, 1, width-1):
            clean = 2 if defect in (0, 1) else 0
            assert defect != clean
    size, width = 4096, 64
    lower = math.ceil((.9*size-1)/(2*math.sqrt(width)))
    upper = (size//width)*(2+exact_steps(width))
    assert (lower, upper) == (231, 512)
    return lower, upper


if __name__ == '__main__':
    check_channel()
    check_progress()
    check_matched_search()
    check_residual_fringes()
    lower, upper = check_exact_scan()
    print(f'Patch-channel, progress and Grover checks passed. Finite query bounds {lower} and {upper}.')
