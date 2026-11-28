"""Check the signal using Cartesian spin-1 rotations and a Fourier quadrature."""
from math import cos, pi, sin, sqrt


def rotation(axis, angle):
    x, y, z = axis
    generator = [[0, -z, y], [z, 0, -x], [-y, x, 0]]
    return [[int(i == j) * cos(angle) + (1 - cos(angle)) * axis[i] * axis[j]
             + sin(angle) * generator[i][j] for j in range(3)] for i in range(3)]


def multiply(left, right):
    return [[sum(a*b for a, b in zip(row, column)) for column in zip(*right)]
            for row in left]


def samples(r):
    # The probability contains only magnetic Fourier orders 0, ±1, ±2.
    # This signed, five-node quadrature integrates them exactly.
    for j in range(5):
        angle = 2*pi*j/5
        yield angle, (1 + 2*r*cos(angle) + 2*r**4*cos(2*angle))/5


def direct_signal(x, r_a, r_b):
    p = 0.
    for alpha, wa in samples(r_a):
        a = rotation([0., 0., 1.], alpha)
        for beta, wb in samples(r_b):
            b = rotation([sqrt(1-x*x), 0., x], beta)
            ab, ba = multiply(a, b), multiply(b, a)
            p += wa*wb*sum((ab[i][j]-ba[i][j])**2 for i in range(3)
                            for j in range(3))/12
    return p


def direct_rank_matrix(r):
    schur = [[r**((i-j)**2) for j in range(3)] for i in range(3)]
    rows = [[1/sqrt(3)]*3, [-1/sqrt(2), 0., 1/sqrt(2)],
            [1/sqrt(6), -2/sqrt(6), 1/sqrt(6)]]
    return multiply(multiply(rows, schur), list(zip(*rows)))


if __name__ == "__main__":
    worst = 0.
    for ra in (0., .07, .25, .5, .91, 1.):
        m = direct_rank_matrix(ra)
        off = sqrt(2)*(ra**4-ra)/3
        expected = [[1+(4*ra+2*ra**4)/3, 0., off], [0., 1-ra**4, 0.],
                    [off, 0., 1-4*ra/3+ra**4/3]]
        worst = max(worst, max(abs(m[i][j]-expected[i][j])
                               for i in range(3) for j in range(3)))
        for rb in (0., .17, .4, .65, .99, 1.):
            for x in (-.81, -.2, 0., .52, .8, 1.):
                y = 1-x*x
                formula = 8/3*(y*(1-ra)*(1-rb)/4
                               - y*y*(3-4*ra+ra**4)*(3-4*rb+rb**4)/64)
                worst = max(worst, abs(direct_signal(x, ra, rb) - formula))
    assert worst < 1e-12
    print(f"Cartesian rotations at 216 parameter triples and six Choi matrices agree to {worst:.2e}.")
