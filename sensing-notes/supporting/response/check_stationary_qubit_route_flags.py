"""Check the qubit residual Gram and the ordinary receiver's three outcomes."""

from itertools import product
from math import cos, pi, sin, sqrt
from random import Random


def inner(a, b):
    return sum(x.conjugate() * y for x, y in zip(a, b))


def sigma(a, v):
    x, y = v
    return ((y, x), (-1j * y, 1j * x), (x, -y))[a]


def spin(axis, v):
    return [sum(axis[a] * sigma(a, v)[k] for a in range(3)) for k in range(2)]


def cross(x, y):
    return [x[(i+1) % 3] * y[(i+2) % 3] - x[(i+2) % 3] * y[(i+1) % 3]
            for i in range(3)]


def unit(x):
    scale = sqrt(inner(x, x).real)
    return [a / scale for a in x]


def frames():
    # Icosahedral vertices integrate quartics in z. At each z, four tangent
    # directions integrate the needed quadratics in g.
    phi = (1 + sqrt(5)) / 2
    for offset, s, t in product(range(3), (1, -1), (1, -1)):
        point = [0, s, t * phi]
        z = unit(point[offset:] + point[:offset])
        e = unit(cross(z, [0, 0, 1]))
        f = cross(z, e)
        for k in range(4):
            g = [cos(k*pi/2)*x + sin(k*pi/2)*y for x, y in zip(e, f)]
            yield z, g


def contractions(vector, coeff):
    return [sum(coeff[b] * vector[b][k] for b in range(3)) for k in range(2)]


def axial_quadratic(u):
    value = 0j
    for b in range(3):
        c, a = (b+1) % 3, (b+2) % 3
        value += 1j * (inner(u[b], sigma(a, u[c])) - inner(u[c], sigma(a, u[b])))
    return value.real


def check_gram():
    rng = Random(3041)
    pts = list(frames())
    inputs = [[[(1 if 2*b+k == i else 0) for k in range(2)] for b in range(3)]
              for i in range(6)]
    inputs.extend([[[complex(rng.uniform(-1, 1), rng.uniform(-1, 1)) for _ in range(2)]
                    for _ in range(3)] for _ in range(80)])
    worst = 0
    for u in inputs:
        norm = sum(inner(x, x).real for x in u)
        ell = axial_quadratic(u)
        assert -norm-1e-12 <= ell <= 2*norm+1e-12
        idle = mark = 0
        for z, g in pts:
            d0 = [0j, 0j]
            for b in range(3):
                eb = [int(i == b) for i in range(3)]
                part = spin(cross(eb, z), u[b])
                d0 = [a+1j*v for a, v in zip(d0, part)]
            d1 = [x+y for x, y in zip(spin(z, contractions(u, g)),
                                      spin(g, contractions(u, z)))]
            idle += inner(d0, d0).real / len(pts)
            mark += inner(d1, d1).real / len(pts)
        worst = max(worst, abs(idle-(2*norm+ell)/3), abs(mark-(2*norm-ell)/3))
        for q in (0.1, 0.25, 0.5, 2/3, 0.9):
            leak = (1-q)*idle + q*mark
            assert leak + 1e-12 >= min(1+2*q, 4*(1-q))*norm/3
    assert worst < 2e-13
    print(f"48 rotation frames, six basis vectors and 80 complex tests; Gram error {worst:.2g}")


def check_receiver():
    # In the Bell-Pauli basis the interposed controlled-Pauli vector gives
    # orthonormal A_a=|a>|0> and B_a=|0>|a>. The other nine outputs carry
    # the zero-mean local residual. Compute the mean and the two flag projections.
    for z, g in frames():
        v = [-x for x in cross(z, g)]
        for u, s in product((0.19, pi/4, 1.13), (-1, 1)):
            a = [(cos(u)*x+s*sin(u)*y)/2 for x, y in zip(z, v)]
            b = [(cos(u)*x-s*sin(u)*y)/2 for x, y in zip(z, v)]
            idle = sum(abs(x+y)**2/2 for x, y in zip(a, b))
            mark = sum(abs(x-y)**2/2 for x, y in zip(a, b))
            assert abs(idle-cos(u)**2/2) < 1e-13
            assert abs(mark-sin(u)**2/2) < 1e-13
            assert abs(1-idle-mark-0.5) < 1e-13
    print("Controlled-Pauli receiver: idle (1-q)/2, mark q/2, private-address record 1/2")


if __name__ == "__main__":
    check_gram()
    check_receiver()
