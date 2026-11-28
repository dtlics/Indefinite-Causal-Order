"""Check spin-3/2 powder rotations, transpose simulation, and magnetic comparators."""

import cmath
import itertools
import math
import random


def matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def dagger(a):
    return [[z.conjugate() for z in row] for row in zip(*a)]


def product(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def combination(a, b, u=1, v=1):
    return matrix(len(a), lambda i, j: u*a[i][j]+v*b[i][j])


def close(a, b, tol=1e-10):
    assert abs(a-b)<tol, (a, b)


def check_matrix(a, b):
    for row, other in zip(a, b):
        for x, y in zip(row, other):
            close(x, y)


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def hs(a, b):
    return sum(x.conjugate()*y for r, s in zip(a, b) for x, y in zip(r, s))/len(a)


def unit(v):
    norm = math.sqrt(sum(x*x for x in v))
    return tuple(x/norm for x in v)


def spin_half(axis, angle):
    x, y, z = unit(axis)
    c, s = math.cos(angle/2), math.sin(angle/2)
    return [[c-1j*s*z, -1j*s*(x-1j*y)], [-1j*s*(x+1j*y), c+1j*s*z]]


def spin_three_halves(axis, angle):
    u = spin_half(axis, angle)
    # The symmetric three-spin-half basis is ordered by decreasing spin projection.
    strings = list(itertools.product((0, 1), repeat=3))
    dicke = [[v for v in strings if sum(v)==k] for k in range(4)]
    def entry(i, j):
        return (sum(math.prod(u[a][b] for a, b in zip(x, y))
                    for x in dicke[i] for y in dicke[j])
                /math.sqrt(len(dicke[i])*len(dicke[j])))
    return matrix(4, entry)


def basis_for(axis):
    x, y, z = unit(axis)
    if abs(z)==1:
        return spin_three_halves((0, 1, 0), 0 if z>0 else math.pi)
    return spin_three_halves((-y, x, 0), math.acos(z))


MS = (1.5, .5, -.5, -1.5)
IDENTITY = matrix(4, lambda i, j: int(i==j))
J = spin_three_halves((0, 1, 0), math.pi)


def gate(axis, a, b):
    r = basis_for(axis)
    phase = matrix(4, lambda i, j: cmath.exp(-1j*(a*(MS[i]**2-1.25)+b*MS[i])) if i==j else 0)
    return product(product(r, phase), dagger(r))


def quadrupole(axis):
    r = basis_for(axis)
    diag = matrix(4, lambda i, j: (MS[i]**2-1.25) if i==j else 0)
    return product(product(r, diag), dagger(r))


def reverse(a):
    return product(product(J, list(zip(*a))), dagger(J))


def check_pair(n, m):
    y = (3*sum(x*z for x, z in zip(n, m))**2-1)/2
    q, s = quadrupole(n), quadrupole(m)
    check_matrix(product(q, q), IDENTITY)
    check_matrix(combination(product(q, s), product(s, q), .5, .5),
                 combination(IDENTITY, IDENTITY, y, 0))
    a, b = gate(n, math.pi/4, 0), gate(m, math.pi/4, 0)
    c, d = product(b, a), product(a, b)
    check_matrix(reverse(c), d)
    dark = hs(combination(c, d, .5, -.5), combination(c, d, .5, -.5)).real
    close(dark, (1-y*y)/4)
    bell_return = abs(trace(c)/4)**2
    close(bell_return, (1-y)**2/4)
    close(1-dark-bell_return, (1+y)/2)

    a, b = gate(n, .21, .13), gate(m, -.51, -.09)
    an, bn = gate(n, .21, -.13), gate(m, -.51, .09)
    cp, dp, cm, dm = product(b, a), product(a, b), product(bn, an), product(an, bn)
    check_matrix(reverse(cp), dm)
    x = matrix(4, lambda i, j: (i+1j*j+1)/19)
    def off(left, right):
        return product(product(left, x), dagger(right))
    true = combination(off(cp, dp), off(cm, dm), .5, .5)
    simulated = combination(off(cp, dm), off(cm, dp), .5, .5)
    check_matrix(combination(true, simulated, 1, -1),
                 off(combination(cp, cm, .5, -.5), combination(dp, dm, 1, -1)))


def check_cube_bell_measurement():
    axes_angles = [((0, 0, 1), 0)]
    for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        axes_angles += [(v, angle) for angle in (math.pi/2, math.pi, -math.pi/2)]
    for y, z in itertools.product((1, -1), repeat=2):
        axes_angles += [((1, y, z), a) for a in (2*math.pi/3, -2*math.pi/3)]
    for pos in range(3):
        for sign in (1, -1):
            v = [1, sign]
            v.insert(pos, 0)
            axes_angles.append((v, math.pi))
    assert len(axes_angles)==24
    vectors = [[z/2 for row in spin_three_halves(axis, angle) for z in row]
               for axis, angle in axes_angles]
    for i in range(16):
        for j in range(16):
            close((16/24)*sum(v[i]*v[j].conjugate() for v in vectors), int(i==j))


def main():
    rng = random.Random(2958)
    for _ in range(36):
        check_pair(*(unit([rng.gauss(0, 1) for _ in range(3)]) for _ in range(2)))
    check_cube_bell_measurement()

    z, x = (0, 0, 1), (1, 0, 0)
    a, b = gate(z, math.pi/4, .1), gate(x, math.pi/4, .1)
    c, d = product(b, a), product(a, b)
    dark = (1-hs(d, c).real)/2
    comp = (1-abs(hs(a, b))**2)/2
    assert comp>0 and dark>0
    aa = product(a, a)
    rank_vectors = ((1, 1, 1, 1), (3, 1, -1, -3), (1, -1, -1, 1), (1, -3, 3, -1))
    components = [abs(sum(v[i]*aa[i][i] for i in range(4))) for v in rank_vectors]
    assert min(components)>.01
    simulated = (1-hs(reverse(aa), aa).real)/2
    close(simulated, (1-(math.cos(.2)+math.cos(.6))/2)/2)
    assert simulated<=4*math.sin(.15)**2
    print(f"36 quadrupole and hybrid pairs, 24-element covariant Bell POVM: passed."
          f"\nHybrid areas pi/4 and .1: spurious parallel dark {simulated:.7f}, "
          f"true orthogonal dark {dark:.7f}, ordinary two-program alarm {comp:.7f}.")

    t = math.pi/4
    cos_t = math.cos(t)
    sw, ordinary = math.sin(t)**2/4, 9*math.sin(t)**2/64
    residual = 1-((1+cos_t)/2)**2
    threshold = (sw-ordinary)/(residual-ordinary)
    close(threshold, 7*(1+cos_t)/(39+7*cos_t))
    ma, mb = (0, 0, 1), (math.sin(t), 0, cos_t)
    for sa, sb in itertools.product((1, -1), repeat=2):
        ua, ub = spin_half(ma, sa*math.pi/2), spin_half(mb, sb*math.pi/2)
        close((1-hs(product(ua, ub), product(ub, ua)).real)/2, sw)
    simultaneous = sum(math.sin(.5*math.pi*math.sqrt(2+2*sign*cos_t))**2
                       for sign in (1, -1))/2
    print(f"45-degree magnetic contacts: switched {sw:.7f}, independent ordinary {ordinary:.7f},"
          f"\nordinary at 20% correlation <= {.8*ordinary+.2*residual:.7f}, "
          f"correlation threshold {threshold:.7f}, simultaneous {simultaneous:.7f}.")


if __name__ == "__main__":
    main()
