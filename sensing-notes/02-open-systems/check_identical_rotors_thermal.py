"""Replay the identical spin-1 contact thermality comparison, standard library only."""

import cmath
import itertools
import math


MS = (-1, 0, 1)
GIBBS = (4/7, 2/7, 1/7)
SHIFT = .1


def matrix(n, entry):
    return [[entry(i, j) for j in range(n)] for i in range(n)]


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def dagger(a):
    return [[z.conjugate() for z in row] for row in zip(*a)]


def add(a, b, u=1, v=1):
    return matrix(len(a), lambda i, j: u*a[i][j]+v*b[i][j])


def unit(n):
    return matrix(n, lambda i, j: int(i==j))


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def check(a, b, tolerance=1e-10):
    assert abs(a-b)<tolerance, (a, b)


def check_matrix(a, b):
    for row, other in zip(a, b):
        for x, y in zip(row, other):
            check(x, y)


def angles(size, full_circle=True):
    return [k*2*math.pi/size for k in range(size if full_circle else 4)]


def average(matrices):
    return matrix(len(matrices[0]),
                  lambda i, j: sum(m[i][j] for m in matrices)/len(matrices))


def pulse(phi, alpha):
    # S_phi = (exp(-i phi) S_+ + exp(i phi) S_-)/2 for spin 1.
    spin = matrix(3, lambda i, j: cmath.exp(-1j*(i-j)*phi)/math.sqrt(2)
                  if abs(i-j)==1 else 0)
    return add(add(unit(3), spin, 1, -1j*math.sin(alpha)),
               product(spin, spin), 1, math.cos(alpha)-1)


def populations(label, d):
    sign = 1 if label else -1
    return GIBBS[0]-sign*d, GIBBS[1]+sign*d, GIBBS[2]


def switch_joint(d):
    dark = [0., 0., 0.]
    for u, size in enumerate((4, 8)):
        ps = populations(u, d)
        for a, b in itertools.product(angles(size), repeat=2):
            ra, rb = pulse(a, math.pi), pulse(b, math.pi)
            ab, ba = product(ra, rb), product(rb, ra)
            kd = add(ab, ba, .5, -.5)
            for i in range(3):
                check(sum(abs(kd[j][i])**2 for j in range(3) if j!=i), 0)
                dark[i] += .5*ps[i]*abs(kd[i][i])**2/size**2
    return dark


def conjugate(u, rho):
    return product(product(u, rho), dagger(u))


def ordinary_memory_check():
    n = 6
    # A common, unrestricted prototype on spin x qubit memory, in a rotated frame.
    prototypes = [matrix(n, lambda i, j: cmath.exp(2j*math.pi*i*j/n+1j*round_id*i*i)/math.sqrt(n))
                  for round_id in (0.3, 1.2, .7)]
    memory = [[.5, .3j], [-.3j, .5]]
    outs = []
    for d in (0, SHIFT):
        blocks = []
        for u, size in enumerate((4, 8)):
            ps = populations(u, d)
            rho = matrix(n, lambda i, j: ps[i//2]*memory[i%2][j%2] if i//2==j//2 else 0)
            for op in prototypes:
                samples = []
                for phi in angles(size):
                    rot = matrix(n, lambda i, j: op[i][j]*cmath.exp(-1j*(i//2-j//2)*phi))
                    samples.append(conjugate(rot, rho))
                rho = average(samples)
                for i, j in itertools.product(range(n), repeat=2):
                    if i//2!=j//2:
                        check(rho[i][j], 0)
            blocks.append(rho)
        outs.append(add(*blocks, .5, .5))
    check_matrix(*outs)


def visibility_fractional(d, full_circle):
    total = 0.
    for u, size in enumerate((4, 8)):
        av = average([pulse(phi, math.pi/2) for phi in angles(size, full_circle)])
        twice = product(av, av)
        total += .5*sum(prob*twice[i][i].real for i, prob in enumerate(populations(u, d)))
    return total


def check_comparators():
    inv = pulse(0, math.pi)
    wait = matrix(3, lambda i, j: cmath.exp(-.37j*MS[i]) if i==j else 0)
    correction = product(dagger(wait), dagger(wait))
    for a, b in ((.24, .81), (-1.25, 1.29), (.71, 2.2)):
        ra, rb = pulse(a, math.pi), pulse(b, math.pi)
        forward, rev = product(rb, ra), product(ra, rb)
        check_matrix(rev, conjugate(dagger(inv), forward))
        chronological_echo = product(product(ra, rb), ra)
        check_matrix(product(dagger(rb), chronological_echo), product(dagger(rev), forward))
        wf = product(product(rb, wait), ra)
        wr = product(product(ra, wait), rb)
        check_matrix(wr, product(correction, conjugate(dagger(inv), wf)))
    for u, size in enumerate((4, 8)):
        cat = [1/math.sqrt(2), 0, 1/math.sqrt(2)]
        bright = []
        for phi in angles(size):
            rot = pulse(phi, math.pi)
            overlap = sum(cat[i]*rot[i][j]*cat[j] for i, j in itertools.product(range(3), repeat=2))
            bright.append(abs(overlap)**2)
        check(1-sum(bright)/size, u/2)
    check(visibility_fractional(SHIFT, False)-visibility_fractional(0, False),
          -SHIFT*(2+math.sqrt(2))/32)
    check(visibility_fractional(SHIFT, True)-visibility_fractional(0, True), 0)


def binomial(n, p):
    # Build centered at the mode to avoid underflow for large sample counts.
    k = int((n+1)*p)
    weights = [0.]*(n+1)
    weights[k] = 1.
    for j in range(k, 0, -1):
        weights[j-1] = weights[j]*j/(n-j+1)*(1-p)/p
    for j in range(k, n):
        weights[j+1] = weights[j]*(n-j)/(j+1)*p/(1-p)
    norm = sum(weights)
    return [x/norm for x in weights]


def success(n):
    return .5*sum(max(a,b) for a,b in zip(binomial(n, 5/28), binomial(n, 43/280)))


def main():
    ordinary_memory_check()
    check_comparators()
    for d in (0, SHIFT):
        dark = switch_joint(d)
        ps = populations(1, d)
        check(dark[0], ps[0]/4)
        check(dark[1], 0)
        check(dark[2], ps[2]/4)
        print(f"d={d:.2f}: P(dark)={sum(dark):.9f}; downward/upward line ratio={dark[2]/dark[0]:.9f}")
    for n, target in ((1454, .9), (2395, .95)):
        assert success(n-1)<target<=success(n)
        print(f"{n} switched specimens: equal-prior success {success(n):.9f}.")
    eps = .005
    for size, desired_fourth in ((4,1), (8,0)):
        phis = angles(size)
        weights = [(1+2*eps*math.cos(phi))/size for phi in phis]
        for order, expected in ((1,eps), (2,0), (4,desired_fourth)):
            check(sum(w*cmath.exp(1j*order*phi) for w, phi in zip(weights, phis)), expected)
    tv = 2*2395*SHIFT*math.comb(4,2)*2*eps**2
    print(f"Four ordinary contacts per specimen, residual harmonics .005: success <= {(1+tv)/2:.7f}.")
    print(f"Independent 10-degree rms jitter retains {math.exp(-16*math.radians(10)**2):.6%} contrast.")
    print("Covariant coherent memory, held-angle echo, controlled energy inversion, "
          "outer-level preparation and fractional pulses verified.")


if __name__ == "__main__":
    main()
