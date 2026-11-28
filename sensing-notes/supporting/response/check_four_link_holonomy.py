"""Finite qutrit checks for a moving carrier on four time-dependent links."""

import cmath
import itertools
import math
from fractions import Fraction


def eye(d):
    return [[int(i == j) for j in range(d)] for i in range(d)]


def transpose(a):
    return list(map(list, zip(*a)))


def adj(a):
    return [[v.conjugate() for v in row] for row in transpose(a)]


def mm(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def kron(a, b):
    return [[x*y for x in ar for y in br] for ar in a for br in b]


def scale(a, scalar):
    return [[scalar*x for x in row] for row in a]


def mean(mats):
    return [[sum(values)/len(mats) for values in zip(*rows)] for rows in zip(*mats)]


def close(a, b):
    return max(abs(x-y) for row, other in zip(a, b) for x, y in zip(row, other)) < 1e-11


def histories():
    # Entries are the signed numbers of traversals at AE, BE, AL, BL.
    a = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
    words = [(ae, be, al, bl) for ae, al in a for be, bl in a]
    def charges(word):
        ae, be, al, bl = word
        return ae-bl, be-al, al+bl
    pairs = [(u, v) for u, v in itertools.combinations(words, 2)
             if charges(u) == charges(v)]
    assert len(pairs) == 4 and len({w for pair in pairs for w in pair}) == 8
    for u, v in pairs:
        diff = tuple(a-b for a, b in zip(u, v))
        assert diff in ((1, -1, -1, 1), (-1, 1, 1, -1))
    return len(words), len(pairs)


def check(d):
    omega = cmath.exp(2j*math.pi/d)
    identity = eye(d)
    swap = [[int(i//d == j % d and i % d == j//d) for j in range(d*d)]
            for i in range(d*d)]
    weyls = [[[omega**(b*j) if i == (j+a) % d else 0 for j in range(d)]
              for i in range(d)] for a in range(d) for b in range(d)]
    assert close(mean([kron(u, adj(u)) for u in weyls]), scale(swap, 1/d))
    fixed = [[omega**(i*j)/math.sqrt(d) for j in range(d)] for i in range(d)]
    unitary_a = mm(kron(identity, fixed), swap)
    unitary_b = mm(kron(fixed, identity), swap)
    # EL/LE terms conditional on Z=fixed, then EE/LL terms on W=fixed.
    cases = [
        ([kron(u, mm(fixed, adj(u))) for u in weyls], unitary_a),
        ([kron(mm(fixed, adj(u)), u) for u in weyls], unitary_b),
        ([kron(mm(fixed, u), adj(u)) for u in weyls], unitary_b),
        ([kron(u, mm(fixed, adj(u))) for u in weyls], unitary_a),
    ]
    for sample, unitary in cases:
        averaged = mean(sample)
        assert close(averaged, scale(unitary, 1/d))
        assert close(mean([adj(x) for x in sample]), adj(averaged))
        # Conditional covariance leaves a CPTP residual after rescaling.
        residuals = [[[x-y for x, y in zip(row, ref)]
                      for row, ref in zip(mat, averaged)] for mat in sample]
        assert close(mean([mm(adj(r), r) for r in residuals]),
                     scale(eye(d*d), 1-1/d**2))
    # Same stationary input |0,0> on EL and LE. Jointly swap LE's outputs.
    assert abs(sum(unitary_a[i][0].conjugate()*mm(swap, unitary_b)[i][0]
                   for i in range(d*d)) - 1) < 1e-12
    # Exercise non-real, asymmetric links for contraction and transpose controls.
    early = mm(weyls[d+1], fixed)
    late = mm(weyls[2], adj(fixed))
    expected = mm(late, early)
    post = [[sum(early[k][i]*late[j][k] for k in range(d))/d**1.5
             for i in range(d)] for j in range(d)]
    assert close(post, scale(expected, d**-1.5))
    assert abs(sum(abs(v)**2 for row in post for v in row) - d**-2) < 1e-12
    bell = [int(i == j)/math.sqrt(d) for i in range(d) for j in range(d)]
    transformed = mm(kron(transpose(early), late), [[v] for v in bell])
    reference = mm(kron(identity, expected), [[v] for v in bell])
    assert close(transformed, reference)


def continuous_phase():
    d, delta, target = 3, .10, .95
    p = Fraction(1, d*d)
    for h in (Fraction(-1, 2), Fraction(1, 2)):
        bad_phase = -p*h/(1-p)
        assert p*h + (1-p)*bad_phase == 0
        assert 4*(p*h*h + (1-p)*bad_phase**2) == 1/Fraction(d*d-1)
    distance = 2*target-1
    mobile = math.ceil(2*math.asin(distance)/delta)
    lower = math.ceil(4*(d*d-1)*math.asin(distance)**2/delta**2)
    upper = math.ceil(math.log(2*(1-target))/math.log1p(-p*(1-math.cos(delta/2))))
    assert (mobile, lower, upper) == (23, 4013, 16581)
    assert (1 + math.sin(mobile*delta/2))/2 > target
    # Spin-squeezed input and summed surviving quadrature near the limiting rate.
    n = 100_000_000
    j, k = n//2, int(n**.25)
    sx = sum(math.sqrt((j-m)*(j+m+1)) for m in range(-k, k)) / (2*k+1)
    variance = p**2 * Fraction(k*(k+1), 3) + p*(1-p)*n/4
    lower_rate = (p*sx)**2/variance/n
    assert .989*float(p/(1-p)) < lower_rate <= p/(1-p)
    print(f"Continuous phase: limiting FI per qutrit {p/(1-p)}; "
          f"23 mobile packets versus {lower:,} required and {upper:,} sufficient stationary.")


if __name__ == "__main__":
    words, pairs = histories()
    for dimension in (2, 3, 4):
        check(dimension)
    p = Fraction(1, 9)
    err = lambda n: (1-p)**n/2
    assert err(19) > Fraction(1, 20) >= err(20)
    print(f"{words} stationary histories, {pairs} informative pairs.")
    print("Conditional means, Kraus residuals, endpoint SWAP, Bell herald and transpose checked.")
    print(f"Qutrit one-packet success {1-err(1)}; at 19: {float(1-err(19)):.8f}, "
          f"at 20: {float(1-err(20)):.8f}.")
    continuous_phase()
