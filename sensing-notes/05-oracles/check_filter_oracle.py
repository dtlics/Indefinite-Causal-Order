"""Checks for the coherently addressed polarizer marker. Uses the Python standard library."""

from cmath import exp
from itertools import product
from math import cos, sin, sqrt
from random import Random


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def kron(a, b):
    return [[a[i][k] * b[j][l] for k in range(len(a[0])) for l in range(len(b[0]))]
            for i in range(len(a)) for j in range(len(b))]


def scaled_sum(a, az, b, bz):
    return [[az*x + bz*y for x, y in zip(row, other)] for row, other in zip(a, b)]


def apply(a, v):
    return [sum(x*y for x, y in zip(row, v)) for row in a]


def overlap(a, b):
    return sum(x.conjugate()*y for x, y in zip(a, b))


def vector(theta, phi):
    return [sin(theta)*cos(phi), sin(theta)*sin(phi), cos(theta)]


def film(n, sign, a, b):
    x, y, z = n
    return [[a+b*sign*z, b*sign*(x-1j*y)], [b*sign*(x+1j*y), a-b*sign*z]]


I2 = [[1, 0], [0, 1]]
SINGLET = [0, 1/sqrt(2), -1/sqrt(2), 0]
SWAP = [[int(k == (i % 2)*2+i//2) for k in range(4)] for i in range(4)]


def check_frozen():
    rng = Random(328)
    for a, b in ((.5,.5), (.5,.45), (.75,.2)):
        for _ in range(20):
            n, m = (vector(rng.uniform(0,3.14), rng.uniform(0,6.28)) for _ in range(2))
            t = 1-overlap(n,m)**2
            for sa, sb in product((-1,1), repeat=2):
                v = sa*sb*overlap(n,m)
                A, B = film(n,sa,a,b), film(m,sb,a,b)
                dark = scaled_sum(mul(A,B), .5, mul(B,A), -.5)
                double = mul(dark, dark)
                assert max(abs(double[i][j]+b**4*t*I2[i][j]) for i in range(2) for j in range(2)) < 1e-14
                after_a = apply(kron(A,I2), SINGLET)
                after_b = [apply(kron(B,I2), w) for w in (after_a, apply(SWAP,after_a))]
                z, y = [overlap(SINGLET,w) for w in after_b]
                assert abs(z-(a*a+b*b*v)) < 1e-14
                assert abs(y+(a*a-b*b*v)) < 1e-14
                assert abs(z*y+(a**4-b**4+b**4*t)) < 1e-14
                survival = sum(overlap(w,w).real for w in after_b)
                assert abs(survival-2*(a*a+b*b)**2) < 1e-14
    print('Frozen arbitrary axes: squared dark, chronological amplitudes and total dose verified.')


def check_gram():
    frames = [vector(.5,1.3),vector(1.2,2.4)]
    # Two marked addresses, equally likely preparations. Environment is identical on survival.
    def cross(waves):
        return sum(overlap(x,y) for x,y in waves)/len(waves)
    def signed(u, s):
        return [s*x for x in u]
    independent = [(signed(u,s),signed(u,r)) for u in frames for s,r in product((-1,1), repeat=2)]
    shared = [(signed(u,s),signed(u,s)) for u in frames for s in (-1,1)]
    assert abs(cross(independent)) < 1e-14
    assert abs(cross(shared)-1) < 1e-14
    # A common fluctuating phase is invisible between marks but destroys interference with a bypass.
    phases=[exp(0j),exp(1j*3.141592653589793)]
    assert abs(sum(phases)) < 1e-14
    assert abs(sum(abs(z)**2 for z in phases)/2-1) < 1e-14
    print('Between-mark overlaps: independent signs 0, common signs 1, fair common-sign versus bypass 0.')


def check_compilation():
    t = 1/4
    for a,b in ((.5,.5),(.5,.45)):
        kappa, offset = b**4*t, a**4-b**4
        c = kappa/(2+kappa+2*offset)
        bypass, active = c*(1+2*offset/kappa), -2*c/kappa
        assert abs(abs(bypass)+abs(active)-1) < 1e-14
        for mark in (0,1):
            assert abs(bypass+active*(offset+kappa*mark)-c*(-1)**mark) < 1e-14
        if a==b:
            assert abs(c**2-1/16641)<1e-14
    d, label = 16, 11
    marked = [((x&label).bit_count()%2) for x in range(d)]
    amplitudes=[sum((-1)**((x&y).bit_count())*marked[x] for x in range(d))/d for y in range(d)]
    assert abs(amplitudes[0]-.5)<1e-14 and abs(amplitudes[label]+.5)<1e-14
    assert sum(abs(x)**2 for x in amplitudes)==.5
    print('Exact reflection: ideal 30-degree example has success 1/16641; parity label has amplitude -kappa/2.')


def check_ordinary_reflection():
    # Four spin-half qubits, targets first. Total spin squared equals the sum
    # of the six pair swaps. Spectral projectors below use eigenvalues 0, 2, 6.
    eye = [[int(i==j) for j in range(16)] for i in range(16)]
    spin2 = [[0]*16 for _ in range(16)]
    for i in range(16):
        for p in range(4):
            for q in range(p):
                changed = ((i>>p)^(i>>q)) & 1
                dest = i ^ ((changed<<p)|(changed<<q))
                spin2[dest][i] += 1
    minus2 = scaled_sum(spin2,1,eye,-2)
    zero12 = mul(minus2, scaled_sum(spin2,1,eye,-6))
    two24 = mul(spin2, minus2)
    omega = [0.0]*16
    for pos in (3,12):
        omega[pos] = 1/sqrt(3)
    for pos in (5,6,9,10):
        omega[pos] = -1/(2*sqrt(3))
    identity_memory = kron(I2,I2)
    tstar=.25
    w0=(3*tstar-4)/8
    W=scaled_sum(zero12,w0/12,two24,1/24)
    rng = Random(17)
    for _ in range(20):
        a, b = (vector(rng.uniform(0,3.14),rng.uniform(0,6.28)) for _ in range(2))
        for s, r in product((-1,1), repeat=2):
            pa, pb = film(a,s,.5,.5), film(b,r,.5,.5)
            psi = apply(kron(kron(pa,pa),identity_memory),omega)
            psi = apply(W,psi)
            psi = apply(kron(kron(pb,pb),identity_memory),psi)
            t=1-overlap(a,b)**2
            assert abs(overlap(omega,psi)-(tstar-2*t)/24) < 1e-14
    print('Independent 16-dimensional spin-filter check passed; direct chronological reflection succeeds with 1/9216.')


if __name__ == '__main__':
    check_frozen()
    check_gram()
    check_compilation()
    check_ordinary_reflection()
