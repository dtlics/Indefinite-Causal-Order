"""Certify a two-contact spin-one current test. Requires Python and NumPy."""
from fractions import Fraction
from itertools import product
from math import cos, exp, factorial, pi, sin, sqrt
from pathlib import Path

import numpy as np


SCALE = 10_000_000
DUAL_BOUND = Fraction(7568, 10000)
POINT_WEIGHT = {1: Fraction(1, 21), 2: Fraction(4, 105), 3: Fraction(9, 280)}
DIRECTIONS = [v for v in product((-1, 0, 1), repeat=3) if any(v)]


def double_factorial(n):
    return 1 if n <= 1 else n * double_factorial(n - 2)


def audit_sphere_rule():
    # Each v is normalized by dividing by sqrt(k). Independent coordinate sign
    # symmetry accounts for every monomial having any odd exponent.
    for exponents in product(range(4), repeat=3):
        degree = sum(exponents)
        if degree > 3:
            continue
        measured = Fraction(0)
        for v in DIRECTIONS:
            k = sum(a*a for a in v)
            factor = np.prod([a**(2*p) for a, p in zip(v, exponents)])
            measured += POINT_WEIGHT[k] * int(factor) / k**degree
        exact = Fraction(1, double_factorial(2*degree+1))
        for p in exponents:
            exact *= double_factorial(2*p-1)
        assert measured == exact


def signed_choi_vertices():
    # Both signed vertices equal i sqrt(3)/6720 times these integer matrices.
    right = np.zeros((81, 81), dtype=np.int64)
    left = right.copy()
    for v in DIRECTIONS:
        x, y, z = v
        k = x*x + y*y + z*z
        cross = np.array([[0, -z, y], [z, 0, -x], [-y, x, 0]], dtype=np.int64)
        ell = 3*np.outer(v, v) - k*np.eye(3, dtype=np.int64)
        clock = np.outer(ell, cross) + np.outer(cross, ell)
        edge = np.kron(ell, cross) + np.kron(cross, ell)
        weight = POINT_WEIGHT[k] * 6720 / (8*k**3)
        assert weight.denominator == 1
        right += weight.numerator * np.kron(clock, edge)
        left += weight.numerator * np.kron(edge, clock)
    return right, left


def certify_positive(real, imag=None):
    if imag is None:
        imag = np.zeros_like(real)
    assert np.array_equal(real, real.T) and np.array_equal(imag, -imag.T)
    m = max(int(np.abs(real).max()), int(np.abs(imag).max()), 1)
    normalized = real.astype(float)/m + 1j*imag.astype(float)/m
    reserve = np.linalg.eigvalsh(normalized)[0]/2
    assert reserve > 0
    # Cholesky only proposes an integer factor. The check below is exact.
    factor = np.linalg.cholesky(normalized-reserve*np.eye(len(real)))
    scale = 1 << 34
    u = np.rint(factor.real*scale).astype(np.int64).astype(object)
    v = np.rint(factor.imag*scale).astype(np.int64).astype(object)
    rr = real.astype(object)*scale**2 - m*(u@u.T+v@v.T)
    ri = imag.astype(object)*scale**2 - m*(v@u.T-u@v.T)
    diagonal = rr.diagonal()
    radii = np.abs(rr).sum(1) - np.abs(diagonal) + np.abs(ri).sum(1)
    assert np.all(diagonal > radii)


def trace_output(a):
    d = len(a)//3
    return a.reshape(d, 3, d, 3).trace(axis1=1, axis2=3)


def certify_dual():
    path = Path(__file__).with_name("spin-current-axis-dual.npz")
    with np.load(path, allow_pickle=False) as data:
        right, left, shared = (data[k].astype(np.int64) for k in ("YR", "YL", "Z"))
        octagon_y = [data[f"oct_Y{j}"].astype(np.int64) for j in range(4)]
        octagon_z = data["oct_Z"].astype(np.int64)
    assert right.shape == left.shape == (81, 81) and shared.shape == (9, 9)
    ident = np.eye(3, dtype=np.int64)
    # An upper rational approximation to sqrt(3) certifies all smaller signed
    # multiples by convexity. The opposite sign follows by complex conjugation.
    top, bottom = 1_732_051, 1_000_000
    assert top**2 > 3*bottom**2
    r, l = signed_choi_vertices()
    for y, g in zip((right, left), (r, l)):
        assert int(np.abs(y).max())*6720*bottom < 2**63
        assert int(np.abs(g).max())*top*SCALE < 2**63
        certify_positive(y*(6720*bottom), g*(top*SCALE))
        certify_positive(np.kron(shared, ident)-trace_output(y))
    cap = 2*DUAL_BOUND*SCALE
    assert cap.denominator == 1
    certify_positive(cap.numerator*ident-trace_output(shared))
    # Signed hull |alpha|, |beta| <= .190 and |alpha|+|beta| <= .226.
    numbers = [(190, 36), (190, -36), (36, 190), (36, -190)]
    for y, (a, b) in zip(octagon_y, numbers):
        g = (a*r+b*l).astype(object)
        certify_positive(y.astype(object)*(6720*bottom*1000), g*(top*SCALE))
        certify_positive(np.kron(octagon_z, ident)-trace_output(y))
    cap = 2*Fraction(1488, 10000)*SCALE
    certify_positive(cap.numerator*ident-trace_output(octagon_z))


def report():
    t, fraction = .60, .80
    argument = sqrt(3)*fraction*t/4
    square = 2*exp(-5*t/4)*sin(argument)
    universal = float(DUAL_BOUND)*(2/sqrt(3))*square
    ordinary = .1488
    print(f"Ordinary success <= {(1+ordinary)/2:.10f}; using the sum constraint alone <= {(1+universal)/2:.10f}")
    for width, uncertainty, eta, vis in [(30, 20, 1, 1), (30, 20, .95, .95), (10, 10, .95, .95), (10, 10, .90, .90)]:
        x, phase = width*pi/180, uncertainty*pi/180
        signal = 2*exp(-5*t/4)*sin(argument*sin(x)/x*cos(phase))
        assert eta*vis*signal > ordinary
        print(f"Window half-width {width}, phase error +/-{uncertainty} degrees, "
              f"survival {eta}, visibility {vis}: success >= {(1+eta*vis*signal)/2:.10f}")
    # A conservative rational bound for the 10-degree example. Standard bounds
    # sin(z)>=z-z^3/6 and cos(z)>=1-z^2/2 hold across these intervals.
    F = Fraction
    root_lo, root_hi = F(173205, 100000), F(173206, 100000)
    upper_a = root_hi*F(3,25)
    upper_sin = upper_a-upper_a**3/6+upper_a**5/120
    lower_decay = sum((-F(3,4))**j/factorial(j) for j in range(12))
    upper_decay = sum((-F(3,4))**j/factorial(j) for j in range(11))
    ordinary_upper = DUAL_BOUND*4*upper_decay*upper_sin/root_lo
    assert 4*upper_decay*upper_sin/root_lo < F(".226")
    large_a = 2*upper_a
    single_upper = 2*sum((-F(9,10))**j/factorial(j) for j in range(11))*(large_a-large_a**3/6+large_a**5/120)/root_lo
    assert single_upper < F(".190")
    angle_hi = F(355,113)/18
    lower_a = root_lo*F(3,25)*(1-angle_hi**2/6)*(1-angle_hi**2/2)
    switched_lower = F(95,100)**2*2*lower_decay*(lower_a-lower_a**3/6)
    assert (1+ordinary_upper)/2 < F("0.585181")
    assert (1+switched_lower)/2 > F("0.58620")
    assert (1+switched_lower*(F(90,95)**2))/2 > F("0.57735")

    # One-period variant. For dimensionless half-durations u +/- v and
    # nu=pi/.6, |drive| is at most .8 sin(nu*x)/nu in a window of length x.
    # The sum envelope is (4*k/sqrt(3)) e^(-5u/2) sin(nu*u), with
    # k=sqrt(3)*.8/(2*nu). Concavity gives the tangent at nu*u=pi/3.
    # Maximizing the tangent times the exponential gives (8/25) exp(-z).
    period_root_hi = F(1732050808, 10**9)
    assert period_root_hi**2 > 3
    z_lower = F(3,2)-3*period_root_hi/(2*F(31415926535, 10**10))
    assert 0 < z_lower < 1
    decay_upper = sum((-z_lower)**j/factorial(j) for j in range(11))
    period_upper = DUAL_BOUND*F(8,25)*decay_upper
    sine_arg_lower = F(9,25)/F(355,113)
    decay_lower = sum((-F(1,2))**j/factorial(j) for j in range(12))
    period_lower = F(95,100)**2*2*decay_lower*(sine_arg_lower-sine_arg_lower**3/6)
    assert (1+period_upper)/2 < F(".561776")
    assert (1+period_lower)/2 > F(".562589")
    print("One complete period, known phase: ordinary < .561776; switch > .562589")


if __name__ == "__main__":
    audit_sphere_rule()
    certify_dual()
    report()
