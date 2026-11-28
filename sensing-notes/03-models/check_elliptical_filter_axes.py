"""Exact rational certificate for two sign-scrambled elliptical diattenuators.

Run with Python 3, using only the standard library. The four slots are ordered
as first input/output and second input/output. The third basis state is vacuum.
All operators below are real in the virtual-spin convention of the note.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial


class Matrix(dict):
    """Sparse rational matrix. Keys are (row, column) index pairs."""

    def __init__(self, rows, cols, values):
        super().__init__((ij, x) for ij, x in values.items() if x)
        self.rows, self.cols = rows, cols

    def __add__(self, other):
        assert (self.rows, self.cols) == (other.rows, other.cols)
        values = defaultdict(int, self)
        for ij, x in other.items():
            values[ij] += x
        return Matrix(self.rows, self.cols, values)

    def __sub__(self, other):
        return self + (-1) * other

    def __rmul__(self, factor):
        return Matrix(self.rows, self.cols, {ij: factor*x for ij, x in self.items()})

    def __matmul__(self, other):
        assert self.cols == other.rows
        by_row = defaultdict(list)
        for (r, c), x in other.items():
            by_row[r].append((c, x))
        values = defaultdict(int)
        for (i, j), x in self.items():
            for k, y in by_row[j]:
                values[i, k] += x*y
        return Matrix(self.rows, other.cols, values)

    def transpose(self):
        return Matrix(self.cols, self.rows, {(j, i): x for (i, j), x in self.items()})

    def kron(self, other):
        return Matrix(self.rows*other.rows, self.cols*other.cols,
                      {(i*other.rows+k, j*other.cols+l): x*y
                       for (i, j), x in self.items() for (k, l), y in other.items()})

    def trace_last(self, d):
        assert self.rows == self.cols and self.rows % d == 0
        values = defaultdict(int)
        for (i, j), x in self.items():
            if i % d == j % d:
                values[i//d, j//d] += x
        return Matrix(self.rows//d, self.cols//d, values)


def eye(n):
    return Matrix(n, n, {(i, i): 1 for i in range(n)})


def flat(digits, base):
    result = 0
    for digit in digits:
        result = base*result + digit
    return result


def permute(perm):
    n = len(perm)
    return Matrix(2**n, 2**n, {
        (flat([i[k] for k in perm], 2), flat(i, 2)): 1
        for i in product(range(2), repeat=n)})


def symmetric(n):
    total = Matrix(2**n, 2**n, {})
    for perm in permutations(range(n)):
        total += permute(perm)
    return F(1, factorial(n))*total


def embed(n):
    return Matrix(3**n, 2**n, {(flat(i, 3), flat(i, 2)): 1
                                for i in product(range(2), repeat=n)})


def carry(isometry, op):
    return isometry @ op @ isometry.transpose()


def visibility_fisher(a, b, t, v):
    scalar = a**4 + b**4*(1-t)
    dark, bright = b**4*t, 2*a*a*b*b
    hi, lo = (1+v)/2, (1-v)/2
    return b**8*(1/scalar + hi**2/(hi*dark+lo*bright)
                 + lo**2/(lo*dark+hi*bright))


def verify(a, b, t, v, gauge=None):
    assert 0 < b <= min(a, 1-a) and 0 < t < 1
    u = a*a+b*b
    w = min(F(1), 4*a/(1+a)) if gauge is None else gauge
    gamma = max(F(9, 16), 1/(1+a)**2)
    k = 2*b**4/3

    trip = symmetric(2)
    pair = trip.kron(trip)
    odd = F(1, 2)*pair @ (eye(16)-permute([2, 3, 0, 1]))
    spin2 = symmetric(4)
    sing = pair-odd-spin2
    high = symmetric(3)
    low = trip.kron(eye(2))-high
    first_singlet = eye(8)-low-high
    t3 = F(3, 16)*high + F(3, 8)*low + F(1, 4)*first_singlet
    inverse = F(16, 3)*high + F(8, 3)*low + 4*first_singlet
    assert t3 @ inverse == eye(8)
    assert t3.trace_last(2) == F(1, 2)*eye(4)
    assert sing.trace_last(2) == F(1, 2)*low
    assert odd.trace_last(2) == F(1, 4)*high+low
    assert spin2.trace_last(2) == F(5, 4)*high
    correction = F(9, 32)*inverse.kron(eye(2)) @ odd-odd
    assert correction.transpose() @ correction == F(1, 8)*odd
    assert not (pair @ correction)
    assert trip.kron(eye(4)-trip) @ correction == correction
    assert not (odd @ correction)
    assert odd @ inverse.kron(eye(2)) @ odd == F(32, 9)*odd

    e2, e3, e4 = embed(2), embed(3), embed(4)
    lift = e2 + Matrix(9, 4, {(8, 1): 1/(2*a), (8, 2): -1/(2*a)})
    R = e2.kron(lift) @ (odd+w*correction) @ e4.transpose()
    P0, P, P2 = [carry(e4, p) for p in (sing, odd, spin2)]
    Tr = carry(e2, trip)
    U = R-P
    assert not (U-U.transpose()).trace_last(3)
    assert U.transpose() @ U == (w**2*(1+2*a*a)/(16*a*a))*P
    vv = Matrix(3, 3, {(2, 2): 1})
    signal = eye(3)-vv
    high3, low3 = carry(e3, high), carry(e3, low)
    vac3 = Tr.kron(vv)
    assert high3+low3+vac3 == Tr.kron(eye(3))
    rr = R @ R.transpose()
    e_high, e_low, e_vac = (1+w/2)**2/4, (1-w/4)**2, w*w/(16*a*a)
    assert rr.trace_last(3) == e_high*high3 + e_low*low3 + e_vac*vac3
    if gauge is None:
        assert max(e_high, e_low, e_vac) == gamma
    gamma_w = max(e_high, e_low, e_vac)
    assert Tr.trace_last(3) == F(3, 2)*signal

    h = Matrix(9, 1, {(1, 0): a, (3, 0): -a, (8, 0): 1})
    loss = Matrix(9, 9, {(2, 2): 1, (5, 5): 1})
    hh = h @ h.transpose()
    bright_support = Tr.kron(hh)
    assert U @ U.transpose() == (w*w/(16*a*a))*bright_support
    H = hh+(1-u)*loss
    Hplus = (1/(1+2*a*a)**2)*hh + (1/(1-u))*loss
    J = H.kron(H)+(2*b*b/3)*(Tr.kron(H)+H.kron(Tr))
    Jplus = Hplus.kron(Hplus)+(3/(2*b*b))*(Tr.kron(Hplus)+Hplus.kron(Tr))
    for weight, sector in [(2*k*(1-t), P0), (k*t, P), (k*(4-t)/5, P2)]:
        J += weight*sector
        Jplus += (1/weight)*sector
    assert J @ Jplus @ J == J and Jplus @ J @ Jplus == Jplus

    tangent = k*(-2*P0+P-F(1, 5)*P2)
    J0 = J-t*tangent
    assert J0 @ bright_support == (2*b*b/3)*(1+2*a*a)*bright_support
    assert not tangent.trace_last(3)
    Q = F(1, 2)*(tangent+k*(U-U.transpose()))
    assert Q+Q.transpose() == tangent and not Q.trace_last(3)
    assert Q @ Jplus @ J == Q
    c0, c2, c1 = 2*k/(1-t), k/(5*(4-t)), w*w*b**6/(24*a*a)
    cost = 4*Q @ Jplus @ Q.transpose()
    assert cost == (k/t)*rr+c0*P0+c2*P2+c1*P
    partial = cost.trace_last(3)
    ch = (k/t)*e_high + 5*c2/4+c1/4
    cl = (k/t)*e_low + c0/2+c1
    cv = (k/t)*e_vac
    assert partial == ch*high3+cl*low3+cv*vac3
    lam = (k/t)*gamma_w+c0/2+c1
    assert max(ch, cl, cv) <= lam
    upper = F(3, 2)*lam
    assert upper == b**4*(gamma_w/t+1/(1-t)+w*w*b*b/(16*a*a))
    assert F(3, 2)*k*t*gamma == b**4*t*gamma
    fsw = b**4/t+b**8/(a**4+b**4*(1-t))
    assert visibility_fisher(a, b, t, F(1)) == fsw
    fv = visibility_fisher(a, b, t, v)
    joint_exposures = (F(2, 3)*Tr).kron(eye(3)) + (H+(2*b*b/3)*Tr).kron(signal)
    scaled_exposures = F(2, 3)*((1+b*b)*(high3+low3)+vac3)
    assert joint_exposures-scaled_exposures == H.kron(signal)
    dose_upper = F(3, 2)*max(ch/(1+b*b), cl/(1+b*b), cv)/(1-u)
    true_upper = F(3, 2)*max(ch, cl, cv)
    gamma_d = max(e_high/(1+b*b), e_low/(1+b*b), e_vac)
    print(f"a={a} b={b} t={t} V={v}: Fsw={float(fsw):.10g}, "
          f"Forder<={float(upper):.10g}, ratio>={float(fsw/upper):.7f}, "
          f"visible ratio>={float(fv/upper):.7f}, "
          f"one-sided dose yield ratio>={float(1/((1+u)*gamma_d)):.7f}")
    if gauge is not None:
        print(f"  w={w} sharpened ordinary FI upper={float(true_upper):.10g}, "
              f"ideal pair ratio>={float(fsw/true_upper):.7f}, "
              f"visible pair ratio>={float(fv/true_upper):.7f}, "
              f"ordinary FI/damage<={float(dose_upper):.10g}, "
              f"ideal FI/damage ratio>={float(fsw/((1-u*u)*dose_upper)):.7f}, "
              f"visible FI/damage ratio>={float(fv/((1-u*u)*dose_upper)):.7f}")
    return fsw, upper


if __name__ == "__main__":
    verify(F(1, 2), F(9, 20), F(1, 8), F(49, 50))
    fs, fo = verify(F(1, 2), F(1, 2), F(1, 4), F(19, 20))
    verify(F(1, 4), F(1, 5), F(1, 8), F(49, 50))
    verify(F(7, 10), F(1, 5), F(1, 12), F(1))
    assert fs == F(2, 7) and fo == F(175, 768)
    verify(F(1, 2), F(9, 20), F(1, 8), F(49, 50), F(19, 16))
    verify(F(1, 2), F(1, 2), F(1, 4), F(19, 20), F(16, 11))
    power = 1-F(63, 64)**147
    dose_sw = 48*power
    dose_ord = F(640, 9)*power
    assert power > F(9, 10) and dose_ord/dose_sw == F(40, 27)
    print(f"147-shot decision: power={float(power):.10f}, "
          f"switch damage={float(dose_sw):.8f}, "
          f"minimum ordered damage>={float(dose_ord):.8f}")
