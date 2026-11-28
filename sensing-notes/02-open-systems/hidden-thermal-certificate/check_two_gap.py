"""Certify two fixed-gap, concealed-axis bosonic thermometry with unknown coupling.

Run from any directory with Python 3.8+, verify_dephased.py and
two_gap_witnesses.json alongside. Linear algebra and transcendentals are
enclosed with exact rational arithmetic. No third-party packages.
"""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor
from pathlib import Path
import json
from verify_dephased import add, eye, inv, kron, mm, model, pos, scale, trans, trlast


class Box:
    """Interval with rational endpoints."""
    def __init__(self, low, high=None):
        if isinstance(low, Box):
            self.lo, self.hi = low.lo, low.hi
        else:
            self.lo = F(low)
            self.hi = self.lo if high is None else F(high)
        assert self.lo <= self.hi

    def __add__(self, other):
        b = Box(other)
        return Box(self.lo + b.lo, self.hi + b.hi)
    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-Box(other))

    def __rsub__(self, other):
        return Box(other) + (-self)

    def __mul__(self, other):
        b = Box(other)
        ends = [x*y for x in (self.lo,self.hi) for y in (b.lo,b.hi)]
        return Box(min(ends),max(ends))
    __rmul__ = __mul__

    def __truediv__(self, other):
        b = Box(other)
        assert b.lo > 0 or b.hi < 0
        return self * Box(1/b.hi,1/b.lo)

    def __rtruediv__(self, other):
        return Box(other)/self


def atanh_bounds(x):
    assert 0 < x < 1
    terms = 320
    grid = 10**15
    term = Box(x)
    value = Box(0)
    for k in range(terms):
        value = value + term/(2*k+1)
        following = term*(x*x)
        term = Box(F(floor(grid*following.lo),grid),F(ceil(grid*following.hi),grid))
    tail = term.hi/((2*terms+1)*(1-x*x))
    den = 10**11
    return Box(F(floor(den*value.lo),den), F(ceil(den*(value.hi+tail)),den))


def decode(entries, size, skew=False):
    a = scale(eye(size),0)
    for i,j,v in entries:
        a[i][j] = F(v,10**12)
        a[j][i] = -a[i][j] if skew else a[i][j]
    return a


def setting(q,u):
    """q=sqrt(1-g), u=tanh(Delta/2kT), and L=-log(1-g)."""
    a, r = q*q, u*u
    g, b = 1-a, F(3,20)*q
    h = atanh_bounds(u)*((1-r)/u)
    L = 4*atanh_bounds((1-q)/(1+q))
    return a, r, g, b, h, L


def ordinary_upper(q,u,witness,common,bound,external):
    a,r,g,b,h,L = setting(q,u)
    # The optional external unital contact has longitudinal survival ext
    # and transverse survival external=sqrt(ext). H is the squared net
    # Bloch displacement after this contact.
    ext = external**2
    G, B, H = 1-ext*a, external*b, ext**2*g*g*r
    j, derivative = model(G,B,H/G**2)
    d_H = scale(derivative,1/G**2)
    d_r = scale(d_H,ext**2*g*g)
    pos(j)
    ji = inv(j)
    # J is quadratic in (g,b) at fixed r. Symmetric difference with unit
    # step therefore gives its exact derivative along (a,-b/2).
    plus,_ = model(G+ext*a,B-B/2,F(0))
    minus,_ = model(G-ext*a,B+B/2,F(0))
    d_L = add(scale(add(plus,scale(minus,-1)),F(1,2)),scale(d_H,2*ext**2*g*a*r))
    cL, cr = L*(h-common), -2*r*h
    skew = decode(witness["A"],16,skew=True)
    skew = add(skew,scale(kron(trlast(skew),eye(2)),F(-1,2)))
    assert trlast(skew) == scale(eye(8),0)
    y = decode(witness["Y"],4)
    pos(add(scale(eye(2),bound),scale(trlast(y),-1)))
    for x,z in product((cL.lo,cL.hi),(cr.lo,cr.hi)):
        d = add(scale(d_L,x),scale(d_r,z))
        marginal = trlast(d)
        prev = scale(trlast(marginal),F(1,2))
        assert marginal == kron(prev,eye(2))
        assert trlast(prev) == scale(eye(2),0)
        Q = add(scale(d,F(1,2)),skew)
        assert add(Q,trans(Q)) == d
        quadratic = scale(mm(mm(Q,ji),trans(Q)),4)
        pos(add(kron(y,eye(2)),scale(trlast(quadratic),-1)))
    # For fixed Y and skew, the Schur-form feasibility test is affine in
    # (x,z), so checking the four vertices certifies the whole rectangle.
    return bound


def switch_fisher(q,u,vis,external):
    a,r,g,b,h,L = setting(q,u)
    ext = external**2
    G, B, H = 1-ext*a, external*b, ext**2*g*g*r
    d = ext**2*g*g/8
    p = G*(1-B)/2-(G**2+H)/8
    s = (3-2*B*B-(ext*a)**2)/4
    p_L = ext*a*((1-B)/2-G/4)+G*B/4-ext**2*g*a*r/4
    s_L = ((ext*a)**2+B*B)/2
    # Coordinates are log microscopic coupling, log temperature, and b0.
    dp = [L*p_L, h*(L*p_L+2*r*d), -G*q*external/2]
    ds = [L*s_L, h*L*s_L, -B*q*external]
    pv = vis*p+(1-vis)*s/2
    dv = [vis*x+(1-vis)*y/2 for x,y in zip(dp,ds)]
    v = [[-x for x in ds], dv, [x-y for x,y in zip(ds,dv)]]
    return [[sum(row[i]*row[j]/prob for prob,row in zip((1-s,pv,s-pv),v))
             for j in range(3)] for i in range(3)]


def compare(settings,vis,external):
    weights = (F(2,5),F(3,5))
    parts = [switch_fisher(q,u,vis,external) for q,u in settings]
    m = [[sum(w*p[i][j] for w,p in zip(weights,parts))
          for j in range(3)] for i in range(3)]
    f = m[1][1] - m[0][1]*m[0][1]/m[0][0]
    det = m[0][0]*m[2][2] - m[0][2]*m[0][2]
    assert det.lo>0
    cost = (m[0][1]*m[0][1]*m[2][2] - 2*m[0][1]*m[1][2]*m[0][2]
            + m[1][2]*m[1][2]*m[0][0])/det
    both = m[1][1]-cost
    print(f"V={float(vis):g}: FI_logT, unknown coupling [{float(f.lo):.10f}, {float(f.hi):.10f}]")
    print(f"            unknown coupling and dephasing [{float(both.lo):.10f}, {float(both.hi):.10f}]")
    return f,both


if __name__ == "__main__":
    witnesses = json.loads(Path(__file__).with_name("two_gap_witnesses.json").read_text())
    designs = (
        ("nominal",((F(47,50)**3,F(8,25)),(F(47,50),F(24,25))),
         F(257,400),F(6351,10**6),F(1)),
        ("commensurate",((F(497,500)**31,F(1,3)),(F(497,500)**11,F(31,33))),
         F(1313,2000),F(5582,10**6),F(1)),
        ("external",((F(47,50)**3,F(8,25)),(F(47,50),F(24,25))),
         F(257,400),F(5909,10**6),F(99,100)))
    for name,settings,common,bound,external in designs:
        U = max(ordinary_upper(q,u,w,common,bound,external) for (q,u),w in zip(settings,witnesses[name]))
        print(f"{name}: adaptive ordered gap selection and coherent memory <= {U}")
        for vis in (F(1),F(999,1000),F(99,100),F(19,20),F(9,10)):
            known_b, both = compare(settings,vis,external)
            print(f"            switch/ordered lower ratio with both unknown: {float(both.lo/U):.7f}")
            if vis>=F(999,1000) or (name!="external" and vis>=F(19,20)):
                assert both.lo>U
