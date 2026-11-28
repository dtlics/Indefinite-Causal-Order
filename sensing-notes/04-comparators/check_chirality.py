"""Independent matrix checks for a chiral three-transition loop and a spin trimer."""
from cmath import exp
from math import cos, pi, sin, sqrt


def identity(n):
    return [[complex(i == j) for j in range(n)] for i in range(n)]


def adj(a):
    return [[x.conjugate() for x in col] for col in zip(*a)]


def mul(a, *others):
    for b in others:
        a = [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]
    return a


def add(a, b, ca=1, cb=1):
    return [[ca*x+cb*y for x,y in zip(ra,rb)] for ra,rb in zip(a,b)]


def pulse(i, j, t, phase=0):
    a = identity(3)
    a[i][i] = a[j][j] = cos(t)
    a[i][j], a[j][i] = -1j*sin(t)*exp(1j*phase), -1j*sin(t)*exp(-1j*phase)
    return a


def visibility(a,b):
    c = mul(adj(a),adj(b),a,b)
    return sum(c[i][i] for i in range(len(c)))/len(c)


def bright_pulse(c1, c2, t):
    b = [c1, c2, 0]
    h = [[b[i]*int(j == 2)+int(i == 2)*b[j].conjugate()
          for j in range(3)] for i in range(3)]
    return add(add(identity(3),mul(h,h),1,cos(t)-1),h,1,-1j*sin(t))


def swap(p, q):
    out = [[0 for _ in range(8)] for _ in range(8)]
    for x in range(8):
        bits = list(f"{x:03b}")
        bits[p], bits[q] = bits[q], bits[p]
        out[int("".join(bits),2)][x] = 1
    return out


def max_error(a, b):
    return max(abs(x-y) for ra,rb in zip(a,b) for x,y in zip(ra,rb))


if __name__ == "__main__":
    toler = 2e-14
    # Same physical A and B gates for both receiver designs.
    b = mul(pulse(1,2,pi/2),pulse(0,2,pi/4))
    g = identity(3)
    g[1][1] = 1j
    order_blocks = {}
    for handedness in (1,-1):
        a = pulse(0,1,handedness*3*pi/4)
        order_blocks[handedness] = mul(a,b,adj(a),adj(b))
        v = visibility(a,b)
        assert abs(v.imag + handedness*(1+sqrt(2))/6) < toler
        p1 = abs(mul(a,g,b)[0][0])**2
        assert abs(p1 - (1+handedness)/2) < toler
        ordinary = mul(a,g,b)
        # For an energy-diagonal sample, level 3 is tagged before the pulse pair.
        hit = abs(ordinary[0 if handedness == 1 else 1][0])**2
        hit += abs(ordinary[1 if handedness == 1 else 0][2])**2
        hit += .5*abs(ordinary[2][1])**2
        assert abs(hit/3-5/6) < toler
        print(f"hand {handedness:+d}, switch Im(V)={v.imag:+.9f}, ordinary P(level 1)={p1:.9f}")
    difference = add(order_blocks[1],order_blocks[-1],1,-1)
    gauge_free_success = .5+sum(abs(difference[i][i]) for i in range(3))/12
    assert abs(gauge_free_success-(.5+(1+sqrt(2))/12)) < toler
    print(f"Mixed molecule with one clean qubit: joint gauge-averaged switch success {gauge_free_success:.9f}, ordinary success {5/6:.9f}.")
    # Reciprocal transition probabilities of a simultaneous two-edge pulse.
    marks = 0
    for t in (.2,.91,2.2):
        for v in (.12,.63,1.3):
            for phase in (0.,.82,1.54,2.77):
                b = bright_pulse(cos(v),exp(1j*phase)*sin(v),t)
                for angle in (.17,1.39,2.08):
                    p = visibility(pulse(0,1,angle),b)
                    q = visibility(pulse(0,1,-angle),b)
                    assert abs(p-q) < toler and abs(p.imag) < toler
                    marks += 1
    print(f"Simultaneous drives give hand-independent real visibility in {marks} checks.")
    # Trimer half-exchange comparator as an operator identity on eight dimensions.
    a, b, c = swap(0,1), swap(1,2), swap(0,2)
    u = add(identity(8),a,1/sqrt(2),-1j/sqrt(2))
    ord_effect = mul(adj(u),add(b,c,.5,-.5),u)
    switch_effect = add(mul(a,b),mul(b,a),.5j,-.5j)
    assert max_error(ord_effect,switch_effect) < toler
    print("Trimer ordinary and switch binary observables coincide up to an output sign.")
