"""Conservative fixed-deadline success with destructive loss and faulty route flags."""

from fractions import Fraction as F
from math import cos, factorial, isqrt, sin, sqrt


SCALE = 10**15


def mark_bounds(amplitude):
    # q=(1-J0(2A))/2. Alternating tail decreases after the first two terms.
    term = total = F(1)
    for j in range(1, 22):
        term *= -amplitude**2/(j*j)
        total += term
    next_term = -term*amplitude**2/(22*22)
    assert next_term > 0 and amplitude**2 < 4
    return (1-total-next_term)/2, (1-total)/2


def grover_probability(M, t):
    v0, v1 = F(1), 3-F(4, M)
    for _ in range(t):
        v0, v1 = v1, 2*(1-F(2, M))*v1-v0
    return v0*v0/M


def lower_grid(p):
    return p.numerator*SCALE//p.denominator


def deadline(M, t, N, loss, flip, qlo, qhi):
    """Drop all success credit from a run with any false Grover-stage flag."""
    eta = 1-loss
    # A,B are correctly advanced and correctly idle. C,D mark the incorrect counterparts.
    A, B = eta*qlo*(1-flip), eta*(1-qhi)*(1-flip)
    C, D = eta*(1-qhi)*flip, eta*qlo*flip
    a, b = A+C, B+D
    ahi, bhi = eta*qhi*(1-flip)+eta*(1-qlo)*flip, eta*(1-qlo)*(1-flip)+eta*qhi*flip
    p = grover_probability(M, t)
    verified_lo = p*(A/ahi)**2
    verified_hi = p*(eta*qhi*(1-flip)/a)**2
    # State ordering: t clean counts, t contaminated counts, two verification
    # stages each for eventual verified/failed trials, and the success outcome.
    yes1, yes2, no1, no2, done = range(2*t, 2*t+5)
    rows = [[] for _ in range(done+1)]
    def edge(start, end, prob):
        rows[start].append((end, lower_grid(prob)))
    for i in range(t):
        for pos in (i, i+t):
            edge(pos, 0, loss)
        edge(i, i, B)
        edge(i, i+t, D)
        edge(i+t, i+t, b)
        if i+1 < t:
            edge(i, i+1, A)
            edge(i, i+t+1, C)
            edge(i+t, i+t+1, a)
        else:
            edge(i, yes1, A*verified_lo)
            edge(i, no1, A*(1-verified_hi)+C)
            edge(i+t, no1, a)
    for start, end in ((yes1, yes2), (yes2, done), (no1, no2), (no2, 0)):
        edge(start, start, 1-ahi)
        edge(start, end, a)
    edge(done, done, F(1))
    assert all(sum(w for _, w in row)<=SCALE for row in rows)
    assert 0 < a < 1 and 0 < b <= bhi < 1
    state = [0]*len(rows)
    state[0] = SCALE
    for _ in range(N):
        nxt = [0]*len(rows)
        for mass, succ in zip(state, rows):
            for dest, w in succ:
                nxt[dest] += mass*w//SCALE
        state = nxt
    return F(state[done], SCALE)


def asymptotic_coefficient(t, loss, flip, qlo, qhi):
    eta = 1-loss
    A = eta*qlo*(1-flip)
    B = eta*(1-qhi)*(1-flip)
    alo = A+eta*(1-qhi)*flip
    ahi = eta*qhi*(1-flip)+eta*(1-qlo)*flip
    rlo, rhi = alo/(alo+loss), ahi/(ahi+loss)
    mean_hi = (1-rlo**t)/loss + 2*rhi**t/alo
    good_lo = (A/(1-B))**t*(A/ahi)**2
    # ln(20)<3; report an upper bound on the limiting packet coefficient.
    assert sum(F(3)**n / factorial(n) for n in range(11)) > 20
    return 3*mean_hi/(good_lo*(2*t+1)**2)


def fixed_order_floor(M, factor):
    """Lower rounding of difference of square roots is sufficient for the packet ceiling."""
    a = isqrt((M-1)*SCALE**2//M)
    b = isqrt(SCALE**2//20)+1
    v = F(M*(a-b)**2, factor*SCALE**2)
    return -(-v.numerator//v.denominator)


def test():
    # Scalar optical exit instrument: test the averaged action on every address block.
    for h, phase in ((0.43, 0.21), (0.5, 0.14)):
        fringe = 2*sqrt(h*(1-h))*cos(phase)
        u = 0.62
        for port in (-1, 1):
            for s in (-1, 1):
                for r in (-1, 1):
                    def amp(drive, sign):
                        pulse = complex(cos(drive), sign*sin(drive))
                        twist = complex(cos(phase), sin(phase))
                        return (sqrt(h)*pulse + port*twist*sqrt(1-h)*pulse.conjugate())/sqrt(2)
                    actual = sum(amp(v, s)*amp(v, r).conjugate() for v in (-u,u))/2
                    expected = (cos(u)**2*(1+port*fringe)+sin(u)**2*s*r*(1-port*fringe))/2
                    assert abs(actual-expected) < 1e-13
    qlo, qhi = mark_bounds(F(8, 5))
    assert F(66009, 10**5) < qlo < qhi < F(2, 3)
    for M, t, N, loss, flip in ((256,9,64,F(1,20),F(1,200)),
                                (1024,13,194,F(1,20),F(1,200)),
                                (4096,15,780,F(1,20),F(1,100)),
                                (4096,10,1153,F(1,10),F(0))):
        p = deadline(M,t,N,loss,flip,qlo,qhi)
        assert p > F(95,100)
        print(f"{M} locations, cap {N}, loss {float(loss):.3f}, flag flip {float(flip):.3f}, "
              f"success >= {float(p):.9f}, ordinary >= {fixed_order_floor(M,2)} serial, "
              f"{fixed_order_floor(M,3)} interleaved")
    bound = asymptotic_coefficient(19, F(1,20), F(1,200), qlo, qhi)
    assert bound < F(158,1000)
    print(f"95% asymptotic coefficient <= {float(bound):.8f} for t=19, loss=.05, flag flip=.005")


if __name__ == "__main__":
    test()
