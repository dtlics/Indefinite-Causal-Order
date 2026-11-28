"""Common-phase pump distinguishability and bounds on the trilinear evolution."""

from math import acosh, atan2, ceil, comb, cos, cosh, exp, expm1, log, log1p, sin, sinh, sqrt


def pump_distance_bounds(total, separation, fraction=0.5, terms=60):
    # Sum the binomial series for sqrt(1-x) after averaging over total number.
    change = 4*fraction*(1-fraction)*sin(separation)**2
    log_overlap_sq = log1p(-change)
    vacuum = exp(-total)
    distance, remainder, coefficient = 1-vacuum, 1, 0.5
    for k in range(1, terms+1):
        moment = exp(total*expm1(k*log_overlap_sq))
        distance -= coefficient*(moment-vacuum)
        remainder -= coefficient
        coefficient *= (2*k-1)/(2*k+2)
    tail = remainder*(exp(total*expm1((terms+1)*log_overlap_sq))-vacuum)
    return distance-tail, distance


def duhamel(gain, bath, separation, steps, first_only=False):
    r = acosh(sqrt(gain))
    mu = bath+1
    dt = r/steps
    angle_factor = 4*sinh(r)*cosh(r)*sin(separation/2)**2
    def path(t, second):
        if not second:
            return sinh(t)**2
        return sinh(r-t)**2+angle_factor*sinh(t)*cosh(t)
    j = 0
    integral_h = 0
    ordered = 0
    for second in ((False,) if first_only else (False, True)):
        prior = path(0, second)
        for i in range(1, steps+1):
            point = path(i*dt, second)
            # Each segment x(t) is convex, so both positive integrands are bounded.
            x = max(prior, point)
            prior = point
            h = sqrt(x*(1+2*x))
            opacity = (sqrt(1+x)+sqrt(x))**2
            ordered += dt*opacity*(integral_h+0.5*dt*h)
            integral_h += dt*h
            j += dt*sqrt(mu*(2*bath+1)*x+2*mu**2*x**2)
    second_order = j*j/2 + sqrt(3)*(2*bath**2+6*bath+4)*ordered/2
    return j, second_order


def main():
    eps = 0.001
    d = 0.9
    floor = -log1p(-d*d)/sin(eps)**2
    lo, hi = floor, floor+10
    for _ in range(60):
        mid = (lo+hi)/2
        lower, upper = pump_distance_bounds(mid, eps)
        if lower > d:
            hi = mid
        elif upper < d:
            lo = mid
        else:
            break
    print(f"Jensen necessary total {floor:.6f}; exact Helstrom threshold {lo:.5f}..{hi:.5f}")
    assert pump_distance_bounds(floor-0.001, eps)[1] < d
    assert pump_distance_bounds(floor+1, eps)[0] > d
    assert pump_distance_bounds(floor, eps, 0.4)[1] < pump_distance_bounds(floor, eps)[0]
    dark = -log(2*(1-0.95))/sin(eps)**2
    print(f"Ordinary one-port nulling total {dark:.6f}")
    # Independently sum the total-photon Poisson sectors for two smaller examples.
    for m, angle in ((3, .21), (12, .31)):
        expected, term = 0, exp(-m)
        for n in range(100):
            expected += term*sqrt(max(0, 1-cos(angle)**(2*n)))
            term *= m/(n+1)
        lower, upper = pump_distance_bounds(m, angle, terms=2000)
        assert lower-3e-14 <= expected <= upper+3e-14
    j, c = duhamel(2, 1000, eps, 131072)
    print(f"Upper rectangle sums J={j:.8f}, C={c:.6f}")
    assert 1415.39 < j < 1415.41
    for tolerance in (.1, .05, .01):
        print(f"error {tolerance:.2f}: full state P>={ceil((j/tolerance)**2):,}, "
              f"traced pumps P>={ceil(min((j/tolerance)**2,c/tolerance)):,} per pump")
    j1,c1 = duhamel(2, 1000, eps, 131072, first_only=True)
    # Success of the sign-adjusted order Y readout, with the omitted geometric tail positive.
    u_re, u_im = 1+2*sin(eps/2)**2, sin(eps)
    gamma = 2*atan2(u_im, u_re)
    q = 1/(1001*(u_re*u_re+u_im*u_im))
    d_tag = sum(q*(1-q)**(k-1)*abs(sin(k*gamma)) for k in range(1, 40001))
    pump = 1e9
    p = (1+d_tag)/2-c/pump
    seven = sum(comb(7,k)*p**k*(1-p)**(7-k) for k in range(4,8))
    fid = 1/(1+1001*expm1(0.5*log1p(8*sin(eps)**2)))
    def ordinary_bound(t):
        return (1+sqrt(1-fid**(2*t)))/2+t*c1/pump
    first = next(t for t in range(1,300) if ordinary_bound(t) >= .95)
    assert seven > .95
    print(f"First-contact J={j1:.6f}, C={c1:.6f}; at P=1e9, 7-switch success>={seven:.9f}, "
          f"chronological packets>={first} (preceding upper {ordinary_bound(first-1):.9f})")


if __name__ == "__main__":
    main()
