"""Finite signed capture windows on a rotating Gaussian OU field. Standard library."""

from cmath import exp as cexp
from math import copysign, cos, erfc, exp, expm1, log, log1p, pi, sin, sinh, sqrt


HALF_WIDTH = 0.05  # All times in units of the center-to-center capture lag.
V_TARGET = 2 * log(2)


def moments(rate, k, lag=1.0, half_periods=1):
    """Window variance, covariance and their rate derivatives at fixed gain/power."""
    h = HALF_WIDTH / half_periods
    z = complex(-rate, pi * half_periods)
    e = cexp(z * h)
    q = e - 1
    within = 2 * ((q - z * h) / z**2).real
    dwithin = -2 * (h*q/z**2 - 2*(q-z*h)/z**3).real

    def cross(t):
        value = cexp(z * (t-h)) * (q/z)**2
        derivative = -value * (t-h + 2*h*e/q - 2/z)
        return value.real, derivative.real

    adjacent, dadjacent = cross(h)
    var = (1+k*k)*within + 2*k*adjacent
    dvar = (1+k*k)*dwithin + 2*k*dadjacent
    cross0, dx0 = cross(lag)
    left, dleft = cross(lag-h)
    right, dright = cross(lag+h)
    return (var, (1+k*k)*cross0 + k*(left+right),
            dvar, (1+k*k)*dx0 + k*(dleft+dright))


def root(function, low, high):
    at_low = function(low)
    assert at_low * function(high) <= 0
    for _ in range(55):
        middle = (low+high)/2
        if at_low * function(middle) <= 0:
            high = middle
        else:
            low, at_low = middle, function(middle)
    return (low+high)/2


def correlation(rate, k, half_periods=1):
    var, cov, _, _ = moments(rate, k, half_periods=half_periods)
    return cov/var


def local_filter(half_periods=1):
    def cancelling_weight(rate):
        return root(lambda k: moments(rate, k, half_periods=half_periods)[2], -0.45, 0)
    rate = root(lambda r: correlation(r, cancelling_weight(r), half_periods)+0.5, 0.4, 1.0)
    return rate, cancelling_weight(rate)


def finite_filter():
    def rates(k):
        return [root(lambda r: correlation(r, k)+desired, 0.15, 1.8)
                for desired in [0.75, 0.25]]

    def diff(k):
        lo, hi = rates(k)
        return moments(lo, k)[0] - moments(hi, k)[0]

    k = root(diff, -0.45, 0)
    return k, *rates(k)


def smooth_moments(rate, k, intervals=100):
    """A sin-squared envelope on each lobe; explicit disjoint integrals."""
    h = HALF_WIDTH
    z, lobe_frequency = complex(-rate, pi), 2*pi/h
    e = cexp(z*h)
    moment, derivative = 0j, 0j
    for index, coefficient in [(-1, -0.25), (0, 0.5), (1, -0.25)]:
        pole = z + 1j*index*lobe_frequency
        moment += coefficient * (e-1)/pole
        derivative += coefficient * ((e-1)/pole**2 - h*e/pole)
    def cross(t):
        shift = cexp(z*(t-h))
        return (shift*moment**2).real, (shift*moment*(2*derivative-(t-h)*moment)).real

    var, dvar = 0.0, 0.0
    for i in range(intervals+1):
        t = h*i/intervals
        autocorrelation = ((h-t)*(1+cos(lobe_frequency*t)/2)
                           + 1.5*sin(lobe_frequency*t)/lobe_frequency)/4
        simpson = 1 if i in (0, intervals) else (4 if i % 2 else 2)
        term = 2*autocorrelation*exp(-rate*t)*cos(pi*t)*simpson*h/(3*intervals)
        var += term
        dvar -= t*term
    adjacent, da = cross(h)
    mid, dm = cross(1)
    left, dl = cross(1-h)
    right, dr = cross(1+h)
    return ((1+k*k)*var+2*k*adjacent, (1+k*k)*mid+k*(left+right),
            (1+k*k)*dvar+2*k*da, (1+k*k)*dm+k*(dl+dr))


def smooth_local_filter(intervals):
    def weight(rate):
        dv = smooth_moments(rate, 0, intervals)[2]
        da = (smooth_moments(rate, 1, intervals)[2]-2*dv)/2
        return -dv/(da+copysign(sqrt(da*da-dv*dv), da))
    def target(rate):
        v, c, _, _ = smooth_moments(rate, weight(rate), intervals)
        return c/v + 0.5
    rate = root(target, 0.4, 1.0)
    k = weight(rate)
    v, c, dv, dc = smooth_moments(rate, k, intervals)
    assert abs(c/v+0.5) < 1e-12 and abs(dv/v) < 1e-12
    return rate, k, sqrt(V_TARGET/v), V_TARGET*dc/v


def cholesky_logdet(matrix):
    size = len(matrix)
    lower = [[0.0]*size for _ in range(size)]
    for i in range(size):
        for j in range(i+1):
            remaining = matrix[i][j] - sum(lower[i][k]*lower[j][k] for k in range(j))
            lower[i][j] = sqrt(remaining) if i == j else remaining/lower[j][j]
    return 2 * sum(log(lower[i][i]) for i in range(size))


def trajectory_distance(rate, k, n, relaxation_periods):
    """Pinsker upper bounds for stored scalar areas and for the whole OU path."""
    gap = relaxation_periods/rate
    period = 1 + 2*HALF_WIDTH + gap
    starts = [t for k_pair in range(n) for t in (period*k_pair, period*k_pair+1)]
    baseline = correlation(rate, k)
    var = moments(rate, k)[0]
    matrix = [[1.0 if i == j else moments(rate, k, abs(x-y))[1]/var
               for j, y in enumerate(starts)] for i, x in enumerate(starts)]
    kl = (n*log1p(-baseline**2)-cholesky_logdet(matrix))/2
    kl_path = -(n-1)*log1p(-exp(-2*relaxation_periods))
    assert 0 <= kl <= kl_path + 1e-12
    return sqrt(kl/2), sqrt(kl_path/2)


def midpoint_quadrature(rate, k, lag, intervals=200):
    width = 2 * HALF_WIDTH
    delta = width / intervals
    total = 0
    for i in range(intervals):
        for j in range(intervals):
            t = abs(lag + (i-j)*delta)
            weight = (1 if i < intervals//2 else k)*(1 if j < intervals//2 else k)
            total += weight * exp(-rate*t) * cos(pi*t)
    return total * delta**2


def main():
    local, k = local_filter()
    var, cov, dvar, dcov = moments(local, k)
    scale = V_TARGET/var
    assert abs(dvar) < 1e-12 and abs(cov/var + 0.5) < 1e-12
    for lag, expected in [(0, var), (1, cov)]:
        coarse = midpoint_quadrature(local, k, lag, 100)
        fine = midpoint_quadrature(local, k, lag, 200)
        assert abs((4*fine-coarse)/3-expected) < 2e-8*var
    for component, derivative in [(0, dvar), (1, dcov)]:
        step = 1e-4
        finite_difference = (moments(local+step,k)[component]-moments(local-step,k)[component])/(2*step)
        assert abs(finite_difference-derivative) < 1e-9*var
    slope = scale * dcov
    print(f"local r={local:.10f}, k={k:.10f}, area slope={slope:.10f}, gain={sqrt(scale):.7f}")
    print("Fisher for linewidth", *(round(x*slope**2, 9) for x in (0.1496012759, 0.13833, 0.10501)))
    narrow, narrow_weight = local_filter(9)
    vn, cn, dvn, dcn = moments(narrow, narrow_weight, half_periods=9)
    assert abs(dvn/vn) < 1e-12 and abs(cn/vn + 0.5) < 1e-12
    print(f"nine half-periods r={narrow:.10f}, weight={narrow_weight:.10f}, Q={9*pi/(2*narrow):.5f}, gain={sqrt(V_TARGET/vn):.6f}, slope={V_TARGET*dcn/vn:.8f}")
    r_box = root(lambda r: correlation(r,1)+0.5, 0.3, 1.0)
    v_box, _, dv_box, _ = moments(r_box,1)
    print(f"rectangular r={r_box:.8f}, calibrated v'={V_TARGET*dv_box/v_box:.8f}")
    smooth = smooth_local_filter(200)
    refined = smooth_local_filter(400)
    assert all(abs(a-b) < 1e-7 for a, b in zip(smooth, refined))
    print("sin-squared lobes: r=%.9f, k=%.9f, gain=%.7f, slope=%.9f" % refined)
    weight, lo, hi = finite_filter()
    var0 = moments(lo, weight)[0]
    assert abs(moments(hi, weight)[0] - var0) < 1e-12
    print(f"finite k={weight:.10f}, r_lo={lo:.10f}, r_hi={hi:.10f}, gain={sqrt(V_TARGET/var0):.7f}")
    ideal_gap = sinh(log(2)/2) * (88/256-sqrt(0.10501))/2
    wrapped_gap = ideal_gap - 2*pi/(2**11)
    clipped_gap = ideal_gap - 4*erfc(4/sqrt(2)) - 8*sqrt(V_TARGET)/(2**12-1)
    assert wrapped_gap > 0.000414 and clipped_gap > 0.000928
    print(f"finite remaining success gap: 11-bit wrapped >={wrapped_gap:.9f}, 12-bit clipped >={clipped_gap:.9f}")
    for relax in [4, 6]:
        observed, path = trajectory_distance(local, k, 100, relax)
        inflation = 1+2*exp(-2*relax)/(-expm1(-2*(local*(1+2*HALF_WIDTH)+relax)))
        print(f"N=100, guard {relax}/Gamma: TV_area<={observed:.8f}, TV_path<={path:.8f}, score variance factor<={inflation:.8f}")
    period = root(lambda t: moments(local, k, lag=t)[1], 5.3, 5.7)
    for lag in (period-1, period, period+1):
        assert abs(moments(local, k, lag=lag)[1]/var) < 1e-12
    assert abs(moments(local, k, lag=2*period)[1]/var) > 1e-4
    relaxation = local*(period-1-2*HALF_WIDTH)
    observed, _ = trajectory_distance(local, k, 100, relaxation)
    inflation = 1+2*exp(-2*(relaxation+local*period))/(-expm1(-2*local*period))
    print(f"N=100, phase-matched T/tau={period:.8f}, Gamma*G={relaxation:.8f}, TV_area<={observed:.8f}, score variance factor<={inflation:.8f}")


if __name__ == "__main__":
    main()
