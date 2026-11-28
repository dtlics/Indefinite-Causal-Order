"""Check general angles and finite discrimination for two stationary bandpass fields."""

from itertools import product
from math import cos, cosh, exp, log, pi, sin, sinh, sqrt, tanh

from check_spatial_echo_sign import binary_error, gaussian_average, multiply, rotation


def moving(dot):
    def observable(a, b, c, d):
        n, m = (0, 1), (sqrt(1-dot**2), dot)
        u = multiply(rotation(d, m), rotation(a, n))
        w = multiply(rotation(c, n), rotation(b, m))
        return sum(u[i][j]*w[i][j].conjugate() for i,j in product((0, 1),repeat=2)).real/2
    return observable


def clocks(dot):
    def observable(a, b, c, d):
        u, w = (a-c)/2, (d-b)/2
        return cos(u)*cos(w)-dot*sin(u)*sin(w)
    return observable


def tv(observable, v):
    return abs(gaussian_average(observable, v, 1)-gaussian_average(observable, v, -1))/2


def main():
    for v, x in product([0.2, 2, 4*log(3), 8*log(2), 12], [-1, -.7, 0, .3, .5, .97, 1]):
        q = v/8
        predicted = exp(-v/2)*cosh(q)**3*abs(2*tanh(q)**2+x*tanh(q)*(1+tanh(q)**2))
        assert abs(predicted-tv(moving(x), v)) < 2e-12
        assert abs(predicted-tv(clocks(x), v)) < 2e-12
    x, v = 0.5, 4*log(3)
    live = tv(moving(x), v)
    ordinary = abs(x)/(3*sqrt(3))
    assert abs(live-(4+5*x)/(27*sqrt(3))) < 1e-12
    assert abs(live-ordinary-4*(1-x)/(27*sqrt(3))) < 1e-12
    print(f"Acute 60-degree angle: p_router={(1+live)/2:.9f}, p_ordinary_best_gain={(1+ordinary)/2:.9f}")
    for ga, gb in product([i/20 for i in range(51)], repeat=2):
        coef = exp(-v*(ga**2+gb**2)/2)*sinh(v*ga*gb/2)
        assert coef <= 1/(3*sqrt(3))+1e-13
    v = 8*log(2)
    assert abs(tv(moving(.5), v)-(90+102*.5)/1024) < 1e-12
    assert abs(exp(-v)*sinh(v/2)-255/8192) < 1e-12
    eps = 2/(64*pi)
    limit = (1+eps)/2
    scale = eps*sqrt(1+limit**2)/(1-limit**2)
    for n in [1,347]:
        upper = (1+sin(min(pi/2, sqrt(n)*scale/2)))/2
        lower = 1-binary_error(n, 507, 597, 1024)
        assert lower > upper
        print(f"Bandlimited, N={n}: p_router={lower:.9f}, p_ordinary<={upper:.9f}")
    def correlation(lag):
        sinc = 1.0 if lag == 0 else sin(pi*lag)/(pi*lag)
        return sinc*cos(2*pi*9*lag)
    for i in range(-6000, 18000):
        lag = i/120
        raw0, raw1 = correlation(lag), correlation(lag-64)
        plus, minus = (raw0+raw1)/2, (raw0-raw1)/2
        assert abs(abs(plus)-abs(minus)) <= eps
        assert max(abs(plus),abs(minus)) <= limit


if __name__ == "__main__":
    main()
