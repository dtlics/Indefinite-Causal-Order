"""Thermally seeded pair-source entropy, local QFI, and finite tests (standard library)."""

from math import atanh, ceil, cosh, exp, lgamma, log, log1p, sinh, sqrt


def entropy(n):
    return n*log1p(1/n) + log1p(n) if n > 0 else 0.0


def binary_entropy_distance(p, q):
    return p*log(p/q) + (1-p)*(log1p(-p)-log1p(-q))


def normal_modes(n, r, loss):
    t = n+0.5
    C, S = cosh(2*r), sinh(2*r)
    m = t*C-0.5
    a, b = (1-loss)*t*C+loss/2, t*C
    k = sqrt(1-loss)*t*S
    root = sqrt((a+b)**2-4*k*k)
    return (root+loss*m-1)/2, (root-loss*m-1)/2, atanh(2*k/(a+b))/2


def relative_entropy(n, r, loss):
    n1, n2, _ = normal_modes(n, r, loss)
    t, C, S = n+0.5, cosh(2*r), sinh(2*r)
    m = t*C-0.5
    delta = loss*(sinh(r)**2-n) + t*S*S*(loss/(1+sqrt(1-loss)))**2
    # Independent quadrature contraction after undoing the initial squeezing.
    out_cov_trace = (2-loss)*t*C + loss/2
    inverse_number = C*out_cov_trace-2*sqrt(1-loss)*t*S*S-1
    assert abs(delta-(inverse_number-2*n)) < 2e-12
    return 2*entropy(n)-entropy(n1)-entropy(n2)+log1p(1/n)*delta


def local_information(n, r):
    m = n+(2*n+1)*sinh(r)**2
    value = ((sinh(r)**2-n)**2+m*m)/(2*n*(n+1))
    value += sinh(2*r)**2/(4*((n+1)**2+n*n))
    h = 1e-6
    n1, n2, R = normal_modes(n, r, h)
    numerical = (((n1-n)/h)**2 + ((n2-n)/h)**2)/(n*(n+1))
    numerical += ((R-r)/h)**2*4*(2*n+1)**2/((n+1)**2+n*n)
    assert abs(numerical-value) < 5e-6*(1+value)
    return value


def binomial_tail(trials, threshold, p):
    if p == 0:
        return 0
    return sum(exp(lgamma(trials+1)-lgamma(k+1)-lgamma(trials-k+1)
                   +k*log(p)+(trials-k)*log1p(-p))
               for k in range(threshold, trials+1))


if __name__ == "__main__":
    for n in (0.1, 0.5, 1.0):
        for r in (0, 0.5, 0.8):
            local_information(n, r)
            assert abs(relative_entropy(n, r, 0)) < 5e-14
            assert relative_entropy(n, r, 0.02) > 0
            small = relative_entropy(n, r, 0.001)/relative_entropy(n, r, 0.0005)
            assert abs(small-4) < 0.02
        # With no squeezing only a single thermal occupation changes.
        lossy = 0.98*n
        thermal_d = -entropy(lossy) + log1p(n) + lossy*log1p(1/n)
        assert abs(thermal_d-relative_entropy(n, 0, 0.02)) < 2e-14
    n, r, loss = 0.5, 0.5, 0.02
    m = n+(2*n+1)*sinh(r)**2
    odd = loss*m/(1+2*loss*m)
    direct = 0.0
    for j in range(180):
        p_n = (m/(1+m))**j/(1+m)
        direct += p_n*(1-(1-2*loss)**j)/2
    assert abs(odd-direct) < 1e-14
    D = relative_entropy(n, r, loss)
    lower = ceil(binary_entropy_distance(0.80, 0.05)/D)
    assert lower == 9939
    print(f"m={m:.9f}, odd loss={odd:.10f}, D={D:.12f}, ordinary specimens >= {lower}")
    for v, trials, threshold in ((1,100,1),(.98,500,9),(.95,1000,29),(.90,1500,74)):
        q0, q1 = 0.8*(1-v)/2, 0.8*((1-v)/2+v*odd)
        false_alarm = binomial_tail(trials, threshold, q0)
        power = binomial_tail(trials, threshold, q1)
        assert false_alarm <= 0.05 and power >= 0.80
        print(f"v={v:.2f}: {trials:4d} specimens, threshold {threshold:2d}, "
              f"false alarm {false_alarm:.8f}, power {power:.8f}")
    F = local_information(n, r)
    switched = 4*0.8*0.9**2*m*m/(1-0.9**2)
    assert 16.52 < switched/F < 16.53
    print(f"Endpoint F={F:.8f}, switched F={switched:.8f}, "
          f"visibility crossover={sqrt(F/(F+4*.8*m*m)):.8f}")
