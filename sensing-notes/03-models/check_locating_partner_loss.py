"""Reproduce finite location bounds. Only the Python standard library is needed."""

from math import acosh, ceil, exp, log, log1p, sqrt
from pathlib import Path
from runpy import run_path


single = run_path(str(Path(__file__).with_name("check_horizon_partner_loss.py")))


def random_code_error(bands, length, rho, t0, t1, eta):
    channel = [[eta*t, eta*(1-t), 1-eta] for t in (t0, t1)]
    power = 1/(1+rho)
    z = sum(((w0**power+w1**power)/2)**(1+rho) for w0, w1 in zip(*channel))
    return exp(rho*log(bands-1)+length*log(z))


def geometric_construction(m, loss, bands, error):
    weak = (1-loss)*m
    affinity = 1/(sqrt((1+m)*(1+weak))-sqrt(m*weak))
    direct = sum(sqrt((m/(1+m)*weak/(1+weak))**i/((1+m)*(1+weak)))
                 for i in range(200))
    assert abs(direct-affinity) < 1e-13
    return ceil(log((bands-1)/error)/(-2*log(affinity)))


if __name__ == "__main__":
    n, r, loss, eta, v = 1.0, acosh(2)/2, 0.04, 0.8, 0.9
    m, bands = 2.5, 64
    p = loss*m/(1+2*loss*m)
    t0, t1 = (1-v)/2, (1-v)/2+v*p
    D = single["relative_entropy"](n, r, loss)
    needed = ceil(single["binary_entropy_distance"](0.9, 1/bands)/D)
    assert needed == 2330 and abs(t1-0.125) < 1e-12
    print(f"All-endpoint bound: D={D:.12f}, at least {needed} specimens")
    print("Attainable ordinary geometric-count union bound:",
          geometric_construction(m, loss, bands, 0.1))
    for length in (1720,1900):
        error = random_code_error(bands, length, 0.75, t0, t1, eta)
        print(f"{length}-specimen location: worst-site success >= {1-error:.9f}")
    assert random_code_error(bands,1720,0.75,t0,t1,eta) < .097509
    false_alarm = single["binomial_tail"](235,16,eta*t0)
    detect = single["binomial_tail"](235,16,eta*t1)
    correct = detect*(1-random_code_error(bands,1900,0.75,t0,t1,eta))
    assert 1-false_alarm > .9719 and correct > .9116
    print(f"235+1900: healthy {1-false_alarm:.9f}, correct site >= {correct:.9f}")
    ideal_exponent = -log1p(-eta*(1-sqrt(1-p))/2)
    exact_error = random_code_error(bands,500,1,0,p,eta)
    assert abs(log(exact_error)-log(bands-1)+500*ideal_exponent) < 1e-11
