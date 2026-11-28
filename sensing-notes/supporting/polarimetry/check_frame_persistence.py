"""Reproduce the finite polarization comparison and the signed-axis readouts."""

import itertools
import math


def switch_probabilities(x, tau):
    return (tau*tau*(1-x)**2/4, tau*tau*(1+x)/2,
            tau*tau*(1-x*x)/4, 1-tau*tau)


def binary_information(positive, negative, h):
    # Risk reduction divided by h^4 for a symmetric two-point prior.
    return sum((a-b)**2/(2*(a+b)) for a, b in zip(positive, negative)
               if a+b>0)/h**2


def switch_information(n, h, tau):
    positive, negative = switch_probabilities(h, tau), switch_probabilities(-h, tau)
    # Direct enumeration of every ordered output history, including erasures.
    histories = list(itertools.product(range(4), repeat=n))
    pos = [math.prod(positive[y] for y in history) for history in histories]
    neg = [math.prod(negative[y] for y in history) for history in histories]
    return binary_information(pos, neg, h)


def ordinary_bound(n, h, tau, eps):
    fresh = h*h/(1-h*h)*(11/16)*tau*(1+tau)
    known = 1-(1-tau*h*h)**2
    total = 0.
    for edges in itertools.product((False, True), repeat=n-1):
        probability = math.prod(eps if same else 1-eps for same in edges)
        s = 0.
        for i in range(n):
            shared = (i>0 and edges[i-1]) or (i<n-1 and edges[i])
            s += (1+math.sqrt(s))*(known if shared else fresh)
        total += probability*s
    return total/h**2


def axis_readout(x, angle):
    # Deterministically integrate vectors on an azimuthal cone about the first axis.
    c = math.cos(angle)
    values = [x*c+math.sqrt(1-x*x)*math.sin(angle)*math.cos(2*math.pi*i/128)
              for i in range(128)]
    return [sum((1+z)**2/4 for z in values)/len(values),
            sum((1-z)**2/4 for z in values)/len(values),
            sum((1-z*z)/2 for z in values)/len(values)]


def token_readout(x, s, tau, arm_fraction):
    # Choose n along Z. The token is a mixture of the two Z-eigenpolarizations.
    retarder = ((1-1j*x)/math.sqrt(2), (1+1j*x)/math.sqrt(2))
    weights = ((1+s)/2, (1-s)/2)
    f = arm_fraction
    output = []
    for sign in (1, -1):
        prob = 0.
        for weight, diagonal in zip(weights, retarder):
            overlap = math.sqrt(f*(1-f)*tau)*diagonal
            prob += weight*((1-f+f*tau)/2+sign*overlap.imag)
        output.append(prob)
    return (*output, f*(1-tau))


def main():
    h, tau = .025, .95
    for n, eps in [(2,.05), (4,.02), (6,.02)]:
        sw = switch_information(n, h, tau)
        bound = ordinary_bound(n, h, tau, eps)
        assert sw>bound
        lo, hi = 0., 1.
        for _ in range(45):
            mid = (lo+hi)/2
            if ordinary_bound(n, h, tau, mid)<sw:
                lo = mid
            else:
                hi = mid
        print(f"N={n} repeat={eps:.1%}: switch {sw:.8f}, "
              f"ordinary <= {bound:.8f}, crossing {lo:.6%}")

    critical_angle = math.acos(math.sqrt(9*tau/(8+11*tau)))
    benchmark = 3*tau*tau/(2*(1-tau*tau))
    for angle in (0, .3, critical_angle, 1.1, math.pi/2):
        c = math.cos(angle)
        b = (1-c*c)/2
        check = binary_information(axis_readout(h, angle), axis_readout(-h, angle), h)
        finite = 2*c*c/(1+b+(c*c-b)*h*h)
        assert math.isclose(check, finite, abs_tol=1e-12)
    c = math.cos(critical_angle)
    assert math.isclose(4*c*c/(3-c*c)*tau/(1-tau), benchmark)
    print(f"Known signed direction: {2*tau/(1-tau):.6f} per absorption; "
          f"cone crossover {math.degrees(critical_angle):.6f} degrees.")

    for f, s in ((.5,1), (.2,.82), (.1,.61)):
        pos, neg = token_readout(h, s, tau, f), token_readout(-h, s, tau, f)
        assert math.isclose(sum(pos), 1) and math.isclose(sum(neg), 1)
        direct = binary_information(pos, neg, h)/(f*(1-tau))
        formula = 2*s*s*tau*(1-f)/((1-tau)*(1-f+f*tau))
        assert math.isclose(direct, formula, abs_tol=1e-11)
    print(f"Aligned half-arm token: {2*tau/(1-tau*tau):.6f} per absorption; "
          f"switch {benchmark:.6f}, threshold {math.sqrt(3*tau/4):.6f}.")


if __name__ == "__main__":
    main()
