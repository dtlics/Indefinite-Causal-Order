"""Exact finite comparisons for repeated and simultaneous ordinary quarter-wave probes."""

from fractions import Fraction as Q


def sector_probs(x, photons):
    w = (1-x)/2
    if photons == 2:
        scalar = (4*w*w-1)/3
        p1 = 8*w*w*(1-w*w)/3
        p2 = 8*(1-w*w)**2/9
        return scalar, p1, p2
    return (w*w*(2*w*w-1)**2,
            (1-w*w)*(12*w*w-2)**2/20,
            4*w*w*(w*w-1)**2,
            (1-w*w)*(4*w*w-4)**2/20)


def pair_packet(x, t):
    # A 50:50 coherent path superposition of whole packets.
    scalar, p1, p2 = sector_probs(x, 2)
    amp = t*t*scalar
    return [(1+amp)**2/4, (1-amp)**2/4,
            t**4*p1/2, t**4*p2/2, (1-t**4)/2]


def finite_information(law, h):
    upper, lower = law(h), law(-h)
    assert sum(upper) == sum(lower) == 1
    return sum((a-b)**2/(2*h*h*(a+b)) for a, b in zip(upper, lower) if a+b)


def local_information(law, degree):
    # Reconstruct the derivative at zero of every polynomial by Lagrange interpolation.
    # Nodes are arbitrary rational numbers. Include zero to evaluate normalizing weights.
    nodes = [Q(i, degree+1) for i in range(degree+1)]
    weight = [-sum(1/t for t in nodes[1:])]
    for t in nodes[1:]:
        value = 1/t
        for u in nodes[1:]:
            if u != t:
                value *= -u/(t-u)
        weight.append(value)
    sample = list(zip(*(law(x) for x in nodes)))
    return sum(sum(a*b for a, b in zip(weight, p))**2/p[0] for p in sample if p[0])


def main():
    t, h = Q(19,20), Q(1,10)
    dose = 1-t*t
    pair_law = lambda x: pair_packet(x, t)
    three_law = lambda x: sector_probs(x, 3)
    assert local_information(pair_law, 4) == Q(16,9)*t**4
    assert local_information(three_law, 6) == Q(20,3)
    assert all(value > 0 for value in three_law(Q(0)))
    assert Q(32,27)*t*t > 1 and Q(40,27)*t**4 > 1
    switched = Q(3,2)*t*t/dose
    two = local_information(pair_law, 4)/dose
    three = local_information(three_law, 6)*t**6/(3*dose)
    repeated = Q(16,3)*t**4/(1-t**4)
    switched_finite = t*t*(1/(1+h*h)+Q(1,2))/dose
    two_finite = finite_information(pair_law, h)/dose
    assert two_finite/switched_finite > Q(107,100)
    for label, metric in (("switch local", switched), ("two simultaneous", two),
                          ("three simultaneous", three), ("two circulations", repeated),
                          ("switch finite", switched_finite), ("two simultaneous finite", two_finite)):
        print("%-24s %.10f" % (label, float(metric)))
    print("Finite equal-dose MSE reduction ratio: %.10f" % float(two_finite/switched_finite))


if __name__ == "__main__":
    main()
