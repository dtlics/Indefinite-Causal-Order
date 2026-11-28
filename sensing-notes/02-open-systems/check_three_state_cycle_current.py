"""Three-state current statistics and exact phase-orbit checks. Python 3, stdlib."""
from collections import deque
from cmath import exp
from itertools import product
from math import atan, atan2, cos, isclose, log, pi, sin, sqrt

# (u, a, b) denotes omega**u X**a Z**b, with ZX=omega XZ.
IDENTITY = (0, 0, 0)
X = (0, 1, 0)
Z = (0, 0, 1)


def multiply(v, w):
    p, a, b = v
    q, c, d = w
    return (p+q+b*c) % 3, (a+c) % 3, (b+d) % 3


def power(v, n):
    out = IDENTITY
    for _ in range(n % 3):
        out = multiply(out, v)
    return out


def apply_generator(generator, v):
    # Known exact Clifford generators via their conjugation images of (X,Z).
    p, a, b = v
    x_image, z_image = generator
    return multiply((p, 0, 0), multiply(power(x_image, a), power(z_image, b)))


def orbit(pair):
    generators = ((Z, (0, 2, 0)), ((0, 1, 1), Z), (X, (2, 0, 1)), ((1, 1, 0), Z))
    found, queue = {pair}, deque([pair])
    while queue:
        item = queue.popleft()
        for generator in generators:
            image = tuple(apply_generator(generator, v) for v in item)
            if image not in found:
                found.add(image)
                queue.append(image)
    return found


def check_weyl_orbits():
    plus = orbit((Z, X))
    minus = orbit((Z, power(X, -1)))
    assert not plus.intersection(minus)
    sets = ((Z, X, power(multiply(Z, X), -1)),
            tuple(multiply(X, power(Z, -r)) for r in range(3)))
    for ops in sets:
        for i, j in product(range(3), repeat=2):
            a, b = ops[i], ops[j]
            ab, ba = multiply(a, b), multiply(b, a)
            assert ab == multiply(((j-i) % 3, 0, 0), ba)
            assert ab[1:] != (0, 0)  # All noncentral Weyl operators have trace zero.
            if i != j:
                chosen = plus if (j-i) % 3 == 1 else minus
                assert (a, b) in chosen
        assert all(multiply(power(v, 2), v) == IDENTITY for v in ops)


def from_characteristic(forward, backward, lag):
    total, drift = forward+backward, forward-backward
    char = exp((-1.5*total+1j*sqrt(3)*drift/2)*lag)
    base = (1-char.real)/3
    return ((1+2*char.real)/3, base+char.imag/sqrt(3), base-char.imag/sqrt(3))


def from_jump_counts(forward, backward, lag):
    # Uniformization of the continuous-time walk, summing over all jump counts.
    total = forward+backward
    if total == 0:
        return (1., 0., 0.)
    law, result = [1., 0., 0.], [0.]*3
    mean = total*lag
    weight = exp(-mean).real
    for n in range(150):
        for i in range(3):
            result[i] += weight*law[i]
        law = [(forward*law[(i-1) % 3]+backward*law[(i+1) % 3])/total for i in range(3)]
        weight *= mean/(n+1)
    assert isclose(sum(result), 1., abs_tol=3e-14)
    return result


def best_delay(forward, backward):
    decay = 1.5*(forward+backward)
    angular = sqrt(3)*abs(forward-backward)/2
    return atan(angular/decay)/angular if angular else 1/decay


def scores(contrast, efficiency_visibility):
    j = abs(contrast)
    return (0.5 + efficiency_visibility*sqrt(3)*j/4,
            0.5 + j/(2*sqrt(3)), 0.5 + j/4, 0.5 + j/2)


def check_readout_and_lag():
    for f, b in ((0.,0.), (5.,5.), (1.,0.), (1.,4.), (9.,1.)):
        for lag in (0., .015, .1, .375, 1.):
            closed = from_characteristic(f, b, lag)
            assert max(abs(x-y) for x, y in zip(closed, from_jump_counts(f,b,lag))) < 3e-14
            other = from_characteristic(b, f, lag)
            assert isclose(closed[0], other[0]) and isclose(closed[1], other[2])
            j = closed[1]-closed[2]
            direct_distance = sum(abs(x-y)/2 for x,y in zip(closed, other))
            assert isclose(direct_distance, abs(j), abs_tol=3e-14)
            if lag and sqrt(3)*abs(f-b)*lag/2 < pi:
                real = closed[0]-(closed[1]+closed[2])/2
                imag = sqrt(3)*j/2
                recovered_total = -2*log(abs(complex(real, imag)))/(3*lag)
                recovered_drift = 2*atan2(imag, real)/(sqrt(3)*lag)
                assert isclose((recovered_total+recovered_drift)/2, f, abs_tol=1e-10)
                assert isclose((recovered_total-recovered_drift)/2, b, abs_tol=1e-10)
    for forward, backward in ((1., 0.), (9., 1.)):
        t = best_delay(forward, backward)
        stay, plus, minus = from_characteristic(forward, backward, t)
        j = plus-minus
        decay, angular = 1.5*(forward+backward), sqrt(3)*(forward-backward)/2
        assert abs(angular*cos(angular*t)-decay*sin(angular*t)) < 1e-14
        ideal, ordered, parallel, camera = scores(j, 1.)
        observed = scores(j, .72)[0]
        assert camera > ideal > observed > ordered > parallel
        assert isclose((observed-.5)/(ordered-.5), 1.08, rel_tol=2e-14)
        print(f"k+={forward:g}, k-={backward:g}, optimum lag={t:.9f}, J={j:.9f}")
        print(f"success: ideal switch {ideal:.9f}, efficiency*visibility=.72 {observed:.9f}, "
              f"ordered {ordered:.9f}, stationary {parallel:.9f}, camera {camera:.9f}")


def check_camera():
    for p in (1/3, .65, .86, .90, 1.):
        noise = (p, (1-p)/2, (1-p)/2)
        score = []
        for f,b in ((9,1), (1,9)):
            exact = from_characteristic(f, b, best_delay(f,b))
            observed = [sum(noise[i]*noise[j]*exact[(k-j+i) % 3]
                            for i,j in product(range(3), repeat=2)) for k in range(3)]
            score.append(observed)
        j = abs(exact[1]-exact[2])
        distance = sum(abs(u-v) for u,v in zip(*score))/2
        assert isclose(distance, ((3*p-1)/2)**2*j, abs_tol=3e-14)
    threshold = (1+2*sqrt(.72*sqrt(3)/2))/3
    assert .859 < threshold < .861
    print(f"Per-endpoint camera crossover = {threshold:.9f}")



if __name__ == "__main__":
    check_weyl_orbits()
    check_readout_and_lag()
    check_camera()

