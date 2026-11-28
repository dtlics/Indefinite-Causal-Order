"""Independent three-mode check with partially overlapping sample outputs.

Run with Python 3 and its standard library. Competing single-photon samples
transmit orthogonal input modes a and b with intensity t. Their normalized
output modes have real overlap gamma in [0, 1]. All remaining sample power
is absorbed. The reference mode bypasses the sample.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F


def program(t, gamma, passes):
    """Return squared amplitudes for a receiver saturating its finite-pass bound."""
    assert 0 < t <= 1 and 0 <= gamma <= 1 and passes >= 1
    k, ell = t * (1 + gamma) / 4, t * (1 - gamma) / 4
    odds = [F(0)]
    failure = F(1)
    for _ in range(passes):
        before = odds[-1]
        after = k * (1 + before) / (1 - ell * (1 + before))
        failure = (1 - t + failure) / (1 + t * gamma + failure)
        assert 0 <= before <= after <= 1
        assert failure == (1 - after) / (1 + after)
        # The two output-mode terms in the converse have these coefficients.
        # Both satisfy the weighted Cauchy-Schwarz bound for any memory vectors.
        assert k + ell / after <= ell + k / after == 1 / (1 + before)
        odds.append(after)

    q = 1 - failure
    odd = [F(0)] * (passes + 1)
    odd[-1] = q / 2
    schedule = []
    for i in range(passes - 1, -1, -1):
        input_even = odd[i + 1] / (k * (1 + odds[i]) ** 2)
        odd[i] = odds[i] ** 2 * input_even
        even_before = 1 - odd[i] / odds[i] if i else F(1)
        bypass = even_before - input_even
        assert bypass >= 0
        even_after = bypass + ell * odd[i + 1] / k
        assert even_after + odd[i + 1] / odds[i + 1] == 1
        schedule.append((input_even, bypass, odd[i + 1], even_after))
    schedule.reverse()
    return schedule, q


def dec(rational):
    return Decimal(rational.numerator) / Decimal(rational.denominator)


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def verify(t, gamma, passes):
    schedule, q = program(t, gamma, passes)
    with localcontext() as ctx:
        ctx.prec = 80
        zero, one = Decimal(0), Decimal(1)
        root_two = Decimal(2).sqrt()
        ref = (one, zero, zero)
        out_plus = (zero, one, zero)
        plus = dec((1 + gamma) / 2).sqrt()
        minus = dec((1 - gamma) / 2).sqrt()
        transmission = dec(t).sqrt()

        # Output mode basis (R,o+,o−). Input mode basis (R,a,b).
        w0 = (zero, plus, minus)
        w1 = (zero, plus, -minus)
        states = [ref, ref]
        damage = [zero, zero]

        def close(x, y):
            assert abs(x - y) < Decimal("1e-62"), (x, y)

        close(dot(w0, w1), dec(gamma))
        for input_even, bypass, expected_odd, expected_even in schedule:
            even = tuple((x + y) / 2 for x, y in zip(*states))
            even_norm = dot(even, even).sqrt()
            start = tuple(x / even_norm for x in even)
            close(start[1], zero)
            third = (-start[2], zero, start[0])

            cosine = dec(bypass).sqrt() / even_norm
            sine = dec(input_even).sqrt() / even_norm
            target = (cosine, sine / root_two, -sine / root_two)
            target_odd = (zero, one / root_two, one / root_two)
            target_third = (-sine, cosine / root_two, -cosine / root_two)
            # Send the old even, odd and orthogonal rays to the three target rays.
            unitary = [
                [target[i] * start[j] + target_odd[i] * out_plus[j]
                 + target_third[i] * third[j] for j in range(3)]
                for i in range(3)
            ]
            for i, row in enumerate(unitary):
                for j, other in enumerate(unitary):
                    close(dot(row, other), Decimal(i == j))

            for branch, state in enumerate(states):
                r, a, b = (dot(row, state) for row in unitary)
                good, bad = (a, b) if branch == 0 else (b, a)
                w = (w0, w1)[branch]
                states[branch] = (r, transmission * good * w[1],
                                  transmission * good * w[2])
                damage[branch] += bad**2 + (one - dec(t)) * good**2
                close(dot(states[branch], states[branch]) + damage[branch], one)

            even = tuple((x + y) / 2 for x, y in zip(*states))
            odd = tuple((x - y) / 2 for x, y in zip(*states))
            close(dot(even, odd), zero)
            close(dot(even, even), dec(expected_even))
            close(dot(odd, odd), dec(expected_odd))

        close(dot(*states), zero)
        for i, state in enumerate(states):
            close(dot(state, state), dec(q))
            close(damage[i], one - dec(q))
    return q


if __name__ == "__main__":
    for t in (F(1, 2), F(9, 10), F(1)):
        for gamma in (F(0), F(1, 4), F(7, 10), F(1)):
            for passes in (1, 2, 4, 10):
                q = verify(t, gamma, passes)
                if gamma == 1:
                    h = t / 2
                    assert q == t * (1 - h**passes) / (1 - h**(passes + 1))
                if t == 1 and gamma == 0:
                    assert q == F(passes, passes + 1)
            print(f"t={float(t):.2f}  gamma={float(gamma):.2f}  q(10)={float(q):.9f}")
    print("48 finite-pass bounds, passive controllers and two-branch loss records verified.")
