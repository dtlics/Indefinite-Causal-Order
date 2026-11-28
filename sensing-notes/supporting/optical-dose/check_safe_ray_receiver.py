"""Check the finite-pass optical receiver and its sharp damage bound.

Run with Python 3. The budget is at most one probe photon in each sample
call. In rail order (reference, a, b), hypothesis 0 transmits a and hypothesis
1 transmits b to the same output mode a. The transmitted intensity is t.
All other sample power is absorbed. A conclusive run has zero error and
leaves the specimen undamaged.

The bound, the required optical powers and all losses use exact fractions.
The script separately multiplies the full passive receiver matrices into
both branch states at 80-digit precision and checks the final readout.
"""

from decimal import Decimal, localcontext
from fractions import Fraction as F


def decimal(value):
    return Decimal(value.numerator) / Decimal(value.denominator)


def success(t, passes):
    ratio = (t / 2) ** passes
    return t * (1 - ratio) / (1 - t * ratio / 2)


def coefficients(t, passes):
    # With no previous call the two candidates agree, so p[0] is infinite.
    h = (1 - t) / t
    p = [None]
    for n in range(1, passes + 1):
        old = p[-1]
        next_p = h + (1 / t if old is None else old / (t * (old + 2)))
        ratio = (t / 2) ** n
        assert next_p == (2 * h + ratio) / (1 - ratio)
        if old is not None:
            assert old >= next_p
            # p*x² + w² - c*(sqrt(2)*x + w)² is positive semidefinite.
            # Check both diagonals and the determinant without square roots.
            c = old / (old + 2)
            assert old - 2 * c >= 0 and 1 - c >= 0
            assert (old - 2 * c) * (1 - c) == 2 * c**2
        p.append(next_p)
    return p


def receiver_powers(t, passes):
    """Each row gives the odd output power, wrong-rail loss and even input power."""
    assert F(0) < t <= 1 and passes > 0
    p = coefficients(t, passes)
    q = success(t, passes)
    assert q == 2 / (2 + p[-1])
    odd = [F(0)] * (passes + 1)
    odd[-1] = q / 2
    rows = []
    for i in range(passes, 0, -1):
        old = p[i - 1]
        if old is None:
            wrong = odd[i] / t
            even = 2 * wrong
        else:
            unit = odd[i] / (t * (old + 2) ** 2)
            odd[i - 1] = 2 * unit
            wrong = old**2 * unit
            even = 2 * (old + 1) ** 2 * unit
            assert old**2 * odd[i - 1] == 2 * wrong
        rows.append((odd[i], wrong, even))
    rows.reverse()

    mass = F(1)
    prev_odd = F(0)
    for i, (out_odd, wrong, even) in enumerate(rows, start=1):
        assert even <= mass - prev_odd
        reference = mass - prev_odd - even
        mass -= wrong + (1 - t) * out_odd / t
        assert mass == reference + out_odd
        assert 1 - mass == p[i] * out_odd
        prev_odd = out_odd
    assert mass == q and 2 * prev_odd == mass
    return rows


def check_matrices(t, passes):
    rows = receiver_powers(t, passes)
    with localcontext() as ctx:
        ctx.prec = 80
        zero = Decimal(0)
        one = Decimal(1)
        root_two = Decimal(2).sqrt()
        transmission = decimal(t).sqrt()
        tol = Decimal("1e-65")

        def close(a, b):
            assert abs(a - b) < tol, (a, b)

        def dot(a, b):
            return sum(x * y for x, y in zip(a, b))

        branches = [(one, zero, zero), (one, zero, zero)]
        losses = [zero, zero]
        for out_odd, wrong, even in rows:
            ref = branches[0][0]
            sine = decimal(even).sqrt() / ref
            cosine = (one - sine**2).sqrt()
            # Columns map the reference into the even rails, a into the odd
            # rails, and b into the remaining orthogonal direction.
            unitary = (
                (cosine, zero, -sine),
                (sine / root_two, one / root_two, cosine / root_two),
                (-sine / root_two, one / root_two, -cosine / root_two),
            )
            for i, row in enumerate(unitary):
                for j, other in enumerate(unitary):
                    close(dot(row, other), one if i == j else zero)

            for branch, state in enumerate(branches):
                reference, a, b = [dot(row, state) for row in unitary]
                good, bad = (a, b) if branch == 0 else (b, a)
                close(bad**2, decimal(wrong))
                losses[branch] += bad**2 + (one - decimal(t)) * good**2
                passed = (reference, transmission * good, zero)
                close(passed[1] ** 2, decimal(out_odd))
                close(dot(passed, passed) + losses[branch], one)
                branches[branch] = passed

        q = decimal(success(t, passes))
        close(dot(*branches), zero)
        for i, state in enumerate(branches):
            plus = (state[0] + state[1]) / root_two
            minus = (state[0] - state[1]) / root_two
            close(plus**2, q if i == 0 else zero)
            close(minus**2, q if i == 1 else zero)
            close(losses[i], one - q)


def check_target_overlap(t, passes, target):
    """Forward construction for a prescribed normalized survivor overlap."""
    h = t / 2
    gain = sum(h**k for k in range(1, passes + 1))
    reference_power = gain / (gain + (1 - target) / (1 + target))
    q = 2 * gain / ((1 - target) + (1 + target) * gain)
    assert q == reference_power + (1 - reference_power) * gain
    if target == 0:
        assert q == success(t, passes)

    # The same passive unitary sends the current sample output to (a+b)/sqrt(2)
    # and releases A_j of the reference amplitude into (a-b)/sqrt(2).
    with localcontext() as ctx:
        ctx.prec = 80
        tol = Decimal("1e-65")
        reference = F(1)
        plus = minus = Decimal(0)
        loss0 = loss1 = Decimal(0)
        for j in range(1, passes + 1):
            even_power = (1 - reference_power) * h ** (passes - j + 1) / gain
            assert 0 <= even_power <= reference
            reference -= even_power
            field = decimal(even_power).sqrt()
            root_two = Decimal(2).sqrt()
            a0, b0 = (field + plus) / root_two, (plus - field) / root_two
            a1, b1 = (field + minus) / root_two, (minus - field) / root_two
            loss0 += b0**2 + (1 - decimal(t)) * a0**2
            loss1 += a1**2 + (1 - decimal(t)) * b1**2
            plus, minus = decimal(t).sqrt() * a0, decimal(t).sqrt() * b1
            assert abs(plus + minus) < tol
            assert abs(decimal(reference) + plus**2 + loss0 - 1) < tol
            assert abs(decimal(reference) + minus**2 + loss1 - 1) < tol

        assert reference == reference_power
        realized = decimal(reference) + plus**2
        overlap = (decimal(reference) + plus * minus) / realized
        assert abs(realized - decimal(q)) < tol
        assert abs(overlap - decimal(target)) < tol


if __name__ == "__main__":
    for t in (F(1, 10), F(1, 2), F(9, 10), F(99, 100), F(1)):
        for passes in (1, 2, 3, 5, 10, 20):
            check_matrices(t, passes)
            for target in (F(0), F(1, 2), F(9, 10)):
                check_target_overlap(t, passes, target)
        print(f"t={float(t):.2f}  q(2)={float(success(t, 2)):.9f}"
              f"  q(10)={float(success(t, 10)):.9f}")
    for n in range(1, 101):
        assert 1 - success(F(1), n) == F(1, 2 ** (n + 1) - 1)
    print("Exact bounds, passive matrices, sample losses, readouts and target overlaps verified.")
