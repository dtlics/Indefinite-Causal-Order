"""Temperature information for integer-duration switched contacts. Standard Python 3."""

from collections import defaultdict
from math import atanh, exp, isclose, log, sqrt, tanh


RATE_TIME = -62 * log(0.994) / 3
GAPS = {"low": 1 / 3, "high": 31 / 33}
BASE_DEPHASING = 0.15


def likelihood(gap, dwell, visibility, log_temp=0, log_rate=0, dephasing_offset=0):
    """The offset is absolute survival at this dwell, with a common value at both gaps."""
    u = tanh(atanh(GAPS[gap]) * exp(-log_temp))
    decay = RATE_TIME * exp(log_rate) * dwell / u
    e = exp(-decay)
    b = (BASE_DEPHASING**dwell + dephasing_offset) * sqrt(e)
    g = 1-e
    s = (3-2*b*b-e*e)/4
    p = g*(1-b)/2 - g*g*(1+u*u)/8
    resolved = visibility*p + (1-visibility)*s/2
    return 1-s, resolved, s-resolved


def scores(gap, dwell, visibility):
    u = GAPS[gap]
    du = -atanh(u)*(1-u*u)
    decay = RATE_TIME*dwell/u
    e = exp(-decay)
    b = BASE_DEPHASING**dwell * sqrt(e)
    g = 1-e
    rows = []
    for delta_u, delta_e, delta_b in (
        (du, e*decay*du/u, b*decay*du/(2*u)),
        (0, -e*decay, -b*decay/2),
        (0, 0, sqrt(e))
    ):
        delta_s = -b*delta_b-e*delta_e/2
        delta_p = -delta_e*((1-b)/2-g*(1+u*u)/4) - g*delta_b/2 - g*g*u*delta_u/4
        delta_r = visibility*delta_p + (1-visibility)*delta_s/2
        rows.append((-delta_s, delta_r, delta_s-delta_r))
    return rows


def fisher(kind, gap, dwell, visibility, shared):
    copies = 1
    if kind == "switch":
        probabilities = likelihood(gap, dwell, visibility)
        derivatives = scores(gap, dwell, visibility)
    else:
        u = GAPS[gap]
        du = -atanh(u)*(1-u*u)
        decay = RATE_TIME*dwell/u
        e = exp(-decay)
        b = BASE_DEPHASING**dwell * sqrt(e)
        displacement = u*(1-e)
        derivatives = []
        for delta_u, delta_e, delta_b in (
            (du, e*decay*du/u, b*decay*du/(2*u)),
            (0, -e*decay, -b*decay/2),
            (0, 0, sqrt(e))
        ):
            if kind == "mixed":
                p = (1-displacement**2)/4
                dp = -displacement*(delta_u*(1-e)-u*delta_e)/2
            elif kind == "bell":
                p = (1+2*b+e)/4
                dp = (2*delta_b+delta_e)/4
                copies = 2
            else:
                raise ValueError(kind)
            derivatives.append([dp, -dp])
        probabilities = (p, 1-p)
    if shared:
        # The third nuisance becomes log(base survival): d b_y / d log(b_1) = y b_y.
        derivatives[2] = [dwell * BASE_DEPHASING**dwell * g for g in derivatives[2]]
    return [[copies*sum(a*b/p for a, b, p in zip(left, right, probabilities))
             for right in derivatives] for left in derivatives]


def profile_dephasing(matrix):
    if matrix[2][2] == 0:
        # At a dwell with exclusively mixed probes the dephasing parameter never appears.
        assert matrix[0][2] == matrix[1][2] == 0
        return [row[:2] for row in matrix[:2]]
    return [[matrix[i][j] - matrix[i][2]*matrix[j][2]/matrix[2][2]
             for j in range(2)] for i in range(2)]


def rate(schedule, visibility, shared):
    """Entries are (readout, gap, dwell in base units, number of fresh specimens)."""
    matrices = defaultdict(lambda: [[0.0]*3 for _ in range(3)])
    exposure = 0
    for kind, gap, dwell, specimens in schedule:
        exposure += dwell*specimens
        matrix = matrices[0 if shared else dwell]
        addition = fisher(kind, gap, dwell, visibility, shared)
        for i in range(3):
            for j in range(3):
                matrix[i][j] += specimens*addition[i][j]
    blocks = [profile_dephasing(matrix) for matrix in matrices.values()]
    tt = sum(block[0][0] for block in blocks)
    tk = sum(block[0][1] for block in blocks)
    kk = sum(block[1][1] for block in blocks)
    return (tt - tk*tk/kk)/exposure


def verify_scores():
    for gap in GAPS:
        for dwell in (1, 2, 4, 8, 16, 28):
            for visibility in (0.95, 1):
                derivatives = scores(gap, dwell, visibility)
                for i, row in enumerate(derivatives):
                    step = [0, 0, 0]
                    step[i] = 1e-5
                    plus = likelihood(gap, dwell, visibility, *step)
                    step[i] = -1e-5
                    minus = likelihood(gap, dwell, visibility, *step)
                    # The likelihood is analytic in b_y. A symmetric numerical derivative
                    # can evaluate that formula outside the physical range at tiny b_y.
                    for a, b, expected in zip(plus, minus, row):
                        assert isclose((a-b)/2e-5, expected, abs_tol=4e-10)


def directional_ceiling(kinds, visibility, coupling, dephasing, shared):
    """A common temperature direction upper-bounds the profiled rate of every schedule."""
    highest = 0
    for dwell in range(1, 101):
        z = (1, coupling, dephasing if shared else dephasing.get(dwell, 0))
        for gap in GAPS:
            for kind in kinds:
                matrix = fisher(kind, gap, dwell, visibility, shared)
                directional = sum(z[i]*matrix[i][j]*z[j] for i in range(3) for j in range(3))
                highest = max(highest, directional/dwell)
    # For y>=101 all quoted directions satisfy the tail estimates in the note.
    assert abs(coupling) < 1
    if shared:
        assert abs(dephasing) < 1
    else:
        assert all(y <= 100 for y in dephasing)
    return max(highest, 0.0048)


def all_switch(counts):
    settings = (("low", 1), ("high", 1), ("low", 2), ("high", 2))
    return [("switch", gap, dwell, n) for (gap, dwell), n in zip(settings, counts) if n]


if __name__ == "__main__":
    verify_scores()
    designs = (
        (0.95, True, (6, 7, 0, 1), -.69426103, -.14982850, .006652635595, .006656),
        (1., True, (9, 11, 0, 1), -.71256477, -.27904945, .007793321242, .007795),
        (0.95, False, (10, 14, 1, 2), -.8228,
         dict(enumerate((-.1137215, -.158977, -.1652511, -.1637264), 1)),
         .00628723296, .006289),
        (1., False, (42, 60, 1, 2), -.8938,
         dict(enumerate((-.173412, -.2098486, -.2123202, -.2095408), 1)),
         .00750440301, .007505)
    )
    for vis, shared, counts, k, b, target, upper in designs:
        achieved = rate(all_switch(counts), vis, shared)
        ceiling = directional_ceiling(["switch"], vis, k, b, shared)
        assert isclose(achieved, target, abs_tol=1e-11)
        assert achieved <= ceiling < upper
        print(f"Three-outcome switch: V={vis:g}, shared law={shared}, "
              f"achieved {achieved:.9f}, directional ceiling {ceiling:.9f}")
    ordinary_ceiling = directional_ceiling(["mixed", "bell"], 1, -.36241521, .39816769, True)
    assert .008684718 <= ordinary_ceiling < .008686
    print(f"Mixed-singlet/Bell reference readouts, shared power law: ceiling {ordinary_ceiling:.9f}")
    k = -.1314762
    independent_directions = {}
    for dwell in range(1, 101):
        a, c = [], []
        for gap in GAPS:
            matrix = fisher("bell", gap, dwell, 1, False)
            # A Bell click increases with the transverse survival, so c is positive.
            c.append(sqrt(matrix[2][2]/dwell))
            a.append((matrix[0][2] + k*matrix[1][2]) / (dwell*c[-1]))
        independent_directions[dwell] = -sum(a)/sum(c)
    ordinary_ceiling = directional_ceiling(["mixed", "bell"], 1, k,
                                            independent_directions, False)
    robust_ordinary = [("mixed", "high", 34, 1), ("bell", "low", 1, 5),
                       ("bell", "high", 1, 5)]
    attained = rate(robust_ordinary, 1, False)
    assert isclose(attained, .00746971850, abs_tol=1e-11)
    assert attained <= ordinary_ceiling < .007477
    print(f"Mixed-singlet/Bell reference readouts, separate dephasing: achieved {attained:.9f}, "
          f"ceiling {ordinary_ceiling:.9f}")
    for vis, long_dwell, expected in ((.95, 23, .010237833435), (1, 22, .010414949694),
                                      (1, 23, .010408367271)):
        hybrid = [("switch", "low", 1, 10), ("bell", "high", 1, 3),
                  ("mixed", "high", long_dwell, 2)]
        for shared in (True, False):
            assert isclose(rate(hybrid, vis, shared), expected, abs_tol=1e-11)
        print(f"Hybrid at V={vis:g}, long dwell {long_dwell}, both dephasing models: "
              f"{rate(hybrid, vis, False):.9f}")
