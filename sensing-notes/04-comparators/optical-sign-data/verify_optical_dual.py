"""Exact two-slot dual certificates for the 52-pair Sagnac ensemble.

Uses the Python standard library. Run from any directory.
"""

import json
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def gate_list():
    identity = (1, 0, 0, 1)
    paulis = [(0, 1, 1, 0), (0, 1j, -1j, 0), (1, 0, 0, -1)]
    directions = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    result = [(identity, (0, 0, 0), 1)]
    result.extend(zip(paulis, directions, (1, 1, 1)))
    for i, j in combinations(range(3), 2):
        for sign in (1, -1):
            ket = tuple(a + sign * b for a, b in zip(paulis[i], paulis[j]))
            axis = tuple(a + sign * b for a, b in zip(directions[i], directions[j]))
            result.append((ket, axis, 2))
    return result


def signed_choi(balanced):
    # Each raw operation ket is a Gaussian-integer vector divided by sqrt(norm).
    # Joint norm denominators are 1, 2 or 4. All intermediate complex coordinates
    # are Gaussian integers with components small enough to be exact in binary64.
    sums = {s: [[0j] * 16 for _ in range(16)] for s in (1, -1)}
    counts = {1: 0, -1: 0}
    for (a, axis_a, norm_a), (b, axis_b, norm_b) in product(gate_list(), repeat=2):
        if not any(axis_a) or not any(axis_b) or axis_a == axis_b:
            sign = 1
        elif sum(x * y for x, y in zip(axis_a, axis_b)) == 0:
            sign = -1
        else:
            continue
        counts[sign] += 1
        k = [x * y for x in a for y in b]
        factor = 4 // (norm_a * norm_b)
        for i in range(16):
            for j in range(16):
                sums[sign][i][j] += factor * k[i] * k[j].conjugate()
    assert counts == {1: 28, -1: 24}
    result = [[Fraction(0)] * 16 for _ in range(16)]
    for sign in (1, -1):
        denominator = 4 * (2 * counts[sign] if balanced else 52)
        for i in range(16):
            for j in range(16):
                entry = sums[sign][i][j]
                assert entry.imag == 0 and entry.real.is_integer()
                result[i][j] += sign * Fraction(int(entry.real), denominator)
    return result


def partial_trace_last_qubit(mat):
    n = len(mat) // 2
    return [[mat[2*i][2*j] + mat[2*i+1][2*j+1] for j in range(n)] for i in range(n)]


def positive_pivots(mat):
    remaining = [r.copy() for r in mat]
    pivots = []
    for i in range(len(remaining)):
        di = remaining[i][i]
        assert di > 0
        pivots.append(di)
        for j in range(i+1, len(remaining)):
            for k in range(i+1, len(remaining)):
                remaining[j][k] -= remaining[j][i] * remaining[i][k] / di
    return pivots


def check(which, cert, scale):
    y = [[Fraction(0)] * 16 for _ in range(16)]
    for i, row in enumerate(cert["dual_upper_triangle"]):
        assert len(row) == 16-i
        for j, v in enumerate(row, start=i):
            y[i][j] = y[j][i] = Fraction(v, scale)
    cap = Fraction(*cert["bias"])
    m = partial_trace_last_qubit(y)
    t = [[m[2*i][2*j] for j in range(4)] for i in range(4)]
    for i, j in product(range(8), repeat=2):
        assert m[i][j] == (t[i//2][j//2] if i%2 == j%2 else 0)
    assert partial_trace_last_qubit(t) == [[cap, 0], [0, cap]]
    x = signed_choi(balanced=(which == "balanced"))
    for sign in [1, -1]:
        test = [[y[i][j]+sign*x[i][j] for j in range(16)] for i in range(16)]
        assert min(positive_pivots(test)) > 0
    print(f"{which}: bias <= {cap}, success <= {(1+cap)/2}; both rational PSD checks passed")


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("dual_certificates.json").read_text())
    for label in ("uniform", "balanced"):
        check(label, data[label], data["denominator"])
