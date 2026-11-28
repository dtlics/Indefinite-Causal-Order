"""Integer certificates for causal discrimination with an unknown spin orientation."""

from math import exp, sin, sqrt
from pathlib import Path

import numpy as np
from source import SCALE, difference, paths


def check_positive(real, imaginary):
    """Use floating point to propose a factor and integers to verify positivity."""
    assert np.array_equal(real, real.T)
    assert np.array_equal(imaginary, -imaginary.T)
    size = len(real)
    if not size:
        return
    # A small positive remainder after subtracting LL† makes strict diagonal
    # dominance easy to certify. Try smaller remainders for nearly singular blocks.
    matrix = (real.astype(float) + 1j * imaginary.astype(float)) / SCALE
    for margin in (4e-7, 1e-7, 2e-8):
        try:
            proposal = np.linalg.cholesky(matrix - margin * np.eye(size))
        except np.linalg.LinAlgError:
            continue
        factor_scale = 10**11
        u = np.rint(proposal.real * factor_scale).astype(np.int64).astype(object)
        v = np.rint(proposal.imag * factor_scale).astype(np.int64).astype(object)
        re = factor_scale**2 * real - SCALE * (u @ u.T + v @ v.T)
        im = factor_scale**2 * imaginary - SCALE * (v @ u.T - u @ v.T)
        diag = np.diag(re)
        # |a+ib| <= |a|+|b|. Gershgorin now bounds each eigenvalue from below.
        if all(2 * diag > np.sum(np.abs(re) + np.abs(im), axis=1)):
            return
    raise AssertionError("Integer positive-matrix test failed")


def read_stage(archive, n):
    return {
        j: tuple(archive[f"{part}{n}_{j}"].astype(object) for part in ("r", "i"))
        for j in paths(n)
    }


def embed_last(stage, n):
    result = {}
    for k, group in paths(n).items():
        re = np.zeros((len(group), len(group)), dtype=object)
        im = re.copy()
        start = 0
        for j, old in paths(n - 1).items():
            if abs(j - 1) <= k <= j + 1:
                end = start + len(old)
                re[start:end, start:end], im[start:end, start:end] = stage[j]
                start = end
        result[k] = re, im
    return result


def weighted_trace(stage, n):
    """Return (2j+1) Tr_last(stage) blockwise, preserving integer entries."""
    lower = paths(n - 1)
    out = {
        j: [np.zeros((len(group), len(group)), dtype=object) for _ in range(2)]
        for j, group in lower.items()
    }
    for k in paths(n):
        start = 0
        for j, old in lower.items():
            if abs(j - 1) <= k <= j + 1:
                end = start + len(old)
                for part in range(2):
                    out[j][part] += (2 * k + 1) * stage[k][part][start:end, start:end]
                start = end
    return out


def upper_bound(cartesian):
    name = "cartesian" if cartesian else "magnetic"
    with np.load(Path(__file__).with_name(name + ".npz")) as witness:
        top, middle, bottom = (read_stage(witness, n) for n in (6, 4, 2))
    delta = difference(cartesian)
    for j, (re, im) in top.items():
        margin = (SCALE // 10**7) * np.eye(len(re), dtype=object)
        for sign in (-1, 1):
            check_positive(re + sign * delta[j][0] - margin, im + sign * delta[j][1])
    for n, high, low in ((6, top, middle), (4, middle, bottom)):
        left = embed_last(low, n - 1)
        right = weighted_trace(high, n)
        for j, (re, im) in left.items():
            check_positive((2 * j + 1) * re - right[j][0], (2 * j + 1) * im - right[j][1])
    objective = int(weighted_trace(bottom, 2)[1][0][0, 0])
    denominator = 6 * SCALE
    ceiling_per_thousand = 860 if cartesian else 955
    assert 1000 * objective < denominator * ceiling_per_thousand
    print(f"{name} single-jump conditional upper {objective}/{denominator} = {objective/denominator:.9f}")
    return objective / denominator


def example(mean, conditional, routes):
    u = 3 * mean
    cyclic = 2 * exp(-1.5 * u) * sin(sqrt(3) * u / 2) / sqrt(3)
    mobile = cyclic if routes == 3 else sqrt(3) * cyclic / 2
    ordinary = u * exp(-u) * conditional + 1 - (1 + u) * exp(-u)
    assert mobile > ordinary
    print(f"lambda={mean:.3f}, routes={routes}: P={.5+.5*mobile:.9f}, P_fixed<={.5+.5*ordinary:.9f}")


if __name__ == "__main__":
    magnetic = upper_bound(False)
    cartesian = upper_bound(True)
    example(.007, magnetic, 3)
    example(.020, cartesian, 3)
    example(.001, cartesian, 2)
