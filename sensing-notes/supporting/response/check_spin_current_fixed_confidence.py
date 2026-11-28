"""Verify the mixed-qubit simulator and finite spin-current acquisition bounds.

Run with Python and NumPy. Put the companion spin-current-fixed-confidence
directory and the .npz fixture beside this file.
"""
from fractions import Fraction
from math import isqrt, lcm
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "spin-current-fixed-confidence"))
from fixed_confidence_channels import CHANNEL_ERROR, channel_matrices
from fixed_confidence_qubit import program_success_bounds
from fixed_confidence_route import outcome_bounds, success_bounds


FIXTURE_SCALE = 2_700_000_000
RESERVE = Fraction(1, 20_000)
SETTINGS = (Fraction(1), Fraction(999, 1000))


def trace_last(a):
    size = a.shape[0] // 3
    return a.reshape(size, 3, size, 3).trace(axis1=1, axis2=3)


def certify_normalization(a, scale, target):
    """Check the two causal trace equations for a real Choi block."""
    eye = np.eye(3, dtype=object)
    r = trace_last(a)
    first_times_three = trace_last(r)
    assert np.array_equal(3*r, np.kron(first_times_three, eye))
    assert np.array_equal(trace_last(first_times_three), 3*target*scale*eye)


def certify_positive(a):
    """A rounded Cholesky factor proposes an exact integer PSD certificate."""
    assert np.array_equal(a, a.T)
    scale = max(abs(int(x)) for x in a.flat)
    normalized = np.asarray(a/scale, dtype=float)
    gap = float(np.linalg.eigvalsh(normalized)[0])/2
    assert gap > 0
    factor = np.linalg.cholesky(normalized-gap*np.eye(len(a)))
    grid = 2**34
    v = np.rint(grid*factor).astype(np.int64).astype(object)
    residual = a*grid**2 - scale*(v@v.T)
    # Exact positive diagonal dominance proves positivity of the residual.
    assert all(2*residual[i,i] > sum(abs(x) for x in row)
               for i,row in enumerate(residual))


def certify_processor(bias):
    with np.load(HERE / "spin-current-fixed-confidence.npz", allow_pickle=False) as data:
        a, k = (data[key].astype(object) for key in ("A", "K"))
    for mat, target in ((a, 1), (k, 0)):
        assert mat.shape == (81, 81) and np.array_equal(mat, mat.T)
        certify_normalization(mat, FIXTURE_SCALE, target)
    center, difference, physical_scale = channel_matrices(bias)
    den = lcm(3*FIXTURE_SCALE, 171*physical_scale, 3*physical_scale, RESERVE.denominator)
    upper = a*(den//FIXTURE_SCALE)
    off = k*(den//FIXTURE_SCALE) + difference*(1000*(den//(171*physical_scale)))
    lower = center*(20*(den//(3*physical_scale))) - a*(17*(den//(3*FIXTURE_SCALE)))
    full = np.block([[upper,off],[off.T,lower]])
    full.flat[::len(full)+1] -= den//RESERVE.denominator
    certify_positive(full)
    # Choi center and half-difference errors enter separate diagonal and
    # off-diagonal blocks. The norm of [[0,B],[B.T,0]] is ||B||.
    assert (Fraction(20,3)+Fraction(1000,171))*CHANNEL_ERROR < RESERVE


def sqrt_upper(x, den=10**14):
    return Fraction(1+isqrt(x.numerator*den**2//x.denominator), den)


def certify_exponents(bias):
    # The program state pair is conjugate by Z. Log-convexity and reflection
    # put both the quantum and the classical Chernoff minima at s=1/2.
    bands = outcome_bounds(bias)
    sw_upper = bands[0][1]+2*sum(sqrt_upper(bands[j][1]*bands[j+1][1]) for j in (1,3))
    x, y = Fraction(7,10), Fraction(171,1000)
    radius = 1-x*x-y*y
    root = sqrt_upper(radius) - Fraction(1,10**14)
    program_lower = 1-y*y/(1+root)
    assert sw_upper < Fraction(982,1000) < program_lower
    return float(sw_upper), float(program_lower)


def report():
    for bias in SETTINGS:
        certify_processor(bias)
        switch, program = certify_exponents(bias)
        print(f"Fixed drive {float(bias):.3f}, switched Chernoff coefficient <= "
              f"{switch:.9f}, program coefficient >= {program:.9f}.")
    critical = ((44,45,Fraction(9,10)), (72,74,Fraction(95,100)), (143,150,Fraction(99,100)))
    programs = {n:program_success_bounds(n)[1] for row in critical for n in row[:2]}
    for bias in SETTINGS:
        results = success_bounds(trials=[r[0] for r in critical], contrast=bias)
        for n, last, target in critical:
            sw = results[n][0]
            assert programs[n] <= programs[last] < target < sw
            print(f"Drive {float(bias):.3f}, {n} pairs: switched >= {float(sw):.8f}, "
                  f"ordinary <= {float(programs[n]):.8f}. "
                  f"At {last} pairs ordinary <= {float(programs[last]):.8f}.")
    noisy = success_bounds(trials=(45, 74, 147, 148), contrast=SETTINGS[1],
                           survival=Fraction(99,100), visibility=Fraction(99,100))
    for n,target in ((45,Fraction(9,10)), (74,Fraction(95,100)), (148,Fraction(99,100))):
        assert noisy[n][0] > target
        print(f"At 99% survival and visibility, {n} attempts give switched success "
              f">= {float(noisy[n][0]):.8f}.")
    assert noisy[147][1] < Fraction(99,100)


if __name__ == "__main__":
    report()
