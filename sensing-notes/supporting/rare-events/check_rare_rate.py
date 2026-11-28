"""Verify the spin-1 dual and reproduce elapsed-time and nuisance calculations."""
import json
import sys
from fractions import Fraction as F
from math import cos, exp, log, sin, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "finite-dephasing"
sys.path.insert(0, str(PREVIOUS))
from finite_verify import verify


def read_pair(folder, filename):
    ordinary, switched = verify(json.loads((folder / filename).read_text()))
    return ordinary, switched


if __name__ == "__main__":
    ordinary, switched = read_pair(HERE,"finite-r0.25-x0.8-fp0.json")
    assert ordinary == F(1062598759,15000000000)
    assert switched == F(37131237,327680000)
    firing = 1-exp(-.02)
    q = 2*firing*(1-firing)
    print(f"Efficiency ratio >= {float(switched/ordinary):.8f}. Duty threshold <= {float(ordinary/switched):.8f}.")
    print(f"Mean cycles to a first unambiguous alarm: switch {1/(q*switched):.5f}; 75% duty {1/(.75*q*switched):.5f}; ordinary >= {1/(q*ordinary):.5f}.")
    r, x = F(1,4), F(4,5)
    ranks = [1+(4*r+2*r**4)/3, 1-r**4, 1-4*r/3+r**4/3]
    overlaps = [1, x, (3*x*x-1)/2]
    single = sum(w*(1-t*t)/3 for w,t in zip(ranks,overlaps))
    assert single == F(188847,640000)
    print(f"A calibrated common default axis gives ordinary single-contact efficiency {float(single):.9f}.")
    ordinary, switched = read_pair(PREVIOUS,"finite-r0.25-x0.8-fp0.05.json")
    baseline = F(1,20)
    print(f"Excess alarm ratio at 5% false positives >= {float((switched-baseline)/(ordinary-baseline)):.8f}.")
    print(f"At example intensity the decisions give switch {baseline+q*(switched-baseline):.8f}, ordinary <= {baseline+q*(ordinary-baseline):.8f}.")
    for reset in (0.,.01,.08):
        for rate in (.005,.03,.15):
            def mismatch(t):
                p = 1-(1-reset)*exp(-rate*t)
                return 2*p*(1-p)
            def occupied(t):
                return (1-sqrt(1-2*mismatch(t)))/2
            assert abs(log((1-occupied(0))/(1-occupied(1)))-rate) < 1e-14
    # Independent Pauli-vector identity for nonparallel calibrated qubit gates.
    for angle_a in (.01,.32,.8,1.1):
        for angle_b in (.04,.5,1.37):
            for dot in (-.94,-.31,0.,.47,.83):
                sw = sin(angle_a)**2*sin(angle_b)**2*(1-dot**2)
                relative_trace = cos(angle_a)*cos(angle_b)+sin(angle_a)*sin(angle_b)*dot
                echo = 1-relative_trace**2
                in_plane_norm = (cos(angle_a)*sin(angle_b))**2+(sin(angle_a)*cos(angle_b))**2
                in_plane_norm -= 2*cos(angle_a)*sin(angle_b)*sin(angle_a)*cos(angle_b)*dot
                assert abs(echo-sw-in_plane_norm) < 1e-14 and echo+1e-14 >= sw
    for h in (.1,.56,.9):
        for equilibrium in (.04,.44,.9):
            for rate in (.013,.12,1.25):
                amp = (1-h)*equilibrium+h*(1-equilibrium)
                q1, q2 = (amp*(1-exp(-rate*i)) for i in (1,2))
                assert abs(-log(q2/q1-1)-rate) < 1e-12
    print("Reset contamination, two-lag rates, and 60 calibrated qubit pulse comparisons passed.")
