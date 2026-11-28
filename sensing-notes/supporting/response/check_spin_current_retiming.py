"""Apply the certified chronological tester to the higher-drive specimen."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path

import numpy as np
from check_spin_current_confidence import (
    ROOT, causal_and_covariant, cos_interval, counts_success,
    exponential_decay, minus, payoff_tables, plus, point,
    rounded, sin_interval, times,
)


def high_drive(t, direction):
    # With fixed-window sinc >= .999, every centered window of shorter
    # duration has integrated relative drive in [.999,1] as sinc decreases.
    phase = times(times(ROOT,point(t/2)), (F(".999"), F(1)))
    base, empty = exponential_decay(3*t/2), exponential_decay(t)
    c, s = cos_interval(phase), sin_interval(phase)
    even = minus(point(1), times(base,c))
    odd = times(ROOT, times(base,s))
    p0 = times(point(F(1,3)), plus(point(1),times(point(2),times(base,c))))
    p1, p2 = (times(point(F(1,3)),z) for z in (plus(even,odd),minus(even,odd)))
    if direction < 0:
        p1, p2 = p2, p1
    return [rounded((max(lo,F(0)), min(hi,F(1)))) for lo,hi in (empty,minus(p0,empty),p1,p2)]


def main():
    with np.load(Path(__file__).with_name("spin-current-confidence-tester.npz"),allow_pickle=False) as data:
        x, re, im = (data[k].astype(np.int64) for k in ("X","Ere","Eim"))
    causal_and_covariant(x,re,im)
    cells = [times(a,b) for a,b in product(high_drive(F(".38"),1),high_drive(F(".002"),-1))]
    probs = [tuple(sum(v) for v in zip(*(times(w,g) for w,g in zip(cells,t)))) for t in payoff_tables(re,im)]
    for threshold, n in ((F(".90"),21), (F(".95"),33), (F(".99"),65)):
        low = counts_success(n,probs[0][0],probs[1][1])
        assert low > threshold
        print(f"Threshold {float(threshold):.2f}: {n} pairs suffice, success >= {float(low):.9f}")


if __name__ == "__main__":
    main()
