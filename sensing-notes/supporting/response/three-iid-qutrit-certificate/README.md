# Three ordinary uses of the same qutrit channel

At the most informative mixing probability, the optimal ordinary receiver identifies the handedness with **between 61.38352% and 61.38417% success**. A two-history switch reaches **62.5%** and a coherent superposition of three cyclic orders reaches **64.43376%**. All three receivers use three forward contacts. The ordinary interval includes all chronological receivers with unrestricted ancillas, intermediate quantum operations and measurements.

## Experiment

Draw one hidden Haar frame \(H\in U(3)\) and hold it throughout the three calls. In each call independently, the device applies \(HZH^\dagger\) with probability \(p\) or \(HX^hH^\dagger\) with probability \(1-p\), with qutrit clock \(Z\), shift \(X\), and unknown sign \(h=\pm1\) of equal prior probability. The public interface supplies the forward channel. All readouts average over the hidden frame and branch draws. The following bounds concern one three-contact packet.

Let \(\Delta\) be the difference between the unnormalized Choi operators for the two signs, **conditioned on exactly one of the three draws being the shift**, with its position uniform. Swapping the names of clock and shift reverses handedness up to a common change of frame. The all-equal words have a common Haar law. The complete difference is therefore \(3p(1-p)(2p-1)\Delta\). Its multiplier has maximum absolute value \(1/(2\sqrt3)\) at \(p=(3\pm\sqrt3)/6\).

## Lower and upper witnesses

Write the six legs in chronological input, output order. The sum of the two measurement outcomes of a normalized tester has the form \(D=X_5\otimes I_6\), with \(\operatorname{Tr}_5 X_5=X_3\otimes I_4\) and \(\operatorname{Tr}_3 X_3=\rho_1\otimes I_2\). Here \(\rho_1\) is the first input marginal. For outcome difference \(Q\) the conditions \(D\pm Q\succeq0\) give two physical effects \((D\pm Q)/2\). The attained conditional trace distance is \(\operatorname{Tr}(Q\Delta)/2\). The archived tester uses \(\rho_1=I_1/3\) and achieves **0.7886737312**.

For the converse, take Hermitian matrices satisfying

\[
Y\succeq\pm\Delta,\qquad B\otimes I_5\succeq\operatorname{Tr}_6Y,\qquad A\otimes I_3\succeq\operatorname{Tr}_4B,\qquad tI_1\succeq\operatorname{Tr}_2A.
\]

Applying the first inequality separately to the two positive measurement effects gives \(\operatorname{Tr}(Q\Delta)\le\operatorname{Tr}(DY)\). Applying the three remaining inequalities and the tester normalization gives \(\operatorname{Tr}(DY)\le t\). The archived matrices give **\(t/2<0.788717899\)** for every chronological tester. At optimal \(p\) the ordinary equal-prior success is \(1/2+D_{\rm cond}/(4\sqrt3)\), which gives the interval above. Numerical optimization suggests \(D_{\rm cond}=(1+1/\sqrt3)/2\). The certified interval suffices for both switch comparisons.

## Reproducing the certificate

Run `python check.py` with NumPy and SciPy installed. The checker reconstructs \(\Delta=i\sqrt3 M/720\) from the raw kick matrices, loads rounded integer witnesses, and checks each normalization, partial trace and objective. To certify each positive matrix it computes candidate triangular factors numerically, rounds their entries to integers, and verifies that the remaining Hermitian matrix is strictly diagonally dominant with a positive diagonal using exact Python integers. The checks also verify every entry connecting disjoint charge blocks is zero. The witnesses require 330 KiB compressed. [Checker](check.py) · [Integer witnesses](witnesses.npz) · [Exact Haar projection](../check_three_kick_parallel.py)
