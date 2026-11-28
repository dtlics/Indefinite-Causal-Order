# Three positive dwell times give a chronological receiver a higher success rate

A definite-order receiver identifies the direction of Poisson jumps with at least **61.77957%** success when its three clock contacts have mean jump counts \(0.4746,\ 0.1200,\ 0.0100\), in that order. The three-route cyclic receiver reaches at most **61.65596%** at any allocation or total exposure. The ordinary receiver therefore gains at least **0.1236 percentage points** in single-packet success. All three contacts have nonzero dwell. The equal-duration advantage depends on the requirement that the three calls implement the same channel. [Equal-duration experiment](../../02-open-systems/poisson-qutrit-noise.md)

## Matched resources

Contact \(j\) applies \(HZ X^{hN_j}H^\dagger\), with \(Z|k\rangle=e^{2\pi ik/3}|k\rangle\), \(X|k\rangle=|k+1\bmod3\rangle\), an unknown common Haar-distributed qutrit frame \(H\), and independent \(N_j\sim{\rm Poisson}(\ell_j)\). The direction \(h=\pm1\) has equal prior probabilities. Each receiver uses each of the three forward clock contacts once and has no access to jump labels. The paid exposure is \(\mu=\ell_1+\ell_2+\ell_3\). The ordinary receiver can use coherent quantum memory between contacts. A random common basis change by the receiver makes its average success hold for any fixed \(H\) as well.

The cyclic receiver reads \(h(N_1+N_2+N_3)\bmod3\). The total variation distance of its two output laws and its global maximum are

\[
D_{\rm cyc}(\mu)=\frac{2}{\sqrt3}e^{-3\mu/2}\left|\sin\frac{\sqrt3\mu}{2}\right|,\qquad
\max_{\mu\ge0}D_{\rm cyc}=\frac{e^{-\pi/(2\sqrt3)}}{\sqrt3}=0.2331190932\ldots .
\]

The maximum occurs at \(\mu=\pi/(3\sqrt3)\). At the ordinary receiver’s exposure \(\mu=0.6046\), the same upper bound applies. This comparison concerns the three cyclic routes and their residue readout. The optimum over all coherent-order receivers with adjustable dwell remains open.

## Reproduce the ordinary receiver

The integer fixture specifies a binary three-contact measurement with outcomes \(T_\pm=(X_0\otimes I_3\pm iS)/(2L)\), \(L=10{,}800{,}000{,}000\). The ordering of the tensor factors is input then output for each chronological contact. The checker verifies positivity and both partial-trace conditions that realize this measurement with a causally ordered quantum circuit. It uses integer arithmetic to certify positivity after a floating-point Cholesky factorization proposes trial factors.

For the success calculation, the checker enumerates all 27 triples of jump residues. Three equal residues carry zero signed signal. With two residues equal, the remaining contact’s position labels one of three signed operators. For three distinct residues the permutation parity supplies the sign of a fourth operator. The checker reconstructs the Haar averages of all four operators and verifies them against every permutation moment on six qutrit factors. It bounds the Poisson truncation error in decision contrast by \(12/17!\). The resulting ordinary decision contrast is greater than \(0.23559158806\), giving the success bound above by \(P=(1+D)/2\).

Save the verifier and fixture together and run **python check_positive_dwell_schedule.py** with NumPy installed. The computation takes about three seconds and needs no optimizer. A separate singlet circuit gives an exact ordinary match at a schedule admitting two zero-duration contacts. [Verifier](check_positive_dwell_schedule.py) · [Integer fixture, 192 KiB](positive-dwell-witness.npz) · [Singlet receiver](singlet-clock-receiver.md)
