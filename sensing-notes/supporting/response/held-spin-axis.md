# What changes when the magnetic axis persists for four contacts?

A chronological receiver reaches **95% success after 32 blocks**, or 64 pairs of sensing windows, when the same magnetic axis persists for two consecutive pairs. The switched receiver that measures the route quadrature and total spin takes **36 blocks**, or 72 pairs. Both receivers have the same windows and encounter independent reservoir events. The ordinary receiver stores eight spin-one systems and measures them jointly once per block. These are numerical results for specified measurements. [Fixed-window model and fresh-axis bounds](../../01-waveforms/spin-current-fixed-window-confidence.md)

| Target accuracy | Ordinary blocks | Success at that count | Switched blocks | Success at that count |
|---:|---:|---:|---:|---:|
| 90% | 20 | 90.465% | 22 | 90.200% |
| 95% | 32 | 95.096% | 36 | 95.083% |
| 99% | 64 | 99.031% | 72 | 99.027% |

Each block has four consecutive contacts with signed mean jump counts proportional to \((+,-,+,-)\) or its negative. Each window has total mean jump count \(s\tau=0.75\) and integrated drive ratio \(\beta=0.999\). This includes the sinusoidal implementation with strictly positive instantaneous jump rates in the linked model. The magnetic axis has an isotropic orientation, stays fixed for all four contacts and refreshes independently before the next block. The sign of the current persists across blocks. The table counts decisions at complete block boundaries. The switched readout can also stop after an odd number of pairs and reaches 99% at 143 pairs. At \(\beta=1\), an alternating drive with one-way jumps gives the same complete-block counts.

## What the ordinary receiver measures

Prepare four spin singlets, each consisting of a probe and a reference. Send one probe through each contact in chronological order and retain all four references. At the nominal magnetic axis the output from one contact and its reference is the normalized Choi state \(J_h\), where \(h\) specifies the signed bias in that window. In a block, let

\[
 B_h=J_h\otimes J_{-h}\otimes J_h\otimes J_{-h}.
\]

An unknown rotation acts identically on all eight output spins. The states available for discrimination are therefore the common rotation averages of \(B_+\) and \(B_-\). The receiver measures total spin \(J\) and retains the quantum information in the different ways of coupling eight spin-one systems to that same \(J\). If \(V_{JM}\) embeds those coupling states at magnetic quantum number \(M\), their unnormalized density matrix is

\[
 A_{h,J}=\sum_{M=-J}^{J}V_{JM}^\dagger B_hV_{JM}.
\]

This measurement needs no estimate of the axis direction. It uses the correlations that a common axis leaves between the two pairs. In fact its outcome probabilities are identical for every orientation of that axis. The stated score probabilities therefore also hold when successive blocks' axes are correlated or chosen deterministically, provided the orientation stays fixed within each block and the reservoir records follow the stated independent laws. The best single-block decision for this preparation succeeds with **61.654%**, compared with **60.355%** for the switched quadrature and spin readout.

For the repeated-block decision in the table, write \(A=A_{+,J}\) and \(B=A_{-,J}\). Within each total-spin outcome, measure in the eigenbasis of

\[
 A^{-1/2}\bigl(A^{1/2} B A^{1/2}\bigr)^{1/2}A^{-1/2},
\]

using the common support of the states. This is the Fuchs–Caves measurement. For an outcome with conditional likelihoods \(p,q\) including its sector weight, keep the integer nearest to \(20\log(p/q)\). Sum these integers over independent blocks, report the sign and split ties equally. Randomizing between this measurement and its complex conjugate with reversed scores makes its two error probabilities equal. Only the scores need to survive between blocks. [Fuchs and Caves](https://arxiv.org/abs/quant-ph/9604001)

The switched comparison uses the same singlet preparation and the sector-resolved route \(Y\) readout specified for each pair in the fixed-window result. This readout is rotation invariant, so its outcome probabilities are independent of the actual axis even when the axis persists across pairs. The table uses its optimal classical decision from those outcomes. A switched receiver storing both packets' target and control outputs could make a different collective measurement. Its optimal performance with a held axis remains open here.

The standalone verifier builds the spin-coupling bases, constructs the four-contact states, and convolves the ordinary scores. It computes the switched decision directly from the two signed sector margins. The linear algebra and probability recursion use floating-point arithmetic. Implementing the eight-spin measurement, and measuring how long the axis actually persists, are additional experimental requirements. [Numerical verifier](check_held_spin_axis.py)
