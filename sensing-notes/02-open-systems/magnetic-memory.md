# Magnetic memory invisible to a power spectrum

A magnetic field can have Gaussian samples and a flat measured power spectrum while its direction retains a precession frequency and a reset time. In the model below, a quantum switch extracts both parameters from fourth-order correlations. When precession is absent, it gives **at least 36.98% more local Fisher information about the reset rate per unit acquisition time** than the ordered benchmark, even after allowing the conventional experiment to choose its lag.

## What the spin senses

At each sampled time \(k\), write the field as \(B_k=s_kR_kn_k\). Its polarity \(s_k\) is a fresh fair sign. Its magnitude \(R_k\) is drawn independently from the Maxwell distribution with component scale \(\sigma\). Between Poisson resets at rate \(r\), the unit vector \(n_k\) precesses along a great circle at frequency \(\omega\). A reset draws a new isotropic frame.

Each field sample has distribution \(N(0,\sigma^2 I)\). Independent polarities make the covariance at distinct times vanish. Squaring the dot product removes the polarities and preserves the angular memory. For distinct samples separated by \(L\), the normalized connected fourth moment is

\[
C_4(L)=\frac{\mathbb E[(B_0\cdot B_L)^2]-3\sigma^4}{6\sigma^4}
=e^{-rL}\left[\frac14+\frac34\cos(2\omega L)\right].
\]

Expose a spin for time \(\tau\) to each held field. At pulse scale \(|\gamma|\tau\sigma=1\), averaging over the unobserved sign and magnitude implements complete dephasing along the held axis. With probability \(e^{-rL}\) the axis has rotated by \(\omega L\) without a reset. Otherwise the axes are independent and their mean squared sine is \(2/3\). Thus the spin samples

\[
t(L)=e^{-rL}\sin^2(\omega L)+\frac23(1-e^{-rL}),\qquad C_4(L)=1-\tfrac32t(L).
\]

A Bell-pair probe and a joint readout of the target, reference and order control achieve Fisher information \(F_t=1/[2t(2-t)]\) per completed pair. The advantage concerns estimation from a series of such measurements. For equal-prior discrimination between two specified \(t\)'s on just one pair, an ordinary Bell-return measurement already matches the switch's total variation distance. [Angular response and derivation](../supporting/aa-noise/memory/fourth.tex)

## Two lags resolve frequency and reset rate

Take equal numbers of independent pairs at lags \(\Delta\) and \(2\Delta\). At the operating point \(z=(\omega\Delta,r\Delta)=(\pi/24,0.1)\), the two measured coordinates are \(0.078858\) and \(0.175691\). The determinant of their Jacobian with respect to \(z\) is \(-0.251295\), so changes in frequency and reset rate give locally distinguishable responses. The switch information matrix per pair is

\[
F_z=\begin{pmatrix}0.61335&0.85425\\0.85425&1.32227\end{pmatrix}.
\]

For this allocation and operating point, the certified fixed-order information in every parameter direction is bounded above by the corresponding switch information divided by \(1.2965\). The comparison allows quantum memory between fresh pairs and a predetermined lag and order schedule. The frequency still has global aliases.

An uncertain pulse scale can be measured in the same acquisition. At the separate point \(z=(0.05,0.005)\), spending 7% of pairs on ordinary Bell calibration and 93% on the switched readout retains a factor above \(1.124\) in every direction against the same two-lag ordered design with known pulse scale. Both exposures in each calibration pair count. [Pulse calibration and nuisance-parameter calculation](../supporting/aa-noise/memory/pulse_scale.md)

## Precision when waiting costs time

With \(\omega=0\), write \(p=e^{-rL}\) for the probability of no reset. The switch gives \(F_p=1/[2(2+p)(1-p)]\). Let \(H\) be the combined exposure, routing and readout overhead for one pair, so each serial trial costs \(L+H\). Around \(r=r_0\), take \(r_0H=0.1\) and choose \(L=\log(5/4)/r_0\). In units of information rate multiplied by \(r_0\), the switch achieves **0.0880512**. The certified ordered ceiling is **0.0642752** over all nonnegative lags and predetermined mixtures of lags. The lag stays fixed when taking the local derivative. Unknown \(r_0\) requires a preliminary estimate, and pipelined acquisition would change the waiting cost. [All-lag bound and time accounting](../supporting/aa-noise/memory/lag_rate.md)

## Physical access and reproduction

The experiment requires access to the **same two held field samples in either order**. Two chronological visits to a freely evolving field do not supply these two routes. Stationary spatial cells could implement a spatial analogue, where the parameters are a wave number and a correlation length. A quantum bath additionally requires a model of how both visits change its state in each order. If either experiment receives the full classical vector-field records, it can estimate \(C_4\) directly by averaging squared dot products. Higher-order noise spectroscopy with conventional controlled qubits is already experimentally established. [Superconducting-qubit experiment](https://doi.org/10.1038/s41467-019-11699-4)

From this note's directory, run the standard-library Python check to reproduce the two-lag matrix, pulse-calibration inequality and optimized-time comparison. [Reproduction script](../supporting/aa-noise/memory/check_fourth.py)

~~~sh
python ../supporting/aa-noise/memory/check_fourth.py
~~~
