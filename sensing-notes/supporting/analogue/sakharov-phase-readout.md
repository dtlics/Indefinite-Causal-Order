# Reading a particle-pair phase from a density image

In a model of analogue cosmic expansion, one appropriately timed density image extracts **all the local quantum Fisher information** about the phase of a pure, spontaneously produced momentum pair. A conventional circuit also reproduces the entire vacuum-input output of a switch between the expansion and a passive propagation interval. These results specify two benchmarks for a proposed switch experiment on an expanding quantum fluid.

The laboratory observable is established. Viermann and colleagues used Sakharov oscillations in a two-dimensional Bose condensate to extract the amplitude and phase of particle production. A separate fluid-of-light experiment measured a density structure factor after two interaction quenches and observed interference between the pairs they produced. In a superconducting circuit, the dynamical Casimir experiment of Wilson and colleagues detected two-mode squeezing in the emitted radiation. The precision values below are calculations for a homogeneous Gaussian mode pair with calibrated gain. [Expanding condensate](https://www.nature.com/articles/s41586-022-05313-9) · [Fluid-of-light structure factor](https://doi.org/10.1038/s41467-022-30603-1) · [Circuit dynamical Casimir effect](https://doi.org/10.1038/nature10561)

## Information per independent momentum pair

Let \(a,b\) denote opposite nonzero momenta \(+k,-k\) at frequency \(\omega\). An ideal expansion of the vacuum gives

\[
|\psi_\phi\rangle=\frac1{\sqrt{1+n}}\sum_{j=0}^{\infty}
 \left(\sqrt{\frac n{1+n}}e^{i\phi}\right)^j|j,j\rangle ,
\]

where \(n=|\beta_k|^2\) is the mean number of spontaneously created pairs and \(\phi=\arg\langle ab\rangle\) is their phase relative to the hold clock. The phase generator is the number \(j\) of pairs. Its geometric variance gives \(F_Q=4n(n+1)\). Both quasiparticles together carry mean excitation energy \(2\hbar\omega n\).

After a hold \(t\), calibrate the complex density Fourier coefficient to \(Z_t=e^{-i\omega t}a+e^{i\omega t}b^\dagger\). Its real and imaginary parts commute since \([Z_t,Z_t^\dagger]=0\). For this centered Gaussian state, one image gives a circular complex normal sample with variance

\[
S(t)=\mathbb E|Z_t|^2=A+B\cos(\phi-2\omega t),\qquad
A=1+2n,\quad B=2\sqrt{n(n+1)}.
\]

The vacuum variance is one. The power \(|Z_t|^2\) has an exponential distribution with mean \(S\) and contains all the information in this sample. The two opposite Fourier pixels are complex conjugates of the same real density image. Counting this pair once gives \(F_{\rm image}=(\partial_\phi S/S)^2\). For a calibrated phase neighborhood choose \(\cos(\phi-2\omega t)=-B/A\). The maximum \(B^2/(A^2-B^2)=4n(n+1)\) saturates the pure-state quantum limit. One fixed hold cannot resolve a full unknown phase on the circle. Distinct holds can calibrate the phase and strength before a local precision measurement.

## Thermal preparation, symmetric loss and a finite decision

Let each incoming mode have independent thermal occupation \(n_T\), and let both outgoing modes experience quantum-limited pure loss of power transmissivity \(\eta\) before imaging. Writing \(K=2n_T+1\), the measured coefficients and two precision bounds become

\[
\begin{aligned}
A&=1-\eta+\eta K(1+2n), & B&=2\eta K\sqrt{n(n+1)},\\
\nu^2&=A^2-B^2, & F_{\rm image}^{\rm max}&=\frac{B^2}{\nu^2},
&F_Q^{\rm out}&=\frac{2B^2}{\nu^2+1}.
\end{aligned}
\]

Here \(F_Q^{\rm out}\) uses both surviving modes and excludes the loss environment. To obtain it, express the output as a two-mode squeezed thermal state with effective occupation \((\nu-1)/2\) in each mode and \(\sinh(2r_{\rm eff})=B/\nu\). In its thermal eigenbasis the conjugated number generator connects \((j,k)\) to \((j+1,k+1)\) with squared matrix element \((B/2\nu)^2(j+1)(k+1)\). Summing the spectral formula for quantum Fisher information gives the expression above. With vacuum input and equal loss, \(\nu^2=1+4\eta(1-\eta)n\). The optimum density measurement therefore retains a fraction \((\nu^2+1)/(2\nu^2)\) of the accessible output information when \(B>0\). Actual imaging transfer functions, background fluctuations and correlations between momenta require calibration before applying these numbers. [Thermal noise and loss in condensate pair production](https://doi.org/10.1103/PhysRevD.110.125023)

| Spontaneous pairs \(n\) | Thermal occupation per mode \(n_T\) | Transmissivity \(\eta\) | Image information per pair of modes | Output quantum information per pair of modes |
|---:|---:|---:|---:|---:|
| 0.50 | 0 | 1.00 | 3.0000 | 3.0000 |
| 0.50 | 0 | 0.80 | 1.4545 | 1.6552 |
| 0.50 | 0.25 | 0.80 | 1.7705 | 2.5116 |

For the last row consider two calibrated phases \(\phi_0\pm\pi/6\). Choose the hold from \(\cos(\phi_0-2\omega t)=-B\cos(\pi/6)/A\), which maximizes the ratio of the candidate variances. The larger variance is 3.48342 times the smaller one. Sum the powers from eight independent images of this same mode pair and report the larger-variance hypothesis when the sum exceeds 13.43205 times the smaller variance. The sum has a gamma distribution under either hypothesis. Its two conditional errors are **4.302% each**. Thermal stimulation in this example produces a mean increase of 1.5 quasiparticles per image across the two modes, taking the total from 0.5 before expansion to 2 before loss. Pump consumption and atom-imaging damage require separate apparatus measurements. [Numerical checks and decision threshold](check_sakharov_phase_readout.py)

## A passive dwell can be routed in definite order

Now treat the expansion \(U\) and the passive dwell \(R\) as two unknown devices, each used once. Assume the whole input target is vacuum and \(R|0\rangle=e^{i\gamma}|0\rangle\). The two switched histories on the target are \(RU|0\rangle\) and \(UR|0\rangle=e^{i\gamma}U|0\rangle\). A definite-order receiver can produce these amplitudes on an unknown logical order qubit, including one entangled with other data.

1. Apply \(U\) to the target, with a second, mode-matched register in vacuum.
2. Conditional on the logical bit, swap the two registers or leave them in place. Apply \(R\) once to the selected port.
3. Undo the controlled swap. The spare returns to vacuum in both histories, including the correct relative phase \(e^{i\gamma}\).

The circuit uses one expansion, one dwell and vacuum in the spare. The occupation entering each physical device matches that of the corresponding switched branch. A parameter-dependent vacuum phase is retained by sending the spare through the same device. Coherent storage, a mode-matched spare and controlled swaps across all relevant modes are real hardware requirements. For a passive frequency-diagonal dwell and a thermal mixture diagonal in the joint number basis, a nondemolition input number record and a spare prepared with the same occupation give the same construction conditional on that record. This extension consumes the spare's thermal excitation and assumes no coherent reference to the initial mixture.

For free propagation on a vacuum-produced pair, the order-only interference is a characteristic function of the pair number, \(\sum_j p_j e^{-2ij\omega t}\), up to the sign convention for the route. It is independent of the pair phase \(\phi\). A density measurement of the output modes directly accesses the coherence between neighboring values of \(j\). The routing identity addresses one active expansion paired with a vacuum-preserving unitary. Two active expansion episodes, a dissipative dwell with environmental records, or a target whose modes cannot be stored require their own comparison. [Two active squeezing stages](../../03-models/pump-phase-chirality.md)
