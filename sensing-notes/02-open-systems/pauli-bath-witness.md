# Distinguishing a relaxing spin from classical magnetic noise with two contacts

A completely unpolarized spin with ordinary isotropic Markov relaxation already gives a two-contact sensing separation. Its two couplings are fixed laboratory axes. An explicit classical magnetic field has the same noise spectra and reproduces **every ordinary two-contact experiment exactly**, even for long pulses with time-resolved control of the meter. A superposition of the two orders distinguishes the spin from that field. It also distinguishes the spin from a much larger class whose only calibration data are its auto- and cross-spectra.

With contiguous rectangular pulses lasting 0.2 correlation times each, one attempt gives **at least 81.56% equal-prior success against every noninvasive real classical field with these spectra**. At 90% interferometer visibility and 80% retained attempts it still gives **72.72%**. This example pays for both finite pulse widths. A conventional third visit exposes the same spin backaction. The experimental question is whether a single encounter with each coupling is a real constraint for the specimen. [Finite spin–noise model with precession](quantum-spin-noise.md) · [Direct finite-pulse calculation](check_pauli_bath.py)

## The spin and its classical comparison

The quantum specimen is a spin in $I/2$, with no resolved free precession, obeying $\dot\rho=\lambda[(I/2)\operatorname{Tr}\rho-\rho]$ between and during pulses. Ports couple to $X$ and $Z$. A realization of this semigroup applies independent Poisson jumps by $X,Y,Z$, each at rate $\lambda/4$. The jump record can be used to calculate the experiment without giving the receiver access to the spin. In the interaction picture of such a trajectory, the port operators are $s_A(t)X$ and $s_B(t)Z$. A jump flips the sign of each Pauli it anticommutes with. Both ports have symmetrized autocorrelation $R(t)=e^{-\lambda |t|}$, and their cross-correlations vanish.

The classical comparison starts with independent uniform signs $\xi_A,\xi_B$ and runs the same jump law. The port signals are $\xi_A s_A(t),\xi_B s_B(t)$. Together they form a stationary four-state Markov chain that jumps from any sign pair to each of the other three at rate $\lambda/4$. Both power spectra and both cross-spectra match the spin at all frequencies. These fields are exogenous, so interrogating them does not alter future values.

For a fixed jump record an entire encounter with one axis, including time-dependent meter control, has the form $I\otimes M_0+X\otimes M_1$ or $I\otimes N_0+Z\otimes N_1$. Its classical version replaces $X,Z$ by $\xi_A,\xi_B$. Expand the ket and bra histories of any chronological protocol. The tracial spin average vanishes unless the total number of each label is even, just as the classical initial sign average does. If both labels occur twice, their signs agree because the two histories traverse the same order. Only opposite full orders can cross one $X$ and one $Z$ and generate a minus sign. Therefore every ordinary output distribution agrees with this classical specimen, including coherent bypasses, intermediate feedback, arbitrary ancillas and correlations of meters across fresh specimens. Each chronological branch can encounter each named port once. The comparison also holds for classically randomized order. Exposing a third contact with the same spin changes the experiment.

## What the two orders measure

Two brief unconditional kicks of area $\pi/2$ apply the named Pauli up to a phase. For lag $\tau$ the quantum and classical order coherences are respectively $-e^{-\lambda\tau}$ and $+e^{-\lambda\tau}$. A Pauli jump between the kicks flips their product sign if it is $X$ or $Z$. The $Y$ jump flips both signs, preserving the product. Dark means spin, bright means classical. At $\lambda\tau=0.1$, success is **95.24% under each of the two specified hypotheses**. Measuring $X$, applying the $Z$ kick and measuring $X$ again is a three-contact chronological experiment with the same success at this lag. It can use two projective Ramsey readouts with area $\pi/4$ each and a middle pulse of area $\pi/2$, matching the total pulse area of the switch in the short-pulse limit.

For finite widths use adjacent rectangles of length $w$ and area $g=\pi/2$. A route-independent bath acts on the same spin through both histories. In the early interval the off-diagonal order block $K$, normalized to have initial trace one, satisfies

$$
\frac{dK}{ds}=-ig(XK-KZ)+x[(I/2)\operatorname{Tr}K-K],\qquad K(0)=I/2,\qquad x=\lambda w .
$$

Here $s$ runs from zero to one in each rectangle. Exchange $X,Z$ for the late interval. The dark probability of the spin is $(1-\operatorname{Re}\operatorname{Tr}K_{\rm final})/2$. The same likelihood can be obtained by averaging Poisson jump histories.

For **any** real classical field with the calibrated symmetrized spectra, its route phase difference is $d=g(\bar A_1-\bar A_2-\bar B_1+\bar B_2)$ up to sign. Bars are rectangular averages. Write $R_0=2(x-1+e^{-x})/x^2$, $R_1=(1-e^{-x})^2/x^2$ for the variance and adjacent covariance of a filtered record. The specified spectra fix $\mathbb E d^2=\pi^2(R_0-R_1)$. Concavity of $\sin^2(\sqrt z/2)$ up to $z=\pi^2$, and its constant-one upper extension, yield $p_{\rm dark,C}\le\sin^2[\min(\pi,\sqrt{\mathbb E d^2})/2]$. This remains true for non-Gaussian fields and any higher-order dependence between the two ports.

| $\lambda w$ | Pulse amplitude $g/(w\lambda)$ | Spin dark probability | Maximum classical dark probability from the bound | Guaranteed one-attempt success | At 80% throughput and 90% visibility |
|---:|---:|---:|---:|---:|---:|
| 0.10 | 15.71 | 0.94123 | 0.14510 | 89.80% | 78.66% |
| 0.20 | 7.85 | 0.88929 | 0.25806 | 81.56% | 72.72% |
| 0.30 | 5.24 | 0.84330 | 0.34677 | 74.82% | 67.87% |

Success averages equally over the spin and any chosen classical member. The table minimizes that average over the allowed classical class. An erasure gives a fair guess and independent contrast loss multiplies the fringe. For a direct conservative check, no environmental jump in either rectangle has probability $e^{-3x/2}$, and then the spin certainly gives dark. Using only that event at $x=0.2$ still guarantees 67.37% success with the stated losses. The verifier evaluates the finite-time matrix exponential, the explicit four-state null and the spectral ceiling. [Calculations](check_pauli_bath.py)

### How much classical noise calibration is necessary?

Only the second moment of the **filtered phase difference** enters the classical bound. For 80% throughput and 90% visibility, a one-attempt success of two-thirds is guaranteed whenever $\mathbb E d^2\le 4\arcsin^2\sqrt{p_{\rm dark,Q}-1/(3\cdot0.72)}$ at the stated spin operating point. At $\lambda w=0.2$ this permits 2.02467 radians squared, compared with the nominal 1.13574. The certified separation tolerates a **78% increase** in this upper bound.

At $\lambda w=0.1$ even the cross-spectrum can be unknown. Suppose each port separately obeys $\mathbb E(\bar A_1-\bar A_2)^2,\ \mathbb E(\bar B_1-\bar B_2)^2\le 2(R_0-R_1)$. The triangle inequality in mean square gives $\mathbb E d^2\le 2\pi^2(R_0-R_1)$ for arbitrary dependence between ports. The same receiver then achieves **at least 73.96%** one-attempt equal-prior success with the stated losses. The four-state process belongs to this larger null, so the ordinary worst-case comparison remains exactly at chance. Estimating these two variance bounds during a calibration stage would require charging for the calibration readings.

## What an experiment would need

A small residual precession can be included while keeping the classical cross-spectrum matched. For two contiguous rectangles with $\lambda w=0.1$ and a residual frequency $|\Omega|=0.1\lambda$, a rotating four-state classical chain supplies the comparison. For that specified pair, the switch succeeds at least **93.15%** and the ordinary two-contact receiver at most **51.00%** in one trial. Those figures use ideal visibility. The bounds charge detuning over the full pulse duration and the supplement gives an independent finite-width solution. [Exact pulse and residual-field analysis](../supporting/pauli-bath/finite-width.md)

The interferometer must select between two fixed couplings on the same physical spin without leaving an order record in its drive environment. The shared spin carries memory between the two visits. A switch built from two independent reduced channels on the meter would describe a different apparatus. A fresh spin, or a genuine reset, is required for each repeat of the two-contact comparison. A persistent addressed spin usually permits the third-pulse measurement. The classical test also presumes calibrated spectra and a field that is unaffected by the receiver. A responsive classical spin or an order-dependent drive can give a different signal. Calibration is additional work if the spectra are unknown before sensing.

Experiments have resolved higher-order noise from a single nuclear spin using conventional sequential weak measurements. Liquid-state NMR has simulated a qubit depolarizing channel. Those results support the separate sensing and bath ingredients. Neither establishes an operational two-encounter limit or a routed two-window measurement of this model. [Single-nuclear-spin spectroscopy](https://doi.org/10.1038/s41467-022-32610-8) · [NMR simulation of a depolarizing channel](https://doi.org/10.1103/PhysRevA.96.062303)
