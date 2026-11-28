# How little light must a polarization specimen absorb?

Suppose a fragile specimen has one of two calibrated responses \(T_0,T_1\) on the collected optical modes. They can rotate polarization, shift phase and absorb differently along different axes. **For any two strictly contractive passive response matrices, an ordinary optical feedback network attains the least possible expected number of absorbed photons for a prescribed binary decision.** The lower bound also applies to a switch of repeatable forward sample contacts, with arbitrary quantum memory. The construction uses a single heralded photon at a time and repeats after absorption. It prices damage to the specimen. Narrowband illumination, a stable response on revisits and an unbounded number of possible passes are substantive resources.

For example, take a linear dichroic film with amplitude transmissions \(0.95,0.60\) and axis angle either \(+7.5^\circ\) or \(-7.5^\circ\) relative to a known reference. For 90% correct decisions under each hypothesis, the optimum is **6.27722 absorbed photons in expectation**. Raising the larger transmission amplitude to \(0.995\) lowers it to **0.64109**. Fractional counts are averages across repeated complete decisions. Each absorption deposits one photon before a new attempt starts.

## Interface and result

The optical sample is a passive, memoryless, narrowband linear transformation on \(d\) public modes. Unobserved output modes start in vacuum. All sample loss is charged as absorbed light. If light scatters harmlessly out of collection, this model bounds total extinction; the actual damage calculation needs the absorptive coupling separately. Both hypotheses are known numerical matrices, while the true label stays fixed. Assume \(\|T_i\|<1\) and \(T_0\ne T_1\). Known lossless interferometers, bypass rails, ancillas, processing, storage and readout are allowed. The sample remains fixed even after absorption. The cost is the larger of the two expected sample absorption counts \(A_0,A_1\).

Let the probability of reporting hypothesis one be at most \(f\) under zero and at least \(p\) under one, where \(0\le f<p\le1\). Set

\[
D_i=(I-T_i^\dagger T_i)^{1/2},\qquad
M=D_0^{-1}(I-T_0^\dagger T_1)D_1^{-1},\qquad
\kappa=\|M\|_{\rm op}-1,\qquad
B=\sqrt{fp}+\sqrt{(1-f)(1-p)}.
\]

Then the optimum over unlimited visits is

\[
\boxed{\displaystyle\inf\max(A_0,A_1)=\frac{1-B}{\kappa}.}
\]

In particular, perfect identification has cost \(1/\kappa\). A finite target error can save substantial dose. The infimum is attained in the ideal monochromatic scattering model and approached by a sufficiently narrowband pulse and stable feedback. No fixed maximum duration or worst-case photon count is claimed.

Mitchison, Massar and Pironio derived the scalar complex-transparency absorption lower bound and gave variable-angle Zeno strategies for particular cases. Operator-ball Möbius transformations and lossless scattering interconnections are also established. Zanotto, Morichetti and Melloni derived related classical tradeoffs between transmission contrast and insertion loss from Maxwell's equations and studied when resonators can approach their bounds. The calculation here gives a matching receiver for prescribed binary decision errors with general strict Jones matrices and tests a switch against the same resource convention. Priority for the matrix formulation remains unestablished. [Scalar absorption bound](https://arxiv.org/abs/quant-ph/0105098) · [Harris, operator-ball transformations](https://www.ms.uky.edu/~larry/paper.dir/bounded_symmetric_domains.pdf) · [Redheffer, scattering interconnections](https://doi.org/10.1002/sapm19624111) · [Optical actuator loss limits](https://doi.org/10.1002/lpor.201500101)

## Lower bound, including coherent order and variable photon number

One photon enters the sample through an isometry with accessible amplitude \(T_i\) and inaccessible amplitude \(D_i\). Changing the environment output basis does not change the observed process. Use a relative environment unitary \(U\) between hypotheses, chosen as the unitary polar factor of \(M\). Then the one-particle cross overlap is the contraction \(Q=T_0^\dagger T_1+D_0UD_1\), and \(I-Q=D_0(M-U)D_1\). All singular values of \(M\) are at least one, as follows from the defect identity below. Hence \(\|M-U\|=\kappa\).

In a sector with \(n\) photons the corresponding isometry overlap is \(Q^{\otimes n}\) on the symmetric input space. Telescope \(I-Q^{\otimes n}\) as a sum over slots, each containing one \(D_0(M-U)D_1\) and otherwise identities or contractions. Cauchy–Schwarz in each slot and then across slots and photon sectors bounds the absolute change of purification overlap at one visit by

\[
\kappa \sqrt{a_0a_1},\qquad
a_i=\langle {\rm d}\Gamma(D_i^2)\rangle_i .
\]

Here \({\rm d}\Gamma(D_i^2)\) is the sum of the one-photon loss operators over all photons entering that visit. Its expectation is exactly the expected sample absorption. In a bypass rail the operator is zero. This proof holds for inputs correlated with other optical modes, an order qubit, previous observations or arbitrary memory.

Purify the protocol and sum this inequality over visits. Initially the hypotheses have identical accessible preparations; processing between visits preserves purified overlaps. Cauchy–Schwarz over visits gives \(1-|\langle\Psi_0|\Psi_1\rangle|\le\kappa\sqrt{A_0A_1}\). Classical stopping and feedback are included by sending vacuum on stopped branches. For unbounded stopping, truncate after a finite number of steps and take the limit for an almost surely terminating decision with finite expected damage. For the standard quantum switch or an orthogonally controlled permutation, apply the same visit inequality on each route, retaining its label until recombination. The environment gauge belongs to each named port and is the same on its early and late histories. This avoids inserting an artificial time record. The argument covers these physical switch protocols, not every abstract higher-order process.

Any final measurement has classical root affinity at least the overlap modulus of those two purifications. The binary decision requires affinity at most \(B\). Consequently \(\max_i A_i\ge\sqrt{A_0A_1}\ge(1-B)/\kappa\). For a collection of independent known modewise or devicewise response alternatives, use the corresponding coefficient for each visit. The largest coefficient bounds total damage; when either hypothesis can be identified from that single calibrated port, revisiting it suffices to attain the bound. This last statement assumes the two alternatives are known jointly. An unknown reference frame shared by several films is a different statistical problem.

## A conventional receiver that reaches the bound

1. **Null the first candidate.** For a known contraction \(A=T_0\), write \(D_A=(I-A^\dagger A)^{1/2}\) and \(D_{A^*}=(I-AA^\dagger)^{1/2}\). A lossless \(2d\)-mode coupler has block matrix
   \[
   \begin{pmatrix}-A&D_{A^*}\\D_A&A^\dagger\end{pmatrix}.
   \]
   Feed the sample output back to the second input and its second output forward to the sample. The external transformation is
   \[
   S(T)=-A+D_{A^*}T(I-A^\dagger T)^{-1}D_A.
   \]
   Strict contraction makes the inverse a convergent series of forward passes. The \(A^\dagger\) in the coupler is a known setting. The unknown specimen is traversed only forward. The network gives \(S(T_0)=0\). Conservation of optical energy gives \(I-S(T_1)^\dagger S(T_1)=(M^{-1})^\dagger M^{-1}\), either by substitution or by summing the sample loss at the internal field. Thus \(s=\|S(T_1)\|=\sqrt{1-\|M\|^{-2}}\).
2. **Reduce to two opposite scalar amplitudes.** Inject the top right singular mode of \(S(T_1)\) and collect its top left singular mode. These external modes see transmission zero or \(s\). A second lossless scalar feedback coupler transforms \(t\) into \((t-r)/(1-rt)\), with \(r=s/(1+\sqrt{1-s^2})\), to give amplitudes \(-r,+r\). The chosen mode has no leakage into unused external outputs under either hypothesis. All missing energy is absorbed in the specimen, and \(\kappa=2r^2/(1-r^2)\).
3. **Interrogate until a photon returns.** Prepare one photon with amplitudes \(\sqrt{1-e}\) in a lossless reference rail and \(\sqrt e\) in the feedback network. On survival the output is the normalized two-rail state proportional to \(\sqrt{1-e}|R\rangle\pm r\sqrt e|S\rangle\). Its squared norm \(Z=1-e+er^2\) is identical under the two hypotheses. Choose
   \[
   e=\frac{1-B}{(1-B)+(1+B)r^2}.
   \]
   The two normalized surviving states have inner product \(B\). They can therefore be mapped by one known lossless two-mode unitary to vectors with amplitudes \((\sqrt f,\sqrt{1-f})\) and \((\sqrt p,\sqrt{1-p})\). Counting the two outputs gives the required decision probabilities. On a vacuum result, exactly one photon was absorbed, and the receiver retries. Expected absorbed photons under either hypothesis are \((1-Z)/Z=(1-B)/\kappa\). A heralded input and complete detection are assumed.

Long pulses can approximate the stationary scattering transformation. For zero-error discrimination with a finite pulse, state discrimination must use the actual calibrated surviving mode states, including their temporal envelopes. Unambiguous state discrimination is possible for two distinct pure surviving states; its conclusive rate approaches the monochromatic rate as the envelopes narrow. For an amplitude transmission pair \(a=.9,b=.1\) at angles \(\pm22.5^\circ\), an independent finite-pass construction gives a conclusive, damage-free probability of 0.391555 in 134 allowed cycles, with 2.4651 expected sample encounters per launch. The ideal limit is 0.391557. [Finite-pass construction and full passage costs](../supporting/optical-dose/multipass.md)

## If the first absorption destroys the specimen

Suppose an intact specimen is needed after the measurement. Stop at first absorption and credit only a conclusive report produced with the specimen still intact. Allow an untouched but inconclusive outcome. Among the conclusive, undamaged reports, require a false-positive rate at most \(f\) and a hit rate at least \(p\) under the respective hypotheses. The **largest guaranteed probability of making such a report** is

\[
q_*=\frac{\kappa}{\kappa+1-B}=\frac{1}{1+(1-B)/\kappa}.
\]

For an error-free report, \(q_*=1-1/\|M\|\). For the \(.95,.60\) film at \(\pm7.5^\circ\), only 5.99% of specimens can yield an error-free report before first absorption in the worst case. Allowing 10% errors among the reported decisions raises that fraction to 13.74%. Both limits are attained by sending the single balanced photon above and stopping whether it returns or gets absorbed. This result does not require a spare specimen. Mitchison and Massar previously treated absorption-free discrimination of scalar transparent objects. [Scalar absorption-free discrimination](https://arxiv.org/abs/quant-ph/0003140)

For the bound, follow only the branch on which no photon has yet been absorbed. On one visit its \(n\)-photon cross overlap uses \(Q_{\rm s}^{\otimes n}\), where \(Q_{\rm s}=T_0^\dagger T_1\). Telescope \(I-Q_{\rm s}^{\otimes n}\). The term at slot \(j\) factors as \(L_{0j}^\dagger (I\otimes M\otimes I)L_{1j}\), where

\[
L_{ij}=T_i^{\otimes(j-1)}\otimes D_i\otimes I^{\otimes(n-j)},\qquad
\sum_j L_{ij}^\dagger L_{ij}=I-(T_i^\dagger T_i)^{\otimes n}.
\]

The sum on the right charges the probability that **at least one photon** is absorbed during this visit. This also covers simultaneous, entangled illumination. Apply Cauchy–Schwarz across slots, photon sectors, routes and surviving visits. The final subnormalized undamaged branches have cross overlap of modulus at least \(1-\|M\|\sqrt{d_0d_1}\), where \(d_i\) is the probability that the specimen was damaged by the decision time. Let \(c_i\) be the undamaged conclusive probability and \(\gamma_i=1-c_i-d_i\) the untouched inconclusive probability. On the undamaged branch, the measured root affinity is at most \(B\sqrt{c_0c_1}+\sqrt{\gamma_0\gamma_1}\). It follows, writing bars for the equal-weight average over the two hypotheses, that

\[
1\le \|M\|\bar d+B\bar c+\bar\gamma,\qquad
(1-B)\bar c\le\kappa \bar d\le\kappa(1-\bar c).
\]

Thus \(\min_i c_i\le q_*\). The bound also gives the full tradeoff for deliberately sparing some specimens. If a conclusive intact report is needed on a fraction \(q\le q_*\) under each hypothesis, the minimum worst-case probability of any damage is exactly \(q(1-B)/\kappa\). Run the optimal photon with probability \(q/q_*\) and leave the remaining specimens untouched. Allowing abstention, photon bunching or coherent memory cannot further improve the tradeoff in this model. If a rare defect and a common background deserve different probabilities of obtaining an intact report, the two rates can be selected separately. [Complete asymmetric decision region and biased priors](../supporting/optical-dose/intact-decisions.md)

## Perfectly transmitting modes

Finite-dimensional passive samples can have a perfectly transmitting polarization while absorbing its orthogonal partner. Let \(\Delta=T_1-T_0\). The optimal mean absorbed dose tends to zero, and the attainable probability of an error-free undamaged decision tends to one, whenever either

\[
\Delta\ker(I-T_1^\dagger T_1)\ne\{0\},\qquad
\Delta^\dagger\ker(I-T_0T_0^\dagger)\ne\{0\}.
\]

For example, two ideal polarizers with different transparent axes meet this condition. To see why, place a known attenuator of amplitude \(\alpha<1\) after every visit. The two effective matrices are strict contractions. In the defect identity for \(\kappa\), the relevant norm is

\[
\big\|(I-\alpha^2T_0T_0^\dagger)^{-1/2}\,\alpha\Delta\,
              (I-\alpha^2T_1^\dagger T_1)^{-1/2}\big\|.
\]

It diverges as \(\alpha\uparrow1\) under either condition. The added attenuator charges extra damage in the construction, so the same upper bound applies to actual specimen damage. If both expressions vanish, each lossless input direction under one candidate is also lossless under the other with exactly the same output. Indeed, \(T_1x=T_0x\) on the lossless inputs of \(T_1\), and \(T_1^\dagger y=T_0^\dagger y\) on the lossless outputs of \(T_0\). Equality in the contraction norm gives the reverse inclusions. Split off their common lossless isometry. The remaining matrices are strict on the complementary input and output spaces, where the preceding formula applies. A common transparent reference channel can already be supplied externally. The sample still needs to be stable for the passages that approach the limit. In a concrete example, the two candidates transmit orthogonal inputs into the same output. With \(N\) available passages and ideal transmission on each accepted input, the exact optimal error-free intact report probability is \(1-1/(2^{N+1}-1)\). [Finite-passage derivation and optical circuit](../supporting/optical-dose/safe-ray-receiver.md)

## Polarization angles, phase sensing, and apparatus loss

For a real reciprocal film \(T_\theta=R_\theta\operatorname{diag}(a,b)R_\theta^T\), \(0\le b<a<1\), the alternatives \(T_{\pm\theta}\) have

\[
\kappa=\sqrt{1+\frac{(a-b)^2\sin^2(2\theta)}{(1-a^2)(1-b^2)}}-1.
\]

Both principal transmissions enter even though the unknown is an axis angle. With \(b=0.60\), \(\theta=7.5^\circ\), and 90% success, the mean absorbed counts are 6.27722 at \(a=.95\), 1.17082 at \(a=.99\), and 0.64109 at \(a=.995\). A local scalar parameter \(\theta\) of any smooth strict response also obeys a sharp information-per-dose relation,

\[
\sup \frac{F_\theta}{A}
=4\left\|(I-TT^\dagger)^{-1/2}\dot T
                 (I-T^\dagger T)^{-1/2}\right\|_{\rm op}^2.
\]

For the upper bound, expand the finite-overlap inequality using
\(M^\dagger M-I=D_1^{-1}(T_1-T_0)^\dagger(I-T_0T_0^\dagger)^{-1}(T_1-T_0)D_1^{-1}\).
For attainment, null the nominal \(T(\theta_*)\) with the first feedback coupler, send a coherent field into the maximizing right singular mode of \(\dot S\), and homodyne the corresponding output quadrature. At \(\theta_*\), all incident energy is absorbed and \(\dot S=(I-TT^\dagger)^{-1/2}\dot T(I-T^\dagger T)^{-1/2}\). For a scalar sample with survival \(T_{\rm pow}\) and phase unknown, the expression gives \(4T_{\rm pow}/(1-T_{\rm pow})^2\). It gives \(1/[T_{\rm pow}(1-T_{\rm pow})^2]\) when the power transmission itself is unknown. Each scalar parameter direction is optimized separately. [Dose-efficient phase imaging](https://arxiv.org/abs/2203.10137) · [Single-photon loss metrology](https://doi.org/10.1103/PhysRevLett.121.230801)

As one check on parasitic losses, suppose a known power transmission \(\xi\) unavoidably follows every scalar sample pass, its unobserved loss goes to a separate vacuum port, and the two hypotheses have the same sample power survival \(T_{\rm pow}\). Then the effective amplitudes are \(\sqrt{\xi}\,t_i\). The fraction of total missing light actually absorbed by the specimen is \((1-T_{\rm pow})/(1-\xi T_{\rm pow})\), the same under both hypotheses. Multiply the effective-channel optimum by this fraction to price the specimen. For \(t_\pm=\sqrt{0.90}e^{\pm i10^\circ}\) and 90% success, the resulting minimum sample dose rises from 0.16372 at \(\xi=1\) to 0.17479 at \(\xi=.98\) and 0.22755 at \(\xi=.90\). Optical losses elsewhere and missed return photons need their actual locations in the model.

**Implication for a switch experiment.** A benefit under a strict two-contact limit can coexist with this bound. Repeated access, field stability, prior knowledge, total illumination time and damage caused by a *single* absorption can each make the ordinary feedback receiver unsuitable. Conversely, when these resources are available, noncommuting polarization matrices alone cannot establish a lower required specimen dose for the binary task. Multipass microscopy has experimentally improved phase precision at matched exposure, while photonic switches have implemented lossy polarization operations. Those demonstrations did not measure the damage optimum derived here. [Multipass microscopy](https://doi.org/10.1038/ncomms12858) · [Photonic switch with polarizers](https://doi.org/10.1103/PRXQuantum.5.010325) · [Reproduce the matrix and decision checks](check_damage_limited_polarimetry.py)
