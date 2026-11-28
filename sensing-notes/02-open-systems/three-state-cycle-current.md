# Reading the direction and rate of a three-state rotary current

Two held samples from the same driven three-state rotor can imprint its complex relaxation eigenvalue on an interferometer. The magnitude yields the total hopping rate and the phase yields the signed current. For rates of 9 and 1 jumps per second and a 62.45 ms sampling interval, a switch identifies the faster direction with **58.22%** success from one pair. The optimal definite-order qutrit receiver achieves **55.48%**, including quantum memory between sites and coherent choices of pulse polarity. At 80% survival and 90% visibility the switch gives **55.92%** per attempted pair. An ideal camera resolving the same two rotor positions gives **59.49%**.

Reversible 120° steps are an observed mechanical signal. Toyabe and colleagues applied torque to individual \(F_1\)-ATPase motors, recorded bead motion at 1,800 frames/s, and counted forward and backward steps, including near stall. Faster imaging has resolved substeps within a 120° movement. The qutrit converter and fresh mode mixing below are proposed hardware. The homogeneous three-state rates describe a coarse mechanical trajectory. [Bidirectional single-motor measurements](https://doi.org/10.1073/pnas.1106787108) · [Submillisecond rotary substeps](https://doi.org/10.1038/35073513)

## What the two samples measure

Let \(r(t)\in\mathbb Z_3\) be a stationary continuous-time walk. Every state jumps clockwise at rate \(k_+\) and counterclockwise at rate \(k_-\). Write \(s=k_++k_-\), \(\delta=k_+-k_-\) and \(\omega=e^{2\pi i/3}\). The first record captures \(r=r(0)\); the second captures \(r'=r(\tau)\). Each is held long enough to be interrogated in either order. The same converter law at each capture applies one of the following transformations on three coherent modes:
\[
 U_0=Z,\quad U_1=X,\quad U_2=(ZX)^\dagger,\qquad
 Z|j\rangle=\omega^j|j\rangle,\quad X|j\rangle=|j+1\bmod3\rangle.
\]
In one packet the actual matrices are \(HU_rH^\dagger,HU_{r'}H^\dagger\), with common private \(H\in SU(3)\). For the Bayesian comparison the frame is Haar distributed, independently across packets and independently of the trajectory. The hypotheses exchange \(k_+\) and \(k_-\), keeping the total activity fixed. The one-time state is uniform under both. The two snapshots have the same transduction law and correlated records. Applying two interchangeable couplers to one evolving live rotor in the same chronological windows does not supply reversed access to its captured values.

For each realized pair, \(U_rU_{r'}=\omega^{r'-r}U_{r'}U_r\). With equal amplitudes in the two orders the target factors from the path, whose complex fringe is
\[
 L(\tau)=\mathbb E[\omega^{r'-r}]
  =P_0+\omega P_++\bar\omega P_-
  =\exp\!\left[-\tfrac32s\tau+i\tfrac{\sqrt3}{2}\delta\tau\right].
\]
Here \(P_0,P_+,P_-\) are probabilities of endpoint displacements \(0,+1,-1\) modulo three. The last expression follows from the independent Poisson counts of clockwise and counterclockwise jumps; multiple jumps in a packet are included. On separate packets, measurements of path \(X\) and \(Y\) recover both quadratures. Background path phase and visibility can be calibrated on coincident captures, for which \(L(0)=1\). A calibration must also establish how coherence and efficiency change with delay.

With calibrated contrast and unwrapped phase, \(s=-2\log|L|/(3\tau)\) and \(\delta=2\arg L/(\sqrt3\tau)\), giving \(k_\pm=(s\pm\delta)/2\). Choose an independently bounded short lag or several lags to fix the phase branch. The net mechanical turns per second, also the stationary probability flux across each directed edge, are \(\delta/3\). At positive rates the Markov model's steady entropy production is \(k_{\rm B}\delta\log(k_+/k_-)\). It has the same value when the rates swap. Equality of the two rates gives detailed balance. Hidden substeps or extra chemical pathways can contribute dissipation invisible to sector endpoints. The measured motor step-ratio dependence in the torque experiment differed from the expectation for complete chemical cycles. [Mechanical and chemical coupling in the motor experiment](https://doi.org/10.1073/pnas.1106787108)

## Exact comparison for one captured pair

Set
\[
 J_\tau=P_+-P_-=\tfrac{2}{\sqrt3}\operatorname{Im}L
 =\tfrac{2}{\sqrt3}e^{-3s\tau/2}\sin(\sqrt3\delta\tau/2).
\]
It is a dimensionless difference in endpoint probabilities; \(J_\tau/\tau\to\delta\) as \(\tau\to0\). For any fixed \(\tau\), the exact equal-prior probabilities of correctly choosing the rate ordering are

| Receiver | Success probability |
|---|---:|
| Direct camera resolving the two sectors | \(1/2+|J_\tau|/2\) |
| Balanced switch of the captured gates | \(1/2+\sqrt3\,|J_\tau|/4\) |
| Best definite-order qutrit circuit, with an arbitrary intermediate instrument and memory | \(1/2+|J_\tau|/(2\sqrt3)\) |
| Best parallel qutrit probes with initial entanglement and joint readout | \(1/2+|J_\tau|/4\) |

The ideal switch uses the sign of the \(Y\) outcome at the calibrated orientation and lag. For flagged survival \(\eta\) and detected coherence visibility \(V\), its excess success over one half is multiplied by \(\eta V\). It exceeds the best ideal definite-order score when \(\eta V>2/3\) and \(J_\tau\ne0\). At \(\eta V=0.72\) its decision bias is 8% larger, a gain of about 0.44 percentage points at the 9:1 setting. These are finite one-pair bounds; the two-quadrature rate reconstruction above does not by itself establish a many-pair precision advantage for jointly unknown rates.

**Why the ordinary bound is tight.** Every clockwise ordered pair of distinct matrices is simultaneously conjugate to \((Z,X)\); every reverse pair to \((Z,X^{-1})\). To see equality including phases, write \(AB=\omega^h BA\) with \(h=\pm1\). Pick a normalized eigenvector \(v\) of \(A\) with eigenvalue one. The columns \(B^{hj}v\) are orthonormal eigenvectors of \(A\) with eigenvalues \(\omega^j\). In that basis \(B\) shifts the column number by \(h\), because \(B^3=I\). A global phase on the basis fixes its determinant. This exact identification also applies to coherent inverse pulses and bypass. The same-state orbit is common under reversal. Therefore the difference of the two complete experiments is \(J_\tau\) times the difference for the two conjugate Weyl phases. Every ordinary tester's signed score difference scales by \(J_\tau\), and the tester attaining the calibrated Weyl bound attains the rescaled one. Both site orders give the same optimum. The proof needs only that reversal swaps the neighboring increment weights and preserves the stay weight. It also applies to a stationary three-state trajectory and its time-reverse with non-exponential dwell times. [Exact causal and parallel optimizers](../supporting/response/stationary-qutrit-weyl.md)

For the balanced switch on two forward calls, the three stored matrices lie on the affine line \(a+b=1\bmod3\) of Weyl operators \(X^aZ^b\) up to phase. Every two-gate product has trace zero. Its Haar-averaged target channel is consequently the same for every increment, including a stay. The remaining sign discrimination is that of the two noisy path phases: maximizing the off-diagonal path amplitude chooses a balanced control and gives the table even with target/reference entanglement. The one-pair scores are also minimax for an unknown fixed frame and either rate ordering of the specified pair. A receiver can symmetrize its protocol with a public random common input/output conjugation, making each conditional success frame-independent. Mixing the protocol with its complex-conjugated implementation and opposite decision equalizes its two directional errors: complex conjugation interchanges the two neighboring Haar orbits and preserves the stay orbit. A known or repeatedly learnable frame changes access; in the known basis a Bell query reads each Weyl label exactly.

## Choosing a delay and testing a camera baseline

Per captured specimen, the first maximum of \(|J_\tau|\) is global because successive peaks decay exponentially. Define \(a=3s/2\), \(b=\sqrt3|\delta|/2>0\). The maximizing delay is \(\tau_*=\arctan(b/a)/b\). The optimum delay per second of laboratory time also depends on the capture, transit and reset schedule.

| Illustrative rates \(k_+,k_-\) per second | Best delay | \(J_{\tau_*}\) | Ideal switch | Switch, \(\eta V=.72\) | Ideal definite order | Ideal camera |
|---|---:|---:|---:|---:|---:|---:|
| 9, 1 | 62.45 ms | 0.18974 | 58.216% | 55.916% | 55.477% | 59.487% |
| 1, 0 | 604.60 ms | 0.23312 | 60.094% | 57.268% | 56.730% | 61.656% |

A resolved camera computes the same complex observable from two observed angles by assigning the sample value \(\omega^{r'-r}\) on each record. If each endpoint independently has probability \(p\) of the correct sector and each wrong label has probability \((1-p)/2\), the camera's optimal excess success over one half is \([(3p-1)/2]^2|J_\tau|/2\). At \(\eta V=.72\), about **86.0%** correct sector assignment at each exposure matches the routed sensor. Comparing an actual optical camera and the proposed converter additionally requires measuring their per-sample exposure and backaction. A full time-resolved trajectory can count net turns even when several jumps occur between the two chosen endpoints.

## Optical implementation and other displacement modes

One optical converter could use orbital angular momentum. Take three modes with indices \(\ell=0,1,-1\), in that order. Rotating an image by \(\phi=2\pi r/3\) gives the diagonal phase \(e^{-i\ell\phi}\), exactly \(Z^{-r}\) on these modes. A fixed cyclic mode shifter after it yields \(XZ^{-r}\). These three gates also have \(U_r^3=I\), forward commutation factor \(\omega\) and traceless two-gate products, so the same qutrit orbit proof applies. Mode-dependent optical rotation phases and a cyclic four-mode optical shifter have been demonstrated separately. The proposed three-mode shift, the two matched sealed conjugators and faithful capture of a rotor sector all require implementation and calibration. Any angle reading produced when writing the record would also be available to a conventional receiver if accessible. Two simultaneously held spatial domains with three discrete orientations could test the same pair experiment directly, in which case the observable is the handedness of spatial changes between the domains. [Optical rotation phases](https://doi.org/10.1038/ncomms4115) · [Experimental four-mode cyclic transformation](https://doi.org/10.1088/1367-2630/18/4/043019)

The displacement observable extends to \(d\) sectors without requiring a Markov model. With \(\omega_d=e^{2\pi i/d}\) and \(U_r=XZ^{-mr}\), the commutator for labels \(r,r'\) supplies \(\omega_d^{m(r'-r)}\), the \(m\)-th Fourier component of the displacement law. Direct scattering methods also measure Fourier correlations of displacement. The exact receiver separation above is for the three-state converter and stated access model. [Tracer velocimetry and direct readout](../03-models/tracer-velocimetry.md) · [Jump diffusion in neutron scattering](https://doi.org/10.1088/0370-1328/77/2/319) · [Numerical and exact orbit checks](check_three_state_cycle_current.py)

