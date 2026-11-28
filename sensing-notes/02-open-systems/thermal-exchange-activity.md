# Detecting thermal contact when the mean heat transfer vanishes

Two equally warm oscillators can exchange excitations even though **their complete joint outgoing state stays exactly the same**. A switch of the exchange interval and a number-dependent phase can measure those fluctuations. Slightly away from equilibrium, a finite example takes **220 switched specimens versus at least 179,364 ordinary endpoint specimens**. Even collecting the final output of the thermal reservoir lowers the ordinary bound only to **4,047**. These bounds assume that the entering thermal state has no accessible preparation record. Recording a single initial parity bit changes the inference.

## Specimen and hypotheses

Modes \(a,b\) enter in independent thermal states of known common mean \(n\). Inside device \(A\), a passive beamsplitter mixes \(a\) with a fresh reservoir oscillator of known or unknown mean \(n_B\). Its power reflectivity \(\lambda\) specifies the strength of the contact. A two-mode squeezer on \(a,b\) then produces the observable pair. This final transformation can have any known strength, including zero. It preserves the difference \(J=N_a-N_b\). The experiment tests whether contact occurred before pair production, or estimates \(\lambda,n_B\). Thermal coupling after production is a distinct hypothesis. [Outgoing partner-loss calculation](../03-models/horizon-partner-loss.md)

The phase device \(B_\phi=e^{i\phi J}\) can be used once before or after the compulsory process, coherently in the switched instrument. Each branch shares the same reservoir response to its actual input; timing must leave no distinguishable extra record of the branch. In the ordinary model, each fresh specimen supplies one initial *or* final inspection. Granting the entire final state dominates any single endpoint phase measurement. Ancillas, adaptive processing and collective final measurements are free. The inaccessible seed and the absence of a second interrogation, a coherent bypass, or a preparation tag are essential. Final squeezing is common to the two hypotheses and has no effect on their distinguishability.

## The full exchange law and the information it contains

Let a positive increment indicate quanta gained by \(a\), and write

\[
u=\lambda n(n_B+1),\quad w=\lambda n_B(n+1),\quad
A=u+w,\quad d=w-u=\lambda(n_B-n).
\]

Apart from the choice of which order arm is called positive, the order-control coherence is

\[
\chi(\phi)=
\frac{1}{1+u(1-e^{-i\phi})+w(1-e^{i\phi})}
=\frac{1}{1+A(1-\cos\phi)-i d\sin\phi}.
\]

This is the known two-oscillator exchange characteristic function. Sacchi derived it through two-point energy statistics. Interference with a phase before or after the contact gives the same law because the input commutes with \(J\). To verify it, represent the passive beamsplitter by its two-mode matrix \(U\), set \(z=e^{i\phi}\), and put \(V=U^\dagger\operatorname{diag}(z,1)U\operatorname{diag}(z^{-1},1)\). Its diagonal entries are \(1-\lambda+\lambda z^{-1},1-\lambda+\lambda z\), and \(\det V=1\). For thermal weights \(q=n/(n+1), q_B=n_B/(n_B+1)\), the trace over bosonic Fock space is \((1-q)(1-q_B)/\det[I-V\operatorname{diag}(q,q_B)]\), giving the expression above. [Sacchi, Eq. 11](https://arxiv.org/abs/2007.05399) · [Quantum exchange fluctuation theorem](https://doi.org/10.1103/PhysRevLett.92.230602)

The mean change is \(d\); the variance is \(A+d^2\). The ordinary final pair, after undoing the known squeeze, is exactly \(\tau_{n+d}\otimes\tau_n\). Even complete pair tomography determines only \(d\). At \(\phi=\pi/2\), measuring both quadratures of the switched fringe on separate copies gives \(\chi^{-1}=1+A-i d\). For known \(n>0\) and \(\lambda>0\),

\[
\lambda=\frac{A-(2n+1)d}{2n(n+1)},\qquad n_B=n+\frac d\lambda.
\]

Two distinct positive-temperature bath parameters can therefore be identified through this single phase-angle setting. At \(n=0\) only \(\lambda n_B\) appears, and \(n_B\) becomes unidentifiable at zero contact. Small \(\lambda\) makes estimation of \(n_B\) ill-conditioned. If \(n_B=n>0\), the two input modes \(a\) and the reservoir are proportional to an exponential of their *total* number. Their full state is invariant under a passive beamsplitter for every \(\lambda\). The switch still sees \(A=2\lambda n(n+1)\) and a real fringe below one.

## A finite test off equilibrium

Distinguish \(\lambda=0\) from \(\lambda=0.04\) with \(n=0.50,\ n_B=0.60\). Suppose the entire switched experiment has calibrated visibility \(v=0.90\) and flagged survival \(\eta=0.80\). At \(\phi=\pi\), the dark probability per attempt is \(\eta[1-v/(1+2A)]/2\). It is \(0.04\) under the null and \(0.08309859\) under contact. In 220 specimens, declaring contact at 15 or more dark results gives **3.2332% false alarms and 82.1141% detection**. These are binomial tails and include all erasures.

For the ordinary endpoint, only one thermal occupation changes, from \(n\) to \(n'=n+d=0.504\). The relative entropy per specimen on the two accessible modes is

\[
D_{\rm pair}=n'\log(n'/n)-(1+n')\log[(1+n')/(1+n)]
=0.00001062890428.
\]

Even arbitrary joint measurements reaching 80% power with at most 5% false alarms need \(M\ge d_{\rm bin}(0.80\|0.05)/D_{\rm pair}\), or **at least 179,364** specimens. Since the states commute after the inverse squeeze, a count of \(a\) retains all available information. As \(n_B\to n\), this endpoint information vanishes quadratically in \(n_B-n\), while the exchange fringe remains finite at fixed \(\lambda,n>0\).

Giving the ordinary receiver the complete final reservoir mode permits correlations with \(a\) to be measured. The final joint state is a unitary rotation of \(\tau_n\otimes\tau_{n_B}\), so its entropy is unchanged. Its change in expectation of minus the log null state gives the exact joint-output relative entropy

\[
D_{\rm all}=\lambda(n_B-n)
\left[\log(1+1/n)-\log(1+1/n_B)\right]
=0.0004711321426.
\]

The same binary bound now requires **at least 4,047** complete specimens. Away from equilibrium both final marginal means also suffice for parameter identifiability: their sum fixes \(n_B\) and their individual shifts fix \(\lambda\). At exact equilibrium even storing both final modes yields zero information about \(\lambda\).

## Ordinary controls and a laboratory interpretation

- **Record an initial parity.** A chronological nondemolition record of \((-1)^{N_a+N_b}\), followed by ordinary measurement of the final \(J\), identifies the contact even at equilibrium. Write \(G=2n+1\). From the two independent thermal number distributions the conditional mean of either initial occupation is higher in the odd than the even joint sector by \(G/(G^2+1)\). Therefore the difference of conditional final means of \(J\), odd minus even, is \(-\lambda G/(G^2+1)\). The unconditional mean gives \(d\). This control uses the same input thermal marginal and no added photons.
- **Keep the source's classical drive record.** A thermal mode synthesized with a complex Gaussian displacement \(\alpha\) of variance \(n\) has the same thermal marginal as the unrecorded source. Given its drive record, ordinary output heterodyne after undoing the squeeze has mean \(\sqrt{1-\lambda}\,\alpha\) and conditional complex variance \(1+\lambda n_B\). Signal regression and residual noise identify both parameters. This matters for any laboratory test using artificially generated thermal light.
- **Replace the seed if the device permits it.** With a vacuum input on \(a\), the null gives vacuum and the alternative gives a thermal population of \(\lambda n_B=0.024\). Photon counting needs only **68 specimens** for 80% detection and zero false alarms in the numerical example. An ordinary instrument with this preparation capability has a stronger design than the private-source benchmark.
- **Compare the timing instrument.** A controlled early pulse on one interferometer arm and a late pulse on the other can implement the same characteristic-function readout. Realizing such a device and realizing the switch require coherence across the same exchange window. Brown et al. measured energy exchange between two trapped-ion oscillator modes prepared with unequal occupancies; the experiment used sideband thermometry. Measurements of joint final phonon populations and Ramsey-based heat statistics also exist. None of those measurements alone establishes a physical once-only parity port in an analogue horizon. [Trapped-ion exchange](https://doi.org/10.1038/nature09721) · [Joint phonon counts](https://doi.org/10.1103/PhysRevA.100.060301) · [NMR exchange statistics](https://arxiv.org/abs/1811.07291)

**Coherently bypassing the exchange is another physical resource.** Suppose one ordinary path applies the beamsplitter and the other applies identity to the same modes, with the same subsequent squeezer in both arms. For the elementary passive beamsplitter with real positive transmission amplitude, the ordinary path coherence is \(1/[1+(n+n_B+2nn_B)(1-\sqrt{1-\lambda})]\). The same thermal trace calculation now uses \(U\) itself in place of the phase commutator \(V\). At the finite example an ideal bypass has dark probability \(0.0166032\), and 97 such attempts detect contact with 80% power and zero false alarms. This is a strategy for a specified, coherently gateable dilation. A channel's population-transfer law alone does not identify its controlled-bypass action.

At equilibrium, collecting both final exchange modes makes that bypass even more informative. In the eigenmode basis of the beamsplitter generator, its phases are \(e^{ik\theta}\) with \(\lambda=\sin^2\theta\) and \(k=N_+-N_-\). The two modes are still independent thermal modes with mean \(n\); counting them gives \(k\) without learning the path. Conditional on \(k\), the path qubit has known transverse visibility \(v\) and phase \(k\theta\). The attainable local Fisher information for \(\theta\) is \(\eta v^2\mathbb E k^2=2\eta v^2n(n+1)\). For \(\lambda>0\) divide by \(4\lambda(1-\lambda)\) to express it per unit change in \(\lambda\). Thus even at fixed \(v<1\) a receiver with coherent control of the exchange and access to both output modes can resolve small mixing angles. These two resources were expressly absent in the endpoint-only benchmark.

## A preparation record on some specimens

How private must a thermal source be? Keep full ordinary access to both final exchange modes. Now give the ordinary receiver an independent flagged probability \(f\) of retaining a **quantum reference purifying all the entering thermal modes**, while each committed specimen counts. There is no coherent bypass in this comparison. Conditional on receiving the reference, the two output states are pure with inner-product magnitude \(L=|\operatorname{Tr}(\rho_{\rm in}U)|=0.966793566\) in the finite example. On untagged specimens the root fidelity is at least \(\exp(-D_{\rm all}/2)\). For the full flagged observation the root fidelity is therefore at least

\[
F=(1-f)e^{-D_{\rm all}/2}+fL.
\]

For \(M\) independent specimens the fidelity bound is \(F^M\). A binary decision with power at least 80% and false-alarm probability at most 5% has root affinity at most \(H=\sqrt{.80\cdot.05}+\sqrt{.20\cdot.95}\). Fidelity cannot decrease on measurement, so \(M\ge\log H/\log F\). At **1%, 2.5%, and 5%** reference access, the ordinary lower bounds are respectively **801, 427 and 241** specimens. The 220-attempt switch can ignore these flags. The statistic here charges attempts even when the reference is unavailable. Waiting for tagged specimens for free would change the resource.

The converse can also be tested constructively. With a purification, an ordinary projection onto the complement of the tagged null detects contact with probability \(1-L^2\) on a tagged shot and zero false alarms. A reference on **11.17%** of shots suffices for 80% power in 220 attempts. A weaker reference that records the initial joint number difference \(J\) can be compared with the final \(J\). The probability that it changes under contact is \(1-1/\sqrt{1+2A+d^2}\), from the zero Fourier coefficient of \(\chi\). Such classical tags on **11.80%** of shots also suffice. The interval between the lower-bound and constructive thresholds remains open.

The observable is exchange activity in a thermal seed, including at zero net current. A device claim needs a naturally unrecorded seed, a calibrated fragment of its evolution and a demonstrated phase operation on the same modes. The sensing result concerns distinguishability and joint parameter identification with this access; exchange fluctuation statistics are established physics. [Reproduce the probabilities and Fock-space checks](check_thermal_exchange_activity.py) · [Stationary electronic transport](stationary-transition-flows.md)
