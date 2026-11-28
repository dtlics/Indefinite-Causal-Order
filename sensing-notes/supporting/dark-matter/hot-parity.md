# Detecting two random forces on an occupied oscillator

Two registered parity readings can reject the no-force hypothesis on a hot oscillator without cooling it or injecting a displacement. For independent Gaussian kicks of mean energy \(s=0.01\) photons each and mean initial occupation \(\bar n=10\), ordinary order detects **22.8261%** of signals with zero ideal false alarms. The order qubit of the bare displacement switch detects **0.0050%**. Giving the same initial parity tag to the switch raises its hit rate to **22.8293%**. The comparison consequently depends on access to the initial oscillator as well as on the order of the pulses.

## Model and switched statistic

The null applies the identity twice. The alternative supplies frozen Weyl displacements \(D(\alpha)\) and \(D(\beta)\) once each on one mode. Their amplitudes have a zero-mean jointly proper complex Gaussian law, with \(\mathbb E|\alpha|^2=\mathbb E|\beta|^2=s\) and \(c=\mathbb E[\alpha^*\beta]\). Set \(H=s^2-|c|^2\) and \(G=2\bar n+1\). The mode initially occupies the thermal state \(\rho\) with characteristic function \(\operatorname{Tr}\rho D(z)=e^{-G|z|^2/2}\). An independent, initially pure qubit serves as the meter. Only force contacts, passive oscillator rotations and the stated number-diagonal interrogation gates act on the sensing mode.

The switch orders the two forces coherently. Its control fringe for a given draw is \(e^{2i\operatorname{Im}(\beta\alpha^*)}\) in our phase convention. For \(s>0\), condition on \(\beta\) and write \(\alpha=(c^*/s)\beta+\epsilon\), with independent circular \(\epsilon\) of variance \(H/s\). Averaging the conditional real Gaussian phase and then the exponential random variable \(|\beta|^2\) gives

$$
L_{\rm sw}=(1+H-2i\operatorname{Im}c)^{-1},\qquad
p_{\rm sw}=(1-\operatorname{Re}L_{\rm sw})/2.
$$

With real covariance this gives \(H/[2(1+H)]\). For \(\bar n>0\) the unregistered thermal state has full support. Under the null the bare switch therefore fills the entire target space tensored with \(|+\rangle\). Any final joint effect with zero false alarms is bounded by \(I\otimes|-\rangle\langle-|\), so \(p_{\rm sw}\) is optimal for that particular initial state and circuit even with access to both outputs. A recorded initial measurement changes that null support. Vacuum preparation also changes it. [Separate vacuum-probe comparison](paired-force-bound.md)

## Ordinary parity readout and a two-contact echo

Register \(\Pi=(-1)^{a^\dagger a}\) at the start, apply the two forces in ordinary order, and register \(\Pi\) at the end. Report a signal if the signs differ. Optionally insert a known passive phase rotation \(\phi\) between the kicks. The net displacement, up to an irrelevant final rotation and scalar phase, has amplitude \(z=e^{i\phi}\alpha+\beta\), a circular Gaussian of variance \(u=2[s+\operatorname{Re}(e^{-i\phi}c)]\). Since the first parity measurement commutes with \(\rho\), its nonselective action preserves the entire thermal state. The identity \(\Pi D(z)\Pi=D(-z)\) gives a conditional product of measured signs with mean \(\operatorname{Tr}\rho D(2z)=e^{-2G|z|^2}\). Averaging gives

$$
p_{\rm flip}=\tfrac12[1-(1+2Gu)^{-1}].
$$

One may instead apply controlled \(\Pi\) at the two endpoints to the same qubit and measure its final \(X\), using two parity contacts and just one readout. Both versions are exactly dark at the null. For real \(c\) of known sign choose the constructive phase, giving \(u=2(s+|c|)\). Then \(p_{\rm flip}\ge p_{\rm sw}\) whenever \(s-|c|\le4G\). At fixed small \(s\) an initial parity tag helps because a weak displacement coherently connects the two occupied parity subspaces. Ideal QND parity tagging adds no average oscillator quanta. It does consume control pulses, a cold meter and measurement bandwidth.

A second fixed-order experiment gives a simple all-power result for real \(c\). Apply \(D(\alpha)\), then an ancilla-controlled \(\Pi\), then \(D(\beta)\), then a second controlled \(\Pi\). Read only the qubit. The two branches implement \(D(\beta)D(\alpha)\) and \(D(-\beta)D(\alpha)\); the same two unknown forward force pulses are used in both. Weyl composition gives their overlap

$$
\operatorname{Tr}[\rho\,D(-\alpha)D(2\beta)D(\alpha)]
= e^{-2G|\beta|^2+4i\operatorname{Im}(\beta\alpha^*)},\qquad
L_{\rm echo}=\frac{1}{1+2Gs+4H-4i\operatorname{Im}c}.
$$

The average follows by the same conditional Gaussian calculation as above. For real \(c\), \(2Gs+4H\ge H\), so the ordinary echo's dark probability is at least the bare switch's **at every signal power and every thermal occupation**. This proves a binary, zero-false-alarm result. For two nonzero covariance alternatives, a larger dark probability need not make their distributions easier to tell apart. If \(s\) and \(G\) are calibrated, the real and imaginary parts of \(1/L_{\rm echo}\) recover \(H\) and \(\operatorname{Im}c\); estimating a small fringe from finite data has a precision cost. Alternatively, ordinary endpoint measurements at \(\phi=0,\pi/2\) give the real and imaginary parts of \(c\) when \(s\) and \(G\) are known. Add the two opposite angles to estimate \(s\) and both components simultaneously. The Gaussian law must repeat across the chosen settings.

## What survives when both receivers keep the initial tag?

For real \(c\), fix the intermediate phase to zero and put \(u=2(s+c)\). Given \(z=\alpha+\beta\), the average switch cosine is \(e^{-(s-c)|z|^2/2}\). To see this, \((\beta-\alpha)/2\) is a circular Gaussian independent of \(z\), with variance \((s-c)/2\). In particular \(H=u(s-c)/2\). Given the two original forces, the displaced thermal mode and the switch phase factorize. When the initial parity is recorded, the null-support projection accepts only trials with unchanged parity and order-control outcome \(+\). Its optimal miss probability for this tagged circuit, and the ordinary endpoint receiver's miss probability, are

$$
M_{\rm sw,\Pi}=\tfrac14\left[1+\frac1{1+H}+\frac1{1+2Gu}
                  +\frac1{1+2Gu+H}\right],\qquad
M_{\rm ord,\Pi}=\tfrac12[1+(1+2Gu)^{-1}].
$$

This follows by averaging \((1+e^{-2G|z|^2})(1+e^{-(s-c)|z|^2/2})/4\). The switched circuit now detects additional signals. The formula compares two specified equally tagged circuits, with no optimization over their possible intermediate controls.

One can also register the actual initial and final Fock numbers. A final number count alone sees a geometric distribution of mean \(\bar n\) on the null and \(\bar n+u\) on the alternative. Every number has nonzero null probability at positive temperature. Keeping the initial number instead makes any observed change a zero-false-alarm event. For a fixed \(|z|^2=x\), the characteristic function of the number change at angle \(t\) is \(e^{-Gx(1-\cos t)+ix\sin t}\), obtained by conjugating the displacement with \(e^{it a^\dagger a}\). The zero Fourier coefficient selects equal endpoints. Averaging over \(x\), with exponential mean \(u\), and integrating \(t\) gives

$$
M_{\rm ord,n}=[1+2Gu+u^2]^{-1/2},\qquad
M_{\rm sw,n}=\tfrac12\left[M_{\rm ord,n}
+[(1+H)^2+2Gu(1+H)+u^2]^{-1/2}\right].
$$

For the second expression the extra factor \(e^{-(s-c)x/2}\) adds \(H\) to the constant denominator before taking the zero Fourier coefficient. The bare, parity-tagged and number-tagged hit rates are compared below. All entries refer to ideal zero-false-alarm detection per incident force pair.

| \(\bar n,s,c\) | Bare switched dark | Ordinary parity change | Switched with parity tag | Ordinary number change | Switched with number tag |
|---|---:|---:|---:|---:|---:|
| \(10,0.01,0\) | 0.0050% | 22.8261% | 22.8293% | 26.2870% | 26.2899% |
| \(1,0.36,0.108\) | 5.2747% | 42.4426% | 45.1461% | 63.4659% | 64.4856% |

The ordinary number-change test also provides an all-power check for unknown complex covariance without a phase calibration. Choose \(\phi\) uniformly on each trial. Since \(G\ge1\), averaging gives

$$
\mathbb E_\phi M_{\rm ord,n}\le\mathbb E_\phi(1+u)^{-1}
=(1+4s+4H)^{-1/2}\le(1+4s)^{-1/2}.
$$

For \(S=2s\), \(S^2\ge4H+4(\operatorname{Im}c)^2\) gives \(\operatorname{Re}L_{\rm sw}\ge1/(1+S^2)\). Thus \(p_{\rm sw}\le\min\{S/4,1/2\}\). By concavity, \(1-(1+2S)^{-1/2}\ge S/3\) on \([0,3/2]\) and it is at least \(1/2\) thereafter. The ordinary number-change test dominates the untagged switched dark statistic uniformly in \(c\). This conclusion uses number-resolved endpoint measurements. It does not bound an optimized switch with the same number register.

## Experimental controls and false alarms

Sun et al. implemented a native controlled oscillator parity using a dispersive wait of approximately \(0.28\,\mu{\rm s}\). They repeated the full Ramsey measurement every \(1\,\mu{\rm s}\) in a cavity with approximately \(55\,\mu{\rm s}\) photon lifetime, reporting a \(0.2\%\) probability of inducing an extra parity change per measurement. The quoted weak-force example requires parity fidelity over a broader thermally occupied range than those performance numbers alone certify. With two independent registered-bit errors \(e\) and no physical transitions, \(2e(1-e)\) of null trials already look like flips. The signal's observed flip probability becomes \(2e(1-e)+(1-2e)^2p_{\rm flip}\). A coherent two-contact echo avoids the first classical assignment, but must retain qubit coherence through both gates and pulses. Natural photon gain, loss and force-independent environmental evolution also produce background. [Sun et al., repeated QND parity](https://doi.org/10.1038/nature13436)

Curtis et al. resolved 0–15 stored microwave photons using four generalized parity-bit measurements of \(2.9\,\mu{\rm s}\) each, before conditional reset overhead. Their raw average Fock-state distribution error was \(13.5\%\); ensemble-level mitigation cannot remove false positives from individual shots. At \(\bar n=10\), the thermal probability of more than 15 photons is \((10/11)^{16}\approx21.8\%\). A finite counter can retain its overflow bin and count different registered bins as a signal; its sensitivity is smaller than the ideal formula. Number resolution is more demanding than the two parity contacts. Both measurements need a stored or otherwise interrogable mode. If a device gives the receiver only the switch control and seals the target, ordinary QND access to the oscillator is a different interface. An electrically driven reference displacement also uses a different resource. Gilmore et al. experimentally used two spin-dependent reference pulses around one unknown force; the echoes above require no reference force on the oscillator. [Curtis et al., number-resolved detector](https://doi.org/10.1103/PhysRevA.103.023705) · [Gilmore et al., force interferometer](https://arxiv.org/abs/2103.08690) · [Numerical verification](check_hot_parity.py)
