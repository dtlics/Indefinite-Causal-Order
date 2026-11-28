# Reading the sign of an alternating jump current

Does a driven three-mode sample circulate with or against a reference waveform? The period is known, the absolute drive phase has a bounded error, and the time-averaged directional rate is zero. Two **equal** exposure windows, centered half a period apart, turn this into a quantum-switch decision. In the example below the switch succeeds at least **56.0006%** of the time after loss, compared with at most **55.4728%** for any ordinary two-contact receiver with the same sample port. The bound grants that receiver the exact phase and lets it choose its windows adaptively. The quantity estimated is a sign of the driven response, distinct from detecting a tone or discovering its frequency. [Choi's spectroscopy work](https://arxiv.org/abs/2611.21560) · [Static-current two-call theorem](../02-open-systems/two-duration-jump-direction.md)

## Measurement and timing

Take independent forward and backward Poisson events with instantaneous rates \(k_\pm(u)=[s\pm h b\cos(\Omega u+\phi)]/2\), for \(h=\pm1,\ 0<b\le s\). In window \(W_j\) the net signed count is \(n_j\). Its cell applies the single qutrit operation \(HZX^{n_j}H^\dagger\), where \(Z,X\) are the three-state clock and cyclic shift. The frame \(H\) is common to the cells and hidden from the reader. Capturing the two windows and routing a probe through the captured interactions in either order is one implementation of this interface. Conditional upon the programmed windows, the samples are independent increments, obtained from disjoint windows or independent replicas. Both paths must access the same named realization or its coherent channel dilation. Simply sending one probe backward through a past time window is unavailable.

Let \(\mathcal T=|W_1|+|W_2|\), \(D=\int_{W_2}\cos(\Omega u+\phi)\,du-\int_{W_1}\cos(\Omega u+\phi)\,du\). The commutation phase is the third root of unity raised to \(n_2-n_1\). The Poisson generating function gives the fringe
\[
L_h=\exp[-3s\mathcal T/2+i h\sqrt3 bD/2].
\]
Measure its imaginary quadrature. Choose window lengths \(\tau\), one at the expected positive peak and one at the negative peak; set the readout polarity accordingly. With \(T=2\tau\), \(|D|=T|\operatorname{sinc}(\Omega\tau/2)\cos\phi|\). A known-phase square wave acquired on its opposed plateaus gives the same expression with the sinc and cosine factors replaced by one. More generally, the two integrals apply to any bounded reference waveform. A uniformly unknown phase makes \(h=+1\) and \(-1\) observationally identical, since shifting \(\phi\) by \(\pi\) exchanges them. A phase reference is part of this sensing task.

## Giving ordinary probes more timing freedom

For each fixed selection of windows, classified by \(n_2-n_1\bmod3\), the common-frame averaged two-slot difference is a scalar times the same unit-normalized hard Weyl-pair difference. The equal-residue class is sign-independent. Under sign reversal the two other classes exchange weights. The canonical two-slot definite-order trace distance is \(1/\sqrt3\), while its switch distance is \(\sqrt3/2\). Thus at prescribed windows the best conventional success is \(1/2+|\operatorname{Im}L_+|/3\); the switch achieves \(1/2+|\operatorname{Im}L_+|/2\). The bound holds for a uniform common mode frame and hence bounds the worst-case uncalibrated-frame success. The switch probability is independent of the frame for every shot. [Exact causal tester comparison](../supporting/response/stationary-qutrit-weyl.md)

Even if the ordinary receiver observes an intermediate result and then selects the second window's length, position and drive phase, the signed process on each branch has the same canonical direction. Rescale each branch's signed decision by its coefficient divided by the largest allowed magnitude. This produces a valid ordinary tester of the canonical pair, bounding the adaptive contrast by that largest magnitude times the canonical causal distance. The receiver can use entire auxiliary quantum memories between calls. For \(\mathcal T\le T,\ sT=0.60,\ b/s=0.80\), the envelope \(e^{-3s\mathcal T/2}\sin(\sqrt3 b\mathcal T/2)\) increases on \([0,T]\) and \(|D|\le\mathcal T\). This proves the timing-independent upper bound used below. Counting changes inside the sample or querying its response at a superposition of externally selected drive phases would expose extra ports. [Branch rescaling argument](../02-open-systems/two-duration-jump-direction.md)

## A quantitative lock-in example

Let \(\Omega\tau/2=\pi/6\), so each window spans one sixth of a period, and allow \(|\phi|\le20^\circ\). Decision probabilities below are per attempted pair, with equal prior odds. Throughput is total two-contact survival. An erased attempt receives a fair guess.

| Receiver and access | Probability of correct sign |
|---|---:|
| Two equal switched windows, ideal, worst phase | 57.4082% |
| Switch, 90% throughput and 90% visibility, worst phase | 56.0006% |
| Same noisy switch with perfectly known phase | 56.3660% |
| Any ideal ordinary two-contact circuit, arbitrary window placement, known phase | ≤55.4728% |
| Direct detector that labels individual jump directions, same two windows, worst phase | 66.3970% |

For the last line one can ignore individual event times and reverse the labels from the second window before summing. The two corrected counts are independent Poisson variables of means \((sT/2)[1\pm(b/s)\operatorname{sinc}(\Omega\tau/2)\cos\phi]\). A majority decision, randomized on a tie, gives the stated success. It establishes how much an accessible jump record matters.

For an additional timing test, suppose each event emits a temporal record with real overlap \(\xi\) between the two possible visit times. Each recorded event then multiplies the cross-route amplitude by \(\xi\). Summing the Poisson series changes the fringe to \(L_{h,\xi}=\exp[-(1+\xi/2)sT+i h\xi\sqrt3 bD/2]\). With the preceding throughput and visibility, \(\xi=0.95\) still gives **55.8000%** at worst phase. Here the 90% optical visibility is a separate loss of coherence. If it was measured end to end on the active sample it could already include the temporal markers. [Direct Poisson enumeration](check_ac_jump_current.py)

## A reservoir that records the physical transition

The gain also holds if each jump acts on one bond of a three-level ring and leaves its own record in the reservoir. This is the usual Lindblad description of individually resolved transitions, with jump operators \(\sqrt{k_\pm(u)}|j\pm1\rangle\langle j|\) and the same native clock at the end of each window. Rates are uniform around the ring. In each cell \(i\), write \(t_i=|W_i|,\ a_i=e^{-s t_i}\) and \(p_i(n)\) for the net-jump distribution modulo three. Its channel is equivalent to Weyl kicks indexed by \((m,n)\) with distribution \(a_i\delta_{(m,n),(1,0)}+[p_i(n)-a_i\delta_{n,0}]/3\). The native clock orients the level cycle. Without that reference, the relabeling \(j\mapsto-j\) exchanges the two current directions. [Derivation of the resolved-edge channel and physical benchmarks](../02-open-systems/resolved-qutrit-edges.md)

For a general pair of Weyl mixtures reflected together by \(n\mapsto-n\), the signed weight of the canonical hard pair is \(\mathbb E\,\operatorname{sign}_3\det[(m_1,n_1),(m_2,n_2)]\), with residues \(0,1,2\) assigned \(0,+1,-1\). Ordered linearly independent pairs at a given determinant form one orbit under determinant-one transformations of the Weyl labels. Collinear pairs and pairs containing zero belong to an orbit invariant under reflection. These label transformations are implemented by unitaries, absorbed by the common Haar frame. Applying the same adaptive branch bound therefore remains valid. Summing each uniform clock label in the mixture cancels the term where both sites jumped; a no-jump component at one site supplies the surviving orientation signal:
\[
 J_{\rm edge}=a_1[p_2(1)-p_2(2)]-a_2[p_1(1)-p_1(2)].
\]
The imaginary route fringe is \(\sqrt3 J_{\rm edge}/2\). At the two opposite phases its magnitude is \(2e^{-5sT/4}\sin(\sqrt3 bT C/4)\), where \(C=\operatorname{sinc}(\Omega\tau/2)\cos\phi\).

For arbitrary windows put \(x_i=st_i,\ c=\sqrt3 b/(2s)\), and \(f(x)=e^{-x/2}\sin(cx)\). The fringe magnitude is at most \(e^{-(x_1+x_2)}[f(x_1)+f(x_2)]\), even when the ordinary receiver is given the waveform phase. Here \(b/s=0.8\) gives \(c^2>1/4\), making \(f\) concave on \([0,0.6]\) by differentiating twice. At fixed total \(x\), the bound is consequently at most \(2e^{-5x/4}\sin(cx/2)\); it increases up to our budget \(x=0.60\). The ordinary success is bounded by one half plus one third of that fringe bound, including ordinary choices based on the first outcome.

The resolved-transition model gives **58.7590%** ideal switched success at the worst allowed phase, and **57.0948%** with total survival and visibility of 90% each. Every ideal definite-order two-contact receiver with the stated time budget achieves **at most 56.4983%**. The reservoir can distinguish two different bonds. For the indicated signal it must preserve coherence between the rival visit times of the *same* bond record at the same named cell. The direct, direction-labeled count readout still gives 66.3970%. [Nine-label enumeration and physical Kraus cross-check](check_ac_jump_current.py)

If a spectrometer resolves the three level projectors and can prepare and read their superpositions, an ordinary receiver can infer the native cycle orientation from zero-displacement outcomes. On the same pair of windows it reaches 60.1140% with unknown labels and phases, above the ideal routed 58.7591%. [Ordinary probes with unlabelled levels](../04-comparators/unlabelled-qutrit-levels.md)

Sinusoidal gates are used to modulate tunneling rates and reverse current in electron pumps. Time-resolved charge measurements provide an ordinary receiver in some devices. Those experiments motivate the drive and comparator here. Realizing this theoretical comparison requires three coherently transported modes, the common uncalibrated frame, a native clock operation and consistently sampled interactions. Its demonstrated resource gain concerns two opaque contacts per decision. A many-pair acquisition-time advantage and frequency search are separate questions. [Measured time-dependent tunneling](https://www.nature.com/articles/s41567-018-0412-5) · [Phase-controlled current reversal](https://www.nature.com/articles/srep36381)
