# Two ordinary probes can learn which way a three-level cycle runs

A spectrometer may resolve three different levels while their internal labels and phase conventions remain unknown. This is a weaker calibration than knowing the sample's clock or its forward jump direction. It already reverses the proposed qutrit switch comparison. With the same two sinusoidal exposures and an unknown drive phase within 20°, an ordinary receiver reaches **60.1140%** for independently recorded physical transitions. The ideal two-route phase readout reaches **58.7591%** at the worst phase. Both measurements use each sample once. The ordinary receiver can read the reference orientation from runs in which one contact reports zero displacement. [Waveform and jump model](../01-waveforms/ac-jump-current.md)

## What it means to resolve the levels

The receiver can prepare and measure arbitrary superpositions of its three laboratory levels. It knows the three sample *projectors* as an unordered set. The mapping from native to lab states may be any permutation and any three diagonal phases, common within the experiment. Thus the dressing is an arbitrary monomial unitary \(M\). Every permutation on three symbols is \(j\mapsto \epsilon j+c\pmod3\), with an unknown \(\epsilon=\pm1\) and offset \(c\). A cyclic shift by native residue \(n\) becomes a lab displacement \(r=\epsilon n\). The diagonal phases do not change this displacement. If there is no jump, the native clock becomes \(MZM^\dagger\propto Z^\epsilon\), independently of the phases and offset.

At each contact prepare a target and memory in \(\sum_{j=0}^2|j,j\rangle/\sqrt3\). Send only the target through the sample. At readout project onto the three possible target–memory level differences. A measured difference \(r=\pm1\) reports its laboratory sign. If the difference is zero, measure in the three-dimensional Fourier basis of \(\{|j,j\rangle\}\), recording the clock index \(m=0,\pm1\). This is a single ordinary five-outcome measurement per pair and needs no communication between the contacts. All quantum operations are in the lab basis.

Write \(p_i(n)\) for the wrapped net-jump probabilities and \(a_i\) for the no-event probability. For a collective clock-and-shift kick put \(w_i=p_i(0)\). For independently recorded edge transitions put \(w_i=a_i\). The probabilities of the five outputs, conditional on orientation \(\epsilon\), are
\[
 P_i(r)=p_i(\epsilon r)\quad(r=\pm1),\qquad
 P_i(r=0,m)=w_i\,1_{m=\epsilon}+[p_i(0)-w_i]/3 .
\]
In the collective model even a nonempty sequence returning to the original residue gives the pure clock. In the resolved-edge model a nonempty return leaks the starting level to the bath, so the conditional clock index is uniform. Both statements follow directly by applying the physical Kraus operators to the maximally entangled input.

## An ordinary decision that beats the route quadrature

Let \(d_i=p_i(1)-p_i(-1)\) under the positive-current alternative; reversing the current negates both \(d_i\). When just one state displacement is zero, multiply its clock index sign by the other displacement sign. Give the vote opposite polarities for the two possible locations of the zero, chosen for the comparison. Assign a fair guess if the product is zero or there is no unique zero. Its decision bias is \(|w_1d_2-w_2d_1|\), where success is one half plus half the bias. The same bias holds for either hidden orientation. In the resolved-edge model the ideal route-quadrature bias is exactly \((\sqrt3/2)|a_1d_2-a_2d_1|\). Whenever that fringe carries a nonzero sign, this ordinary circuit has strictly greater bias for the same two windows, for **every** allowed permutation and set of phases. The switch's target and route jointly could supply additional information under this weaker frame prior. This comparison addresses the proposed phase measurement.

For equal and opposite sinusoidal windows the two contributions have opposite signs. With a positive-bias response \(d\) in the second window, the rule above gives bias \(2w|d|\), including unknown drive phase in the stated range. For general windows or more calls, use the five-outcome likelihood. Multiply the probabilities for each call, average the two products over the possible common \(\epsilon\), then choose the more likely sign. Reflection symmetry, with randomized ties, makes this rule equally successful at either actual orientation. The likelihood is simple enough to enumerate all records.

| Sensing task and physical model | Conventional level-resolving probes | Ideal routed phase or cyclic-count readout |
|---|---:|---:|
| Sinusoidal sign, collective shifts, largest phase error \(20^\circ\) | 60.2537% | 57.4082% |
| Same windows, resolved transitions | 60.1140% | 58.7591% |
| Constant current, collective shifts, dwells \(0.03,0.57\) in mean-jump units | 62.1264% | 59.1640% |
| Three equal calls at mean 0.20, collective shifts | 68.1292% | 61.6556% |
| Three equal calls at mean 0.20, resolved transitions | 68.1116% | 63.7490% |

These are single-experiment probabilities for an ideal ordinary readout and an ideal route readout. The ordinary rule uses neither an auxiliary bath detector nor a separately calibrated native clock. For the opposite windows its decision polarity stays fixed throughout the allowed drive-phase range. The cyclic count comparison uses independent random counts across the three cells. [Three equal calls](../02-open-systems/poisson-qutrit-noise.md) · [Resolved ring transitions](../02-open-systems/resolved-qutrit-edges.md) · [Two adjustable dwells](../02-open-systems/two-duration-jump-direction.md)

Even imperfect knowledge of the projectors suffices locally. If the actual common dressing lies within operator norm \(\varepsilon\) of some monomial unitary up to global phase, the trace-norm change of a single channel on any entangled input is at most \(4\varepsilon\), by replacing its two dressing factors individually. Over \(k\) contacts a binary success probability changes by at most \(2k\varepsilon\). The two-route phase readout remains frame-invariant. In the resolved sinusoid example, \(\varepsilon=0.003\) still leaves the ordinary lower bound above the ideal routed readout. This is a conservative sufficient tolerance; it does not locate the actual crossover.

The distinction matters for an energy-resolved device. A common unknown labeling of three resolved lines gives the ordinary receiver the calibration resource above. A physical spin-one sample in an unknown spatial orientation instead mixes the magnetic levels coherently and requires its own comparison. A fully unknown three-mode unitary remains a different sensing port. [Check of the measurement, probabilities and decision bounds](check_unlabelled_qutrit_levels.py)
