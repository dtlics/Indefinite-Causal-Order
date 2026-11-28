# Distinguishing two random-phase frequencies with an adjustable retarder bias

A source produces a 12.5 Hz or 25 Hz sinusoid with peak rotation \(a=0.30\) rad. Sample it twice, 40 ms apart, during one burst. Its initial phase is uniform and independent on the next burst. A moving Wilson-loop receiver with 80% survival and 90% visibility on each sample reaches **95% equal-prior success in 3,327 bursts**. In 16 transported modes, an ideal stationary two-site receiver needs **at least 28,112,012 bursts**, even with an adjustable target-retarder bias, adaptive classical control and retained quantum memory. Each burst uses two independently masked four-link exposures. This is a comparison of two ways of reading a sealed multimode transducer. Direct access to the waveform changes the result. [Wilson-loop contact model](../../03-models/noncentral-wilson-sensing.md) · [Exact finite-count verifier](check_random_phase_bias.py)

## What can be learned from a single sample

Let \(U_j=a_j\cos(\phi+\omega t_j)\). At sample \(j\), a bias \(\delta_j\) gives the hidden rotation conjugate eigenvalues \(e^{\pm i(\delta_j+U_j)}\) in equal multiplicities, so \(d\) is even. Its normalized real trace is \(w_j=\cos(\delta_j+U_j)\). The carrier can read a sign with conditional mean \(w_j\). The strongest stationary receiver on one completed exposure is equivalent to the same sign with a good flag of probability \(p=1/d^2\). A failed flag carries no information. This conditional simulation allows correlations in the two signal samples while requiring *independent mode mixers for each exposure*, also within a burst. The stations can pre-share entanglement and receive a joint readout after the two openings. [Stationary flagged-sign equivalence](four-link-holonomy.md)

Every single-sample record has the same distribution at the two frequencies, at **every** fixed bias. Its sign mean is \(\cos\delta_j\,J_0(a_j)\), obtained by averaging the uniform source phase. A tunable analyzer, a dark port or a coherent choice of the ordinary probe state cannot reveal the frequency from one such sign program. The two candidate frequencies must give the same integrated pulse amplitude. In finite windows that assumption requires sufficiently short sampling or calibrated filter responses.

For arbitrary \(\omega\) set \(\lambda=\omega(t_2-t_1)\) and \(r_\pm^2=a_1^2+a_2^2\pm2a_1a_2\cos\lambda\). The two nonzero joint moments entering the sign probabilities are

\[
 A_\lambda=\mathbb E\cos U_1\cos U_2=\tfrac12[J_0(r_-)+J_0(r_+)],\qquad
 B_\lambda=\mathbb E\sin U_1\sin U_2=\tfrac12[J_0(r_-)-J_0(r_+)].
\]

The joint law is invariant under simultaneous sign reversal of \(U_1,U_2\). Hence the sign-product mean is \(\cos\delta_1\cos\delta_2 A_\lambda+\sin\delta_1\sin\delta_2 B_\lambda\). For two frequency alternatives the greatest one-burst total variation, conditional on two successful exposures, is exactly \(\max(|\Delta A|,|\Delta B|)/2\). Each joint sign probability changes by its signed correlation difference divided by four. This gives the bound by the largest singular value of \(\operatorname{diag}(\Delta A,\Delta B)\), also if the second bias is chosen after seeing the first sign. Taking both biases at 0 or both at \(\pi/2\) attains it.

Here the two lags are \(\pi\) and \(2\pi\). Thus \(U_2=-U_1\) or \(U_2=U_1\). Both have the same even moments and

\[
 B_\lambda=\pm b,\qquad b=\tfrac12[1-J_0(0.60)]=0.04399756825\ldots .
\]

At \(\delta_1=\delta_2=\pi/2\) the product is a single binary observation of mean \(\pm b\) and each marginal is fair. At zero bias in both samples, even the whole pair of intrinsic signs is frequency-blind. An amplitude-presence test has different physics: against an absent tone, a single ideal zero-bias dark event has probability \([1-J_0(a)]/2\simeq a^2/8\) under the signal and zero under the null. Such power detection can outperform noisy sign correlations for deciding whether a field is present.

## Why near-dark counts and adaptive biases cannot remove the stationary cost

The one-burst total-variation optimum alone would leave open a better repeated-burst experiment built around rare high-likelihood counts. Grant the receiver the complete stationary flag and sign data, including the first sign \(i\) before choosing the second bias \(\delta_2(i)\). Conditional on both flags being good, the two distributions take the form

\[
 P_\pm(i,j)=P_*(i,j)\pm b\,u(i,j),\qquad
 u(i,j)=ij\,\sin\delta_1\sin\delta_2(i)/4.
\]

The midpoint is \(P_*(i,j)=\mathbb E[(1+i\cos\delta_1\cos U_1)(1+j\cos\delta_2(i)\cos U_2)]/4\). The joint even moments defining it agree under both hypotheses. Jensen's inequality for the reciprocal and the elementary bound

\[
 \frac12\sum_{j=\pm1}\frac{\sin^2\delta}{1+j\cos\delta\,z}
 =\frac{\sin^2\delta}{1-\cos^2\delta\, z^2}\le1,\qquad |z|\le1,
\]

give \(\sum_{ij}u(i,j)^2/P_*(i,j)\le1\), by summing the second sign first and the first sign second. Endpoints with zero probabilities follow by continuity. Since \(\sqrt{1-y^2}\ge1-y^2\), the affinity \(\sum_{ij}\sqrt{P_+(i,j)P_-(i,j)}\) is at least \(1-b^2\). All cases with one or both flags missing have identical distributions across hypotheses. The unconditional stationary affinity is therefore at least \(1-p^2b^2\).

Across independent bursts, the conditional bound holds after every possible record of previous signs, flags, and classical control choices. Iteration and the affinity bound on total variation give

\[
 D_N\le\sqrt{1-(1-d^{-4}b^2)^{2N}}.
\]

The classical sign programs also suffice to simulate strategies that keep ancillary quantum memory across completed exposures. This bound covers independently chosen classical retarder settings and a more permissive classical feedback round than two physically separated stations may possess. Coherent quantum control of the hidden retarder bias, a phase pilot, interleaving unfinished operations, or transporting quantum information between stations during one exposure changes the access model. The [ordinary travelling-memory analysis](interleaved-holonomy.md) addresses a distinct comparator; its fixed-quadrature bound cannot be assigned the stationary \(d^{-4}\) factor.

| Modes \(d\) | Ideal stationary bursts required for 95% success |
|---:|---:|
| 2 | \(\ge 6{,}863\) |
| 4 | \(\ge 109{,}813\) |
| 8 | \(\ge 1{,}757{,}001\) |
| 16 | \(\ge 28{,}112{,}012\) |

In the weak field \(b=a^2/2+O(a^4)\). Ideal stationary receivers thus need order \(d^4/a^4\) independent bursts. Reading the quadrature signs on both good flags and taking their product attains that scaling. The moving receiver needs order \(1/a^4\) at fixed visibility and survival.

## Finite moving readout and practical controls

Independent sign errors and flagged losses give a registered sign product of mean \(\pm0.9^2b\) on a fraction \(0.8^2\) of attempts. Single surviving signs are fair. Sum the registered products and make a fair choice on ties. The exact error is the binomial majority tail averaged over the binomial number of registered products. It is **5.00229%** at 3,326 bursts and **4.99974%** at 3,327. These count 6,654 attempted exposures, including all losses. Burst preparation, dead time and the 40 ms separation also enter an elapsed-time comparison.

An ordinary linear pickup that directly resolves the sign of the real field at both times solves this example in **one burst** in the noiseless limit: the two signs agree at 25 Hz and disagree at 12.5 Hz, except at a zero crossing of probability zero. Granting access to that pickup or a bright phase-coherent reference could matter more than routing the quantum probe. The relevant experimental question is whether only the buried multimode rotation is observable at the allowed dose.

For a damped oscillation with a shared random initial phase within each burst, use the different calibrated \(a_1,a_2\) at the two times. An independent Brownian phase increment of variance \(2D\tau\) averages \(A_\lambda,B_\lambda\) over \(\lambda+\xi\), \(\xi\sim N(0,2D\tau)\). For hypotheses separated by \(\pi\) in their lag phase the even moment still agrees and the odd correlation still reverses. Its weak-field magnitude at the two antinodes becomes \(a_1a_2 e^{-D\tau}/2\) to leading order. The stationary bias bound applies with this modified correlation when each burst restarts independently.

Independent resets must be established experimentally. Gain-switched optical sources provide an example in which phase randomization can be measured and can fail at high repetition rates. Both samples of a doublet must share one original burst. The numerical example here assumes complete reset and a tone of unchanged amplitude across the two sample times. [Shakhovoy et al., phase randomness in semiconductor laser pulses](https://doi.org/10.1103/PhysRevA.107.012616)
