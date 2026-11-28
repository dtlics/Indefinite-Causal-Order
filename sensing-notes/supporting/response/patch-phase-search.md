# How a shared phase jitter limits the search for one angular defect

Suppose a calibrated array of \(K=RB\) pixels contains one angular defect. The array has \(R\) known patches of \(B\) pixels. Phase jitter is identical within each patch, independent between patches, and fresh on each exposure. At **zero single-pixel visibility**, a 4,096-pixel array divided into patches of 64 permits **certain localization in at most 512 coherent exposures**. If every pixel instead has independent jitter of the same strength, the output of every exposure is identical for every possible defect. The size of the spatially coherent region is a measurable resource in this model.

## Access and optimal query count

One exposure supplies one coherently addressed phase response. Let \(Q\) denote the inactive response (all bypass addresses), \(P_i\) the active pixel \(i\), \(P_g\) the sum over the pixels of patch \(g\), and \(P=I-Q\). The marked pixel \(j\) has known phase \(z=e^{i\Delta}\ne1\) relative to its nominal value. It persists for the experiment. One call applies

\[
 (Q+\textstyle\sum_g s_g P_g)O_j,\qquad O_j=I+(z-1)P_j.
\]

The unobserved signs have known mean \(c\), with \(0\le c\le1\) after calibrating a common active phase. The same channel results from independent continuous unit-modulus patch phases with the same first moment. Bypass–active coherence is attenuated by \(c\), cross-patch active coherence by \(c^2\), and within-patch coherence is preserved. The tester has arbitrary protected memory and adaptive controls between calls. Each excitation that uses an independently refreshed array counts as one query. Simultaneous probes sampling the same phase realization would give another interface. [Angular array and two forward-order spin implementations](../../05-oracles/spatial-phase-filtration.md)

Write \(a=|1-z|=2|\sin(\Delta/2)|\) and \(p=1-c^2\). For **\(B\ge3\)**, the optimal number of queries for fixed worst-case confidence, for example 90%, is

\[
 \boxed{\quad\Theta\!\left(\max\left\{\frac{\sqrt K}{a},\ \min\left(\frac{Kp}{a^2},\frac{K}{a\sqrt B}\right)\right\}\right).\quad}
\]

When \(p\lesssim a/\sqrt K\), the whole array supports the ideal search scaling. As \(p\) increases, a coherent search can use groups of roughly \((a/p)^2\) pixels. Once that size falls below \(B\), each physical patch still supports a full coherent search on its own. In particular, at fixed contrast and fixed nonzero \(p\), increasing the size of each common-jitter patch gives a \(\sqrt B\) improvement over a linear scan. The comparison counts queries to the phase response. Both calibrated spin implementations in the linked model compile it. A conventional interferometer with direct access to this phase mask and the same spatial operations also realizes the search. Acquisition of a whole image or a pilot measurement of the individual patch phases would require its own photon and time budget.

## Why an adaptive receiver cannot go faster

The null channel has Kraus operators \(Q+cP,\sqrt p P_1,\dots,\sqrt p P_R\), where the last \(R\) projectors label patches. Let \(V\) be its isometry. On hypothesis \(j\), use \(VO_j\) and attenuate the environment amplitude of the patch containing \(j\) by \(1-t\), with \(0<t\le1\). The resulting contraction \(W_j\) describes a retained part of the real output. Tracing its environment gives a positive substate of the actual output after any sequence of controls and queries. Write \(g=g(j)\). Then

\[
 V^\dagger W_j=(I-ptP_g)O_j,\qquad I-W_j^\dagger W_j=pt(2-t)P_g.
\]

Let \(X\) be the purified null state and \(Y_j\) its retained marked counterpart. The one-step increase of \(\|X-Y_j\|^2\) is \(2\Re\langle X|(I-V^\dagger W_j)|Y_j\rangle-pt(2-t)\|P_gY_j\|^2\). Complete the square separately on the marked pixel and the rest of its patch. Summing over all possible marks bounds the increase by

\[
 C_B(t)=\frac{Bpt}{2-t}+\frac{a^2(1-pt)}{pt(2-t)}.
\]

Indeed the squared linear coefficient is \((pt)^2\) on an unmarked member and \(|1-(1-pt)z|^2=(pt)^2+(1-pt)a^2\) on the mark. The reference active probabilities sum to at most one. Controls between queries preserve the bound. At the final readout, let \(q_j\) be the null probability of reporting \(j\). The retained probability of reporting anything else is at most the actual error under \(j\). Applying the reverse triangle inequality to all these complementary outcome amplitudes in direct sum, average error \(\le\delta\) requires

\[
 T C_B(t)\ \ge\ K\big[\sqrt{1-1/K}-\sqrt\delta\big]_+^2.
\]

Taking \(t=\min\{1,a/(p\sqrt B)\}\) bounds \(C_B(t)\) by twice \(\max\{a\sqrt B,a^2/p\}\). The best finite coefficient from this proof is smaller. Allow a complex retention amplitude \(\lambda\), set \(v=c^2+p\lambda\), \(\xi=c^2/p\), and minimize

\[
 \frac{(B-1)|1-v|^2+|1-zv|^2}{p-|v-c^2|^2/p}.
\]

At its minimum \(L\), subtracting \(L\) times the denominator from the numerator leaves a nonnegative square in \(v\). Its minimum vanishes when \(L^2-\xi a^2 L-(B-1)a^2=0\). Thus the terminal bound also holds with \(C_B(t)\) replaced by \(L=[\xi a^2+\sqrt{\xi^2a^4+4(B-1)a^2}]/2\). The minimizing \(v=(B-1+\bar z+\xi L)/(B+L/p)\) is admissible for \(B\ge2,\ p>0,\ z\ne1\), because at equality the positive numerator equals \(L\) times the denominator.

Separately, an ideal query can simulate the noisy query by adding sampled phases. The ideal-oracle hybrid gives \(T\ge [(1-\delta)K-1]/(a\sqrt K)\). Under the null, the single-step trace-distance change for mark \(j\) is at most \(a\sqrt{\langle P_j\rangle}\). Summing and telescoping proves the claim under the promise of one mark. Earlier work examines the Grover algorithm under localized dephasing, all-strategy lower bounds under address dephasing, and stochastic quantum arms. [Reitzner and Hillery](https://doi.org/10.1103/PhysRevA.99.012339) · [Rosmanis](https://arxiv.org/abs/2309.14944) · [Buchholz, Kübler and Schölkopf](https://quantum-journal.org/papers/q-2025-03-25-1672/)

At \(c=0\) a shorter finite lower bound follows by pinching the input into patch sectors immediately before the phase query. For null patch probability \(w_g\) and pixel probability \(w_j\), the one-step trace-distance change is at most \(a\sqrt{w_g w_j}\). Summing first over each patch bounds the change by \(a\sqrt B\) per query. Thus 90% success on 4,096 pixels with \(B=64,\ z=-1\) needs at least **231 queries**, even for a quantum memory and bypass.

## A search and an internal check of its answer

On active addresses alone the noise has the exact representation \((1-p)\,\mathrm{id}+p\,\mathcal D\), where \(\mathcal D\) removes coherence between patches. Inside one patch the noise is harmless. In a chunk of \(M\ge3\) pixels, start in the uniform state \(|s\rangle\) and iterate \([I+(z-1)|s\rangle\langle s|]O_j\). With a mark present, on a noise-free run this produces its label with constant probability in \(O(\sqrt M/a)\) calls. In the two-dimensional search subspace the iteration divided by \(z\) has eigenvalues \(e^{\pm i\theta}\) with \(\cos\theta=1-a^2/(2M)\). After \(k=\lfloor\pi/(2\theta)\rfloor\) iterations its marked amplitude is

\[
 M^{-1/2}\!\left[\cos(k\theta)+\frac{1-\bar z-a^2/(2M)}{\sin\theta}\sin(k\theta)\right].
\]

The real part of the coefficient of \(\sin(k\theta)\) is nonnegative. Its numerator has magnitude at least \(a(1-1/M)\). Also \(\sin(k\theta)\ge\cos\theta\ge1/3\), giving success at least \(4/81\). The usual \(\pi\)-phase search has substantially better constants. [Grover](https://arxiv.org/abs/quant-ph/9605043) · [Høyer on arbitrary phases](https://arxiv.org/abs/quant-ph/0006031)

To check a candidate, compare it interferometrically against two distinct other pixels in its own physical patch, in two separate experiments. An equal superposition of a pair, exposed \(L=\lceil\pi/(2|\Delta|)\rceil\) times for \(0<|\Delta|\le\pi\), gives an antisymmetric outcome with probability \(\sin^2(L\Delta/2)\ge1/2\) when exactly one is marked, and zero when neither is marked. Accept only after two antisymmetric outcomes. A wrong candidate can have at most one marked reference and can never pass. A correct candidate passes with probability at least \(1/4\), and with certainty for \(z=-1\).

Scan either one patch at a time or chunks made of whole patches with sizes of order \(\min\{K,(a/p)^2\}\). Use the chunk option for \(p\le1/2\) when that many pixels fit at least one patch. Round chunk sizes to multiples of \(B\), allowing a smaller final chunk. In a chunk with multiple patches, the probability of avoiding cross-patch pinching in all the Grover iterations is \((1-p)^k=\Omega(1)\). Candidate verification always occurs inside one physical patch. A constant number of scans achieves 90% success without any false verification. For \(p>1/2\), scanning single patches achieves the displayed order since \(a\le2\) and \(B\ge3\).

For the finite example, take \(z=-1\). Compare two pixels of one patch. If their phases agree, both are clean. If their phases differ, any third pixel is clean. With this clean reference, prepare each of the other \(B-1\) candidates with amplitude \(\sin[\pi/(4k+2)]\le1/\sqrt{B-1}\), putting the remaining amplitude in the reference. Choose the smallest nonnegative integer \(k\) satisfying the inequality. Exactly \(k\) ordinary Grover iterations place all amplitude on a mark if present. Comparing the output to the reference rejects each empty patch with certainty. The budget is at most \(R(k+2)\), hence \(64(6+2)=512\). All these exposures stay within a single patch and work for every \(c\).

## Singletons and doubletons

* **One pixel per patch.** At \(c=0\) all defect positions induce the same channel. For a \(\pi\) mark and \(0<c\le1/2\), finding it costs \(\Theta(K/c^2)\). For the lower bound, rephase the marked patch emission and apply the real retention factor \(p/(1+c^2)\). Completing the same square gives summed progress at most \(4c^2/p\) per call. For the upper bound use a local active–bypass Ramsey comparison, whose output sign has mean \(+c\) on ordinary pixels and \(-c\) on the mark. Run a knockout bracket, sampling each contender \(O(c^{-2}(d+1))\) times in round \(d\) and retaining the smaller estimate. The probability of eliminating the mark can be bounded by \(0.1\,2^{-d}\) in each round \(d\ge1\), and the costs sum to \(O(K/c^2)\). The companion calculation covers all known phases and visibilities. [Optimal independent-pixel search](../../05-oracles/defect-search-bound.md)
* **Two pixels per patch, \(\pi\) mark.** With \(c=0\) a symmetric two-pixel probe determines whether a patch contains the defect in one call. Exchanging the marked member of a given doubleton multiplies the whole active patch by \(-1\), which disappears under averaging. Even arbitrarily many calls give at most 50% success for the full label under a uniform prior. For weak nonzero bias the cost is \(\Theta(R+c^{-2})\). Scan the patches, then compare one member of the identified patch against the bypass. Conversely the patch lower bound above is \(\Omega(R)\) at weak bias. For two member hypotheses, flip the sign of the entire hidden patch in one description. The two channels can then be simulated by sign draws with opposite biases. Every \(T\)-call receiver is a processing of those draws, so its relative entropy is at most \(2T c\operatorname{atanh}c\). A single-pixel Ramsey readout in the known patch observes that biased-coin experiment exactly.
* **A doubleton at another angle.** A mark with \(z\ne\pm1\) has opposite *relative* phases in the two member hypotheses. Even at \(c=0\), a balanced pair exposed \(q\) consecutive times has trace distance \(|\sin(q\Delta)|\) between them. An exact \(\pi\) mark and a small offset from \(\pi\) therefore have different identifiability and acquisition times.

**How uniform must the jitter really be?** Suppose each pixel also picks up a fresh independent factor of mean \(u\), in addition to its common patch phase. This channel can be simulated from the independent-pixel channel by adding the patch jitter for free. For a \(\pi\) mark the singleton bound therefore imposes \(T=\Omega(K(1-u^2)/u^2)\) for fixed confidence. Preserving the \(R\sqrt B\) cost as \(B\) grows requires \(1-u^2=O(B^{-1/2})\). On a specimen, the surviving within-patch pair fringe has visibility \(u^2\) even when the single-pixel fringe vanishes.

This threshold also suffices asymptotically for \(B\ge3\) and the \(\pi\) mark. Inside one patch a Grover run of \(O(\sqrt B)\) calls avoids independent dephasing with probability \((u^2)^{O(\sqrt B)}=\Omega(1)\). A constant number of runs per patch puts the true mark on the resulting list with high probability. For each candidate compare separately to two other members of its patch. Both pair fringes have mean \(-u^2\) for the true mark. A false candidate has at least one fringe with mean \(+u^2\). Repeated comparisons in a knockout bracket protect the true mark in round \(d\) using \(O((d+1)/u^4)\) calls per contender. Summing the geometrically falling list sizes gives \(O(R/u^4)\) additional calls. Constants in this construction depend on the allowed value of \((1-u^2)\sqrt B\) and the target confidence.

The calculations assume a known patch assignment, a calibrated defect phase and stable coherent spatial addressing. Measuring two-pixel fringes across spatial separations tests the assumed patch structure. [Reproduce the patch channels, inequalities, search amplitudes and finite example](check_patch_phase_search.py)
