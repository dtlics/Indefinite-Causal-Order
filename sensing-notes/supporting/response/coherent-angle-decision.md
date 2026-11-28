# Sensing a small angular offset with a persistent quantum register

A specimen has four possible relative director angles in one configuration and four interleaved angles in the other. Which angle is present is unknown and persists across four fresh captures. For a specified spin-one transducer with 3.24° rms local angular jitter, **four coherent calls distinguish the two configurations with 90.73% success**. Storing the best balanced single-capture phase qubit from each call, then making any joint measurement, gives only **55.09%**. Both experiments obtain four pairs of local settings. The difference is operational: a physical sensing channel can act directly on an existing superposition. An individual output state captures less of that capability. [Single-capture angular measurement](fourfold-orientation.md) · [Oracle distillation as a channel-synthesis task](https://arxiv.org/html/2609.31596v1)

## Physical model and exact decision

Let \(k=4j\) for an integer spin \(j\), and let \(n\) denote the number of *pairs* of contacts. The two equal-prior hypotheses are \(h=0,1\). At the start of a run choose a private label \(s\) uniformly from \(0,\dots,n-1\). The same hidden relative offset
\[
\theta=(2\pi s+\pi h)/n
\]
applies to all \(n\) captures. On each capture draw a fresh common laboratory-frame azimuth \(\Phi\) uniformly. The two sampled directors have angles
\[
\phi_A=\Phi+2\pi l_A/k+\xi_A,\qquad
\phi_B=\Phi-\theta/k+2\pi l_B/k+\xi_B .
\]
The integers \(l_A,l_B\) are independently uniform modulo \(k\). The independent Gaussian jitters have standard deviation \(\sigma\) in each local angle, with all angles understood modulo \(2\pi\). Thus the only nonconstant joint moment accessible in one pair of equatorial spin rotations is
\[
z=\mathbb E[e^{ik(\phi_A-\phi_B)}\mid\theta]=r e^{i\theta},
\qquad r=e^{-k^2\sigma^2}.
\]
Higher angular moments exist in the specimen but a single use of each spin rotation has angular frequency at most \(k\) in probabilities. The two physical ports share a domain and can have different preferred directions. Their individual laboratory-frame marginals are identical. This is an \((A,B)\) relative-angle experiment.

Prepare the spin in \(+j\). A switch of the two captured \(\pi\) rotations returns the spin to \(+j\) on both routes. Up to the convention for labeling its routes, the control experiences a qubit channel that preserves populations and multiplies an off-diagonal matrix element by \(z\). Prepare the control in \(|+\rangle\), retain it across all \(n\) independent captures, and measure \(X\) at the end. Its mean is \(r^n(-1)^h\), since \(n\theta=2\pi s+\pi h\). Equal-prior success is
\[
P_{\rm coherent}=(1+r^n)/2 .
\]

**Optimality with one spin rotation per sampled director.** Every one-pair experiment is reproduced by the following hypothetical source, including interference with bypass paths. With probability \(1-r\) supply two independent uniform angles. With probability \(r\) supply a uniform common azimuth and an angle difference uniform on \(\theta/k+2\pi l/k\). The true source and this mixture have identical moments through degree \(k\) in each angle. This establishes equality of the whole averaged pair process in the stated interface. In the informative alternative that process is a constant plus terms proportional to \(e^{\pm i\theta}\). In \(t\) informative captures an arbitrary circuit, including coherent memory and a controlled order, has dependence of degree at most \(t\) on \(\theta\). If \(t<n\), averaging over \(s\) makes its output identical under the two hypotheses. All \(n\) captures are informative with probability \(r^n\); even a perfect discriminator on that branch gives trace distance at most \(r^n\). The retained-control test attains the bound. Additional exposures to a single captured director or a direct image of its angle exceed this access model.

**What is lost by resetting.** A balanced program from one capture is \(\tau_z=(I+\operatorname{Re}z\,X+\operatorname{Im}z\,Y)/2\), in a calibrated phase convention. In \(\tau_z^{\otimes n}\), the two mixtures over \(s\) differ only in the matrix element between the all-zero and all-one strings and its conjugate. Its difference has magnitude \(2(r/2)^n\). The exact optimal success after storing all \(n\) programs is
\[
P_{\rm stored}=(1+2^{1-n}r^n)/2 .
\]
Preparing separate, possibly unbalanced query qubits independently of the data cannot improve this bound, even with local reference ancillas and a final joint measurement on all outputs of these phase channels. A purified local input has branch amplitudes of norms \(\sqrt{p_i},\sqrt{1-p_i}\); only the extreme cross term survives the grid average, and its trace norm is at most \(r^n\prod_i\sqrt{p_i(1-p_i)}\le(r/2)^n\). In contrast, an entangled input \((|0^n\rangle+|1^n\rangle)/\sqrt2\) to all \(n\) channels at once attains the coherent optimum. This replaces temporal memory with entanglement across captures if those captures can be offered in parallel.

The finite advantage over separate programs also has a conventional spin implementation. A spin and a protected reference can make a relational Ramsey superposition spanning \(2j\hbar\). Two ordinary forward rotations then supply the same qubit phase channel. Encoding the logical control into this spin–reference subspace and decoding after the pair lets it accumulate the same \(n\) phases. If each source instead acts only through the co-rotating spin contacts and all available ordinary controls must preserve joint energy diagonality, even conditional on \(s,\Phi\) all low harmonics vanish. That ordinary reader remains at chance. The comparison therefore distinguishes the benefit of coherent accumulation from the separate question of whether it requires a switch on a particular device.

## A gate on unknown data, and the cost of making it reliable

For this binary hypothesis an entire block of \(n\) two-site captures is equivalent to **one classical bit \(h\) read with flip probability \(e=(1-r^n)/2\)**. The equivalence concerns the full spin-contact experiment, including strategies that carry quantum data between blocks. The forward direction is the control readout above. The converse needs more than the one-block success bound because a different receiver might sometimes announce exceptionally reliable trials. Here is a simulator that rules out that possibility for the full block.

Let \(b'\) be the noisy bit, and choose an independent uniform \(s\). Draw \(n\) independent real noise values \(W_i\) as in the physical relative phase, so that \(\mathbb E e^{iW_i}=r\). Write \(\bar W=n^{-1}\sum_i W_i\). In the simulator use relative phases
\[
\alpha'_i=(2\pi s+\pi b')/n+W_i-\bar W.
\]
Supply the corresponding pair of physical angles with uniform common azimuth and random \(2\pi/k\) director sectors. Every accessible term from all \(n\) pairs has a factor \(\mathbb E e^{i\sum_i d_i\alpha_i}\) with \(d_i\in\{-1,0,1\}\), because the random sectors erase every angular harmonic except zero and \(\pm k\). Averaging over \(s\) kills the term unless \(\sum_i d_i=0,\ n,\) or \(-n\). In the first case subtracting \(\bar W\) changes nothing and all noise moments match. In the last two cases all \(d_i\) have the same unit sign. The corrected noise sums to zero, and \(\mathbb E(-1)^{b'}=(-1)^hr^n\), exactly the original extreme moment. The simulator therefore matches the full collection of allowed joint process moments and supplies every ordinary or routed measurement using only \(b'\).

Now draw a **new independent nuisance label \(s\) for each block**, holding the physical hypothesis \(h\) fixed. Reading one bit per block and taking majority with fair ties is optimal, even over coherent joint processing of blocks. To implement \(Z^h\) on unrelated quantum data, use the estimate \(\widehat h\) to apply \(Z^{\widehat h}\). The worst-case half-diamond error equals the bit error. Conversely, a better simulator of the gate would distinguish the hypotheses better on a \(|+\rangle\) input. This is distillation of a **scalar physical response**. A phase operation indexed by many unsampled specimen locations requires additional address coherence.

The separately stored balanced qubits allow an exact erasure flag. Project \(\tau_z^{\otimes n}\) onto the span of the all-zero and all-one strings. The event has probability \(w=2^{1-n}\), independent of \(h\). Conditional on it, an \(X\) read in that two-dimensional subspace yields exactly the same bit with error \(e\). After the grid average, all complementary weight sectors are independent of \(h\), and have no coherence with this subspace. The two hypothesis states thus commute, so even a collective measurement over blocks is equivalent to reading these erasure flags and bits. The best decision takes majority only among the non-erased bits.

At \(n=4,r=.95\), **20 captured pairs** (five coherent four-pair blocks) suffice for less than 1% gate error, achieving **0.691%**. The balanced-state storage experiment needs **212 captured pairs** (53 blocks) for the same target, achieving **0.994%**. Fifty-two stored-state blocks give 1.057%. These figures include every capture and exploit all informative storage flags. They assume ideal control and storage and a fresh nuisance label per block. If the label persists across blocks the converse requires a new analysis. [Finite-block error calculation](check_coherent_angle_decision.py)

## Comparison with a camera at the same number of captures

Suppose a camera returns both angles every time, with additional independent Gaussian angular error of standard deviation \(s_c\) on each angle. For this model the complete camera data reduce to noisy wrapped observations \(\alpha_i=k(\widetilde\phi_{A,i}-\widetilde\phi_{B,i})\) of the same \(\theta\). Uniform domain rotations and the random director sectors carry no extra hypothesis information. Put \(r_c=r\,e^{-k^2s_c^2}\). For exactly \(n\) captures, the optimum camera decision is the sign of \(\cos S\), where \(S=\sum_i\alpha_i\) modulo \(2\pi\). Its success is
\[
P_{\rm camera}=\frac12+\frac2\pi\sum_{\ell=0}^\infty
 \frac{(-1)^\ell}{2\ell+1}\,r_c^{\,n(2\ell+1)^2}.
\]

To see sufficiency, lift the observations to independent Gaussians around \(\theta\). Their sum is independent of all differences from the last observation because the noises have equal variances. Wrapping the sum and the differences preserves this independence. Together they determine the original wrapped observations up to a common shift by \(2\pi/n\), and all such shifts have equal likelihood under either hypothesis by the uniform prior on \(s\). The wrapped sum has a normal density centered at zero or \(\pi\). A wrapped normal is largest nearer its center on the circle, as also follows from the product representation of its theta-function density. Hence the likelihood test is the stated sign. Expanding that sign in cosines gives the series.

Take \(j=1,\ n=4,\ r=.95\). Relative offsets differ by **11.25°** between the two interleaved grids. A new local angle draw has **3.244° rms jitter** at each site, even with perfect readout. All figures below count four captured pairs.

| Acquisition and readout | Equal-prior success |
|---|---:|
| Phase channel applied four times to one qubit | **90.7253%** |
| Four separately prepared balanced phase states, optimal joint readout | **55.0907%** |
| Direct orientation camera with perfect angle readout | **98.5799%** |
| Direct orientation camera with 5° rms readout error per site | **81.8080%** |
| Switched register, 98% visibility and 90% usable captures per pair | **74.6456%** |
| Direct orientation camera with 7° rms readout error per site | **69.9475%** |

The ideal spin readout overtakes this camera above **3.445°** rms instrumental error at each site. With the stated visibility and erasures the crossover is **6.176°**. The noisy switched row uses independent phase flips and independent, sign-blind erasures that invalidate the four-capture readout upon any loss. A failed block is guessed fairly. The resulting success for this receiver is \([1+(\eta Vr)^n]/2\). Many spatial pairs from the same image, correlated localization errors, order switching time, and illumination dose all require different resource accounting. Real image-based fourfold measurements demonstrate that direct angular data are a serious comparator. The proposed spin-to-director transducer and its routing remain unverified in a material. [Colloidal angular-correlation experiment](https://www.nature.com/articles/s41467-020-15723-w) · [Numerical and finite phase-grid checks](check_coherent_angle_decision.py)
