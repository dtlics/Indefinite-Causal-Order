# Measuring a weak phase around four driven transitions

Consider a sample with four resolved energy levels. A transverse drive can take it from one corner of the transition square to the opposite corner along two routes. A weak quadrature component on one transition changes the phase difference between those routes. **Two switched resonant pulses convert that difference into a phase on a probe qubit.** In the model below, twenty pulse pairs distinguish \(+4.5^\circ\) from \(-4.5^\circ\) with **95.23% success** at 99.5% visibility per pair. A receiver restricted to one fixed order of the two drive families has exactly 50% success with any number of fresh packets under the stated preparation and phase-reference conditions.

An ordinary experiment can recover the phase if a drive can be split around the other. It can also interrogate the two routes simultaneously. The latter is already a laboratory technique. Chen et al. coherently coupled four Rydberg levels with four phase-stable microwave tones and measured the effect of a *programmed* loop phase in the single-atom dynamics. Lienhard et al. observed a hopping phase that depends on the occupation of another site in a different Rydberg geometry. The proposed sensing target is an **unknown change** in a transition response. Neither experiment demonstrates this gated sensor or an advantage over its simultaneous-drive readout. [Four-level microwave lattice](https://arxiv.org/abs/2306.00883) · [Occupation-dependent hopping phase](https://arxiv.org/abs/2001.10357)

## A spin-pair model with a stationary stochastic drive

Label the levels \(|xy\rangle\), \(x,y\in\{0,1\}\). They may be two spins or four internal states of one atom. In the resonant rotating frame \(A|0y\rangle=e^{i\alpha_y}|1y\rangle\) and \(B|x0\rangle=e^{i\beta_x}|x1\rangle\). Reverse transitions have conjugate amplitudes, so \(A^2=B^2=I\). The gates are \(U_A(g)=e^{-igA}\) and \(U_B(h)=e^{-ihB}\), with a full transfer at \(g=h=\pi/2\).

Write \(\alpha_y=\alpha+a_y\), \(\beta_x=\beta+b_x\). The common phases \(\alpha,\beta\) of the two drive families are independent uniform draws for each packet, held over its gates. The phase of interest is

\[
 \varphi=a_0+b_1-a_1-b_0 .
\]

Rephasing any one energy eigenstate leaves this combination invariant. One example has an \(x\)-conditioned transverse response on a \(y\) transition. Couplings proportional to \(1\pm i\eta\) have the same strength and phases \(\pm\arctan\eta\), permitting a sign test that cannot be solved by separate intensity measurements. Pulse areas are assumed calibrated for the two equal-strength alternatives. A continuously present random carrier with a uniform initial phase is stationary. The specimen interacts with it only while the corresponding gate is on. A fluctuating response \(\varphi\) is also allowed. The resulting fringe measures its first circular moment. Converting this phase to an external magnetic field requires a separate transducer calibration.

Prepare \(|00\rangle\) and a superposition of \(A\)-then-\(B\) and \(B\)-then-\(A\). In either order, the final level \(|11\rangle\) occurs with probability \(p=\sin^2g\,\sin^2h\). Its two amplitudes are \(-\sin g\,\sin h\,e^{i(\alpha_0+\beta_1)}\) and \(-\sin g\,\sin h\,e^{i(\beta_0+\alpha_1)}\). The other three final-level amplitudes agree between routes. Thus an ordinary final *level* measurement heralds a phase gate \(e^{i\varphi}\) on one order branch, including when the order qubit already holds quantum data. The other outcomes preserve that qubit when the captured phases are held over the pair. Without the level measurement the coherence multiplier is \(1-p+p\,e^{i\varphi}\). At full transfer every packet succeeds. With \(g=h=\pi/6\), one needs 16 packets on average per heralded gate, which makes the cost of weak pulses explicit.

For a stable response sign, independent angular jitter in a fresh full-transfer packet gives a coherence multiplier \(V e^{\pm i\epsilon}\). For example, \(V=0.995\) is the mean phasor of zero-mean Gaussian loop-phase noise with rms \(5.74^\circ\). Passing the same order qubit through \(L\) fresh packets and reading the appropriate quadrature gives success \((1+V^L|\sin L\epsilon|)/2\). At \(\epsilon=\pi/40\), \(L=20\) gives the stated 95.23%. One such pulse pair uses two occupied drive windows on each route and requires both possible drive families to be available in both windows.

## Why a fixed order loses the phase

Assume a known initial level, or an incoherent mixture of levels with arbitrary classical tags. Between the drives allow arbitrary external quantum memory, feedback, coherent pulse strengths and bypasses, and measurements or operations diagonal in the material's level basis. Each \(A\) interaction connects only levels that differ in \(x\), and each \(B\) interaction only levels that differ in \(y\). The detector may even measure the whole target at the end. A receiver with an independent phase reference capable of coherently relabeling material levels between the gates has different access.

Starting at \(i=(x_i,y_i)\) and ending at \(j=(x_j,y_j)\), any history with all \(A\) drives before all \(B\) drives has the same sample phase

\[
 e^{i[(x_j-x_i)\alpha_{y_i}+(y_j-y_i)\beta_{x_j}]}.
\]

Within a family the other bit stays fixed, so every backward traversal cancels a forward traversal of that edge. Even coherent sums of histories with time-dependent strengths and arbitrary intervening meter operations carry this same factor for fixed endpoints. The remaining meter amplitude depends on the programmed controls and strengths. Averaging over \(\alpha,\beta\) kills coherences between distinct \(j\) for any fixed \(i\). On the diagonal the sample phase cancels. The entire resulting target–meter output is independent of all four link phases. The proof for \(B\) before \(A\) exchanges \(x\) and \(y\). This includes classical mixtures of the orders and arbitrary adaptive reuse on independent packets. With only a level readout or a discarded target, the cross terms already disappear without the phase average.

This bound applies even to repeated pulses grouped by drive family. Alternating the families again, preparing a coherent superposition of starting levels, or measuring the individual drive phases during a packet can recover information. If the same private reference phases persist across packets, joint readouts of several outgoing targets also need separate analysis.

## Conventional magnetic-resonance controls

**A three-window pulse sequence.** Apply \(A(g/2)\), \(B(h)\), then a second \(A(g/2)\) with its drive phase shifted by \(\xi\) on both horizontal edges. The notation here denotes the corresponding exponential kicks. Observe \(|11\rangle\). Its probability is

\[
 \Pr(11)=p\,\frac{1+\cos(\varphi-\xi)}{2}.
\]

Only two paths reach that level. They carry phases \(\alpha_0+\beta_1\) and \(\beta_0+\alpha_1+\xi\) and equal magnitudes \(\sin g\,\sin h/2\). At full transfer this reproduces **every equatorial order measurement** on one packet, including the sign quadrature. At arbitrary strengths choosing \(\xi=\pi\) reproduces the switched dark-port event exactly. The two schedules have the same total absolute pulse area in each family. The conventional sequence needs a second opening of \(A\). A four-transfer chronological loop \(A,B,A,B\), compared coherently against a bypass, returns \(|00\rangle\) with phase \(e^{i\varphi}\). Under stable phases it can apply the weak phase to retained quantum data and accumulate it across samples as well.

**Simultaneous drives.** Starting at \(|00\rangle\), drive both families with equal strength to area \(t\) per family. The two eigenvalues of \((A+B)^2\) on the span of \(|00\rangle,|11\rangle\) are \(2\pm 2\cos(\varphi/2)\), up to their order. The conventional opposite-corner population is

\[
 P_{\rm sim}(\varphi)=\tfrac14
 \left[\cos(2t\cos(\varphi/4))-\cos(2t\sin(\varphi/4))\right]^2 .
\]

At \(t=\pi/2\) this gives certain transfer at zero flux and zero transfer at \(\pi\), giving a perfect ordinary decision in one exposure. For weak signed sensing, offset one tone by a known phase of \(30^\circ\). In the ideal small-signal limit at that setting \(P_{\rm sim}=0.91847\) and the local Fisher information \((\partial_\varphi P_{\rm sim})^2/[P_{\rm sim}(1-P_{\rm sim})]\) is **1.20305 rad\(^{-2}\)** per packet. The ideal full-transfer switched phase qubit gives 1 rad\(^{-2}\). The concurrent pulse uses the same integrated strength in each family and can use half the elapsed drive time. This concrete comparison favors conventional sensing on a programmable array with simultaneous drive access. It concerns local information per fresh packet. Coherent accumulation on a persistent register is a separate resource. [Experimental single-atom dynamics](https://arxiv.org/abs/2306.00883)

**A reference on the material.** If \(a_0=a_1\) is calibrated and only the conditional vertical phase changes, prepare \((|00\rangle+|10\rangle)/\sqrt2\). One full \(B\) transfer produces a relative phase \(b_1-b_0=\varphi\) on the \(x\) superposition. With four unknown static link phases, an ordinary full \(A\) on \((|00\rangle+|01\rangle)/\sqrt2\), followed by a known \(|11\rangle\leftrightarrow|00\rangle\) relabeling and then full \(B\), places precisely \(\varphi\) on the two output amplitudes. These controls bypass the level-incoherent preparation or the restriction on intermediate target manipulation.

**Clock stability.** If the carrier phases change between early and late times, a full crossed transfer starting at \(|00\rangle\) adds \([\alpha(t_0)-\beta(t_0)]-[\alpha(t_1)-\beta(t_1)]\) to the loop phase. A common additive phase process cancels for each packet. Differential phase drift reduces the visibility. The three-window receiver instead acquires the \(A\)-drive phase difference between its two openings. These clock correlations and additional available windows are experimentally measurable. The model establishes an access advantage when the two captured drive families can each be used only once and coherent order is available. The established concurrent and split-pulse measurements remain strong comparisons wherever the hardware permits them. [Matrix, gauge, pulse and finite-shot verification](check_four_transition_phase.py)
