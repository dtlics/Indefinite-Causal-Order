# Can a sensing phase be saved until the processor is ready?

A switched sensor can load a physical phase $\phi$ into a separate qubit,
$|p_\phi\rangle=(|0\rangle+e^{i\phi}|1\rangle)/\sqrt2$. Saving that qubit before coupling it to the work register makes a *heralded failure during preparation* harmless to existing computational data. What happens after successful preparation depends strongly on the signal alphabet and on whether the same signal can be sampled again.

This note combines an established programmable phase-gate circuit with the acquisition costs and error model of the [passive optical router](../03-models/passive-router.md). The finite-grid visibility calculation below quantifies a cost that a successful-herald count alone misses. These are theoretical comparisons. Quantum-program retrieval and Boolean oracle distillation already have separate literatures. [Brazier, Bužek and Knight](https://arxiv.org/abs/quant-ph/0505202) · [Sedlák and Ziman](https://doi.org/10.1103/PhysRevA.102.032618) · [Shen and Choi](https://arxiv.org/abs/2609.31596)

## One surviving program

Let $P_\phi=\mathrm{diag}(1,e^{i\phi})$. With the work qubit as the control of a CNOT and the program as its target, measure the target in the computational basis. Outcome zero applies $P_\phi$, and outcome one applies $P_{-\phi}$ up to global phase. Both outcomes have probability $1/2$, independent of the work state, even when it is entangled with other qubits. The rule follows by expanding the input in the computational basis.

If $\phi$ belongs to a known antipodal pair $\{\phi_0,\phi_0+\pi\}$, then $2\phi$ is known modulo $2\pi$. On outcome one a known correction $P_{2\phi_0}$ completes the gate. Equivalently, the two possible program states are orthogonal. Read the physical bit once and apply its known gate later. This is a useful interface for a scalar binary sensor in a lossy apparatus.

Suppose a captured binary program has equatorial visibility $v>0$ and an attempted capture survives with probability $\eta$, independently of the signal and other captures. For a *held* physical bit, read each surviving program in the calibrated basis and vote. Per attempted capture, the Bhattacharyya coefficient between the two records (positive, negative, erased) is $1-\eta+\eta\sqrt{1-v^2}$. For $L$ attempts and equal priors the error of the likelihood test is at most

$$
\tfrac12[1-\eta+\eta\sqrt{1-v^2}]^L .
$$

The two conditional errors agree if ties are broken fairly. This counts erased attempts. If a new independent microscopic kick is drawn on each shot, voting instead estimates the sign imbalance of the source. It cannot reconstruct the individual kick that previously occurred.

## A finite phase grid with loss and unseen phase errors

Assume the phase is static on a known $q$-point grid after subtracting a known offset, and the data qubit can wait in memory. Prepare one surviving program at a time and perform the injection above. Keep an integer running sum $S$, starting at zero. Add $+1$ or $-1$ according to the classical injection outcome. Stop when $S=1\pmod q$. The applied gate is then $P_\phi$ for every unknown label on the grid. The injection record depends on neither the label nor the input data. Other injection outcomes are retained and corrected by subsequent programs.

This is a symmetric walk on a cycle. Starting one edge from the target, it takes exactly **$q-1$ accepted programs in expectation**. On the interval $0,\ldots,q$ between copies of the absorbing state, the mean hitting time from site $j$ is $j(q-j)$. Independent, signal-blind erasure during preparation changes the mean number of physical captures to $(q-1)/\eta$. This is an expectation with a random deadline. A chronological signal can use this rule only if identical samples are available while the data waits, or if the needed programs were acquired in advance.

Now add an independent unheralded program $Z$ error on each surviving copy, with probability $(1-v)/2$. An injection of either sign carries the same $Z$ error, since a phase shift of $\pi$ has the same effect in both directions. After completion the channel is the intended gate followed by dephasing. Its equatorial visibility is $g_1=\mathbb E[v^T]$ where $T$ counts accepted injections. For $0<v<1$, the recurrence $g_j=v(g_{j-1}+g_{j+1})/2$, $g_0=g_q=1$, gives

$$
r=\frac{1-\sqrt{1-v^2}}{v},\qquad
g_1=\frac{r+r^{q-1}}{1+r^q}.
$$

For example, at $q=8,\eta=0.70,v=0.98$, ten physical capture attempts are needed on average. The synthesized gate has visibility **0.884806**. Input loss was flagged, but the phase mistakes accumulated along all consumed programs. This particular synthesis does not distill them. A time limit can trade success probability for a better conditional visibility. Any attempt still unfinished at the cutoff has applied a known exponent of the *unknown* gate, so an abort is not in general an identity operation on the data.

## A continuum or a nonrepeatable signal

For a continuum, $S$ must hit $+1$ on the integer line. It eventually does so with probability one, but its mean hitting time is infinite. With $L$ accepted pure programs the specific repeated-injection circuit succeeds by its deadline with probability $1-2^{-L}\binom L{\lfloor L/2\rfloor}$. This agrees with the multiple-copy programmable-processor result. More general coherent access to $L$ uses of the unknown gate permits a different optimal storage architecture with success $L/(L+1)$ for one exact retrieval. The states and exposure model in these two claims differ. [Multiple-copy programming](https://arxiv.org/abs/quant-ph/0505202) · [Optimal phase-gate storage and retrieval](https://arxiv.org/abs/2008.09555)

An unknown phase observed once can still be injected with known forward or inverse outcome. A second copy of a later unrelated phase cannot undo that inverse. A photon lost *after* it already carried the logical address may take information about that address into its environment. The flagged-preparation analysis does not cover that instrument.

## What this says about oracle distillation

In the router, all logical addresses see the same physical sample at each time. A known digital predicate can select which order is used. This produces a coherent chronological phase query. An oracle for a function indexed by a superposition of unknown physical addresses has an additional requirement: discarded targets, records and phases must preserve coherence between those addresses. Reading a scalar physical bit and compiling the answer later consumes actual samples of that bit. It grants no random access to unsampled times or hidden locations.

Consider a router with a coherent address $x$, a common baseline phase $\alpha$, and a phase $\alpha+\pi f(x)$ in device B. Ordinary passage A followed by B, starting in the hub, already gives $e^{i\alpha}(-1)^{f(x)}$ on the address, provided the physical records are independent of $x$. This suffices for the usual phase-query form of Grover search. A calibrated reference address with a known $f(x_0)$ also permits an ordinary controlled Boolean gate. If each address has an independent random baseline, averaging loses address coherence. A correlated mask offers an intermediate case in which the switch supplies a usable noisy oracle and a matched ordinary lower bound survives. [Addressed device and two-query construction](addressed-oracle.md)

For an experiment, monitor the program flag, measure its conditional visibility, and compare the entire reconstructed channel against the expression above. Also measure the lifetime and repetition rate of the same physical setting. The per-shot survival probability alone cannot determine the fidelity of a many-step sensing computation. [Reproducible finite-grid check](check_program_walk.py)
