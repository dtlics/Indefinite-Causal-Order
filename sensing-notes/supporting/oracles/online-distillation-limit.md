# The cost of restoring a coherent spatial oracle

At visibility \(c=0.999\), one capture flips each addressed bit with probability \(0.0005\). On an image with 4,096 locations, **any deterministic processor needs at least 1,649 captures** to implement one arbitrary-input gate with half-diamond error \(10^{-5}\). Learning each location three times costs 12,288 captures and gives error below \(3\times10^{-6}\). This linear dependence on image size applies even when the data arrive before acquisition and the processor can protect their address register throughout. [Heralded filtration, raw gate error and compilation](../../05-oracles/spatial-phase-filtration.md)

## Access and result

The desired gate is \(O_f|x,b\rangle=(-1)^{bf(x)}|x,b\rangle\), for any Boolean table on \(M\) addresses. Each fresh query implements \(O_f\) followed by noise with Kraus operators

\[
 K_* = P_0+cP_1,\qquad K_x=\sqrt{\gamma}\,P_x,\qquad \gamma=1-c^2,
\]

where \(P_b\) projects onto response \(b\) and \(P_x=|x,1\rangle\langle x,1|\). Distinct query calls have independent environments. The usual interface returns only the system. Arbitrary ancillary systems, coherent routing into the inactive response, adaptive measurements and noiseless control are free. A deterministic processor returns data on every trial. Define \(\epsilon=\sup_f\frac12\|\Lambda_f-\mathcal O_f\|_\diamond\), \(a=1-2\sqrt{\epsilon(1-\epsilon)}\) and \([z]_+=\max(0,z)\). For \(0<c<1\) and \(0\le\epsilon\le1/2\), its number of raw queries satisfies

\[
 \boxed{T\ \ge\ M\left[\sqrt{\frac{a}{1+c^2}}-\sqrt{\frac{\epsilon}{\gamma}}\right]_+^2.}
\]

For \(c\to1\), improving the error from order \(\gamma\) to \(\gamma^2\) therefore costs \(\Theta(M)\) queries. For the upper bound, three shots at each location produce independent majority errors of probability \(3p^2-2p^3\), with \(p=(1-c)/2\). The averaged compiled gate has half-diamond error at most \(4(3p^2-2p^3)\le 3\gamma^2/(1+c)^2\). The lower bound concerns even a **single** use of the gate. It also applies if the device additionally returns a classical copy of the particular Kraus label \(*\) or \(x\) at each call. A device that gives the actual full table of sign errors offers different information and allows a one-call correction by applying that table.

## Why a good oracle leaves a record of many addresses

**1. Randomize the unknown table.** Surround a proposed processor with a uniformly sampled, known table \(h\). After each physical query apply \(O_h\), so the internal processor receives the raw oracle for \(f\oplus h\). Apply \(O_h\) to the final logical output. This wrapper has the same query count and at most the original worst-case error. All pre-readout probabilities of noise-record histories and queried basis populations, averaged over \(h\), are now independent of \(f\). The proof uses the full Boolean family and counts calls to the unknown oracle. A known table can be expensive to implement in local gates. Keep a purifying register for the private mask and permanent orthogonal environment labels for the fresh Kraus outcomes. Deferred measurements cover adaptive processors.

**2. Test a single location.** Write \(u_x=|x,+\rangle\). Compare \(f=0\) with the table \(e_x\) that equals one only at \(x\), on input \(u_x\). Their ideal response states are orthogonal. An \(X\) measurement on the output response has error at most \(\epsilon\) in either case. Thus the root fidelity of the two logical output states is at most \(2\sqrt{\epsilon(1-\epsilon)}=1-a\), by the classical measurement affinity. Let \(H_x\) be the probability that the permanent noise record contains \(x\) at least once. It is the same under both hypotheses by the masking step.

Retain the two subnormalized purified histories with no \(x\) record. Call their final overlap \(s\). Their one-query cross operator on this sector is

\[
 \sum_{k\ne x}(K_k O_0)^\dagger K_k O_{e_x}=I-(1+c^2)P_x,
\]

where the sum includes \(*\). For either hypothesis, \(\gamma\) times the pre-query active population at \(x\) on the surviving histories is the probability of a first record at this slot. These masses sum to \(H_x\). The common control isometries preserve overlap. Telescoping from overlap one and applying Cauchy–Schwarz to the two sequences of projected amplitudes gives \(|1-s|\le (1+c^2)H_x/\gamma\). The absolute overlap of the no-record component is at most the root fidelity of the full logical outputs. Indeed, an environment-only phase on its orthogonal complement can align the two overlapping components in Uhlmann's formula. Consequently

\[
 H_x\ge \frac{\gamma a}{1+c^2}.
\]

**3. Preserve a superposition of locations.** Under \(f=0\), let \(V_x\) be the full normalized output purification on \(u_x\). Test the channel on \(|\Phi\rangle=M^{-1/2}\sum_x|x\rangle_Ru_x\). Projecting reference and output back onto \(\Phi\) leaves the subnormalized environment vector \(e=M^{-1}\sum_x(\langle u_x|\otimes I)V_x\), with \(\|e\|^2\ge1-\epsilon\). Expanding squared norms gives

\[
 \sum_x\|V_x-u_x\otimes e\|^2=M(1-\|e\|^2)\le M\epsilon.
\]

Let \(E_x\) be the environment projector onto any history containing label \(x\). For the entangled input, denote the unconditional environment state by \(\sigma\). Completing the projection on \(\Phi\) to a measurement shows \(\sigma\succeq |e\rangle\langle e|\). The number of distinct recorded locations on any history is bounded by the number of records, whose expectation is at most \(\gamma T\), since each call records with probability at most \(\gamma\). Hence \(\sum_x\|E_x e\|^2\le\operatorname{tr}(\sigma\sum_x E_x)\le\gamma T\). A triangle inequality on the direct sum over \(x\) yields

\[
 \sqrt{\sum_xH_x}\le\sqrt{\gamma T}+\sqrt{M\epsilon}.
\]

Substitution proves the claimed bound. It requires a way for an inaccessible environment to retain a copy of each classical Kraus label. It allows the label to be copied to a receiver. Coherent access to the purifying environment would change the query model.

## Low visibility requires repeated captures at each location

Counting repeated records yields a stronger bound when \(c\) is small. For every positive integer \(K\),

\[
 T\ge M\left[\sqrt{\frac{a}{2c^2}\left(1-\left(\frac{\gamma}{1+c^2}\right)^K\right)}-\sqrt{\frac{K\epsilon}{\gamma}}\right]_+^2.
\]

For \(c=0.1\) and \(\epsilon=0.01\), taking \(K=136\) gives \(T\ge24.4478M\). Uniformly for \(0<c\le1/2\) and \(\epsilon\le1/64\), take \(K=\lceil\gamma/(2c^2)\rceil\). Then the power in parentheses is at most \(1/2\), and \(Kc^2/\gamma\le5/6\). The bound gives \(T>0.10 M/c^2\). At any fixed target error in this range, majority training achieves \(O(M/c^2)\).

To see this, let \(N_x\) count the records of the specific address \(x\), and define \(S_k=\mathbb E\min(N_x,k)\) on \(u_x\), with \(S_0=0\). Change the environmental phase of the \(x\)-record Kraus operator under the marked hypothesis. For trajectories with fewer than \(k-1\) previous records, including the next \(x\) record gives the cross operator \(I-2c^2P_x\). On trajectories with exactly \(k-1\) previous records, exclude the next \(x\) record and the cross operator is \(I-(2c^2+\gamma)P_x\). The overlap on the retained trajectories has absolute value at most \(1-a\), as in step 2. Summing the baseline term up to the \(k\)th record costs \((2c^2/\gamma)S_k\). The extra boundary term costs \(\Pr(N_x\ge k)=S_k-S_{k-1}\). Thus \(a\le(1+2c^2/\gamma)S_k-S_{k-1}\). Iteration yields \(S_K\ge a\gamma[1-(\gamma/(1+c^2))^K]/(2c^2)\).

In step 3 replace the event projector by the square root of the counting observable \(B_x=\min(N_x,K)\). Then \(\|\sqrt{B_x}\|\le\sqrt K\), and \(\sum_x B_x\) is at most the total number of records. The same triangle inequality bounds the square root of the sum of the \(S_K\) over inputs by \(\sqrt{\gamma T}+\sqrt{KM\epsilon}\), proving the result.

A device that reveals the no-record outcome \(*\) admits an explicit training protocol. At a known location, prepare response \((c|0\rangle+|1\rangle)/\sqrt{1+c^2}\). Outcome \(*\) occurs with probability \(s=2c^2/(1+c^2)\) and leaves the exact \(X\) eigenstate encoding \(f(x)\). Repeat on a fresh probe until success, then advance to the next address. The expected query count for an exact complete program is \(M/s\). With a fixed budget \(T\), the probability of incomplete training is \(\Pr[\mathrm{Bin}(T,s)<M]\). This mechanism requires the physical apparatus to supply the no-record flag.

## Precision and relation to previous results

There is an additional one-location accuracy limit for the usual unflagged channel. Give the receiver all \(T\) independent random *realized* truth tables \(f\oplus e_t\). Each table suffices to simulate that query. For the two hypotheses differing only at \(x\), their classical root affinity is \(\gamma^{T/2}\). Therefore \(\gamma^T\le4\epsilon(1-\epsilon)\) by the response test above. At fixed \(c\), this supplies a logarithmic precision lower bound. At \(c=0\) every unflagged raw channel is identical, so target errors below \(1/2\) are impossible. At \(c=1\) one query is exact. The displayed bounds leave the joint dependence on \(M,c,\epsilon\) open at much higher precision. Conditioning on a successful trial changes the deterministic task. A separate result is required for promised image families or for noise that repeats across acquisitions.

The stochastic truth-table channel appears in Buchholz, Kübler and Schölkopf's analysis of best-arm identification. Here the output is a gate preserving arbitrary spatial superpositions. Shen and Choi analyze Boolean oracle distillation for bounded-weight index faults and local per-register depolarization. Their converse uses roundwise error-correction conditions. Independent truth-table flips produce correlated errors across the qubits encoding an address. Rosmanis analyzes noisy unstructured search with a depolarizing or dephasing query interface. [Stochastic quantum bandits](https://quantum-journal.org/papers/q-2025-03-25-1672/) · [Oracle Distillation](https://arxiv.org/html/2609.31596v1) · [Quantum Search with Noisy Oracle](https://arxiv.org/abs/2309.14944)

[Numerical check of first-record overlaps, entangled-input decoupling and finite costs](check_online_distillation.py)
