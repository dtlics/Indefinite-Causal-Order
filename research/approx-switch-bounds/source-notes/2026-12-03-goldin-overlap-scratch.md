# A shared-dilation bound for Goldin’s SWITCH hybrid

Scratch observation using only pre-window results. The claim below concerns ordinary adaptive forward queries to the same unknown channel in Goldin's SAME/DIFF promise. The two-channel SWITCH takes that identical channel in both slots. The proof reuses the promise construction and all exact hybrid equalities from Goldin §7.2. It replaces only the estimate in Claim 4. Two independent refutation attempts checked the common dilation, its reachable support, and the role of stored measurement records. This is a technical check. A comprehensive novelty search was outside this screen. [Goldin, Theorem 7.1, Corollary 7.2, Theorem 7.9 and Claim 4](https://arxiv.org/pdf/2611.04573)

## Comparison of the first two hybrids

Fix the sampled Haar frame and the promise bit. At query \(t\) let \(W_{1,t}\) and \(W_{2,t}\) be common-space isometric implementations of Hyb1 and Hyb2. During a call both compute the same starter flag, with projection \(P_s=|s\rangle\langle s|\) on the input. Their step (c) differs only when this flag is active. Conditional on the old seen set \(S\), the first launch state is uniform over pairs \((x,b)\) with \(x\in[L]\) and \(b\in\{0,1\}\). The second is uniform over \(x\in[L]\setminus S\) and both bits. Their inner product is \(\sqrt{1-|S|/L}\). They use the same post-isometry, including the copy of the observed \(x\) into a fresh inaccessible register and reversible storage of \(S\cup\{x\}\) with the old \(S\) retained. This representation purifies the prescribed measurement of \(x\) while retaining coherence between starter and challenge terms with the same \(x\). The starter flag is still present during step (c), so there are no cross terms in the overlap of the launch isometries.

On the joint reachable support, including every prior private record, this gives
\[
 W_{1,t}^{\dagger}W_{2,t}
 =I-P_s\otimes\sum_{S:|S|\le t-1}
       \bigl(1-\sqrt{1-|S|/L}\bigr)|S\rangle\langle S|.
\]
The identity and projectors act on that support and are tensored with identities on other registers. The difference from identity has operator norm at most \((t-1)/L\). This uses \(q\le L\) so the second launch is defined whenever called. Larger \(q\) already makes the eventual bound trivial.

Purify the adaptive algorithm, including any classical branching, with fixed interquery isometries acting only on its accessible registers. Let \(h_t\) be the inner product of the two joint pure states after query \(t\). By the displayed identity, \(\lvert h_t-h_{t-1}\rvert\le(t-1)/L\), since insertion of the common interquery isometry preserves the input overlap. Starting with \(h_0=1\), the real part has fallen by at most \(q(q-1)/(2L)\). The pure-state trace distance is at most \(\sqrt{2(1-\operatorname{Re}h_q)}\le\sqrt{q(q-1)/L}\). Tracing the private registers and averaging over the Haar frames preserves the bound by contractivity and convexity. It bounds the complete adaptive interaction, even though one round's observable trace distance can be of order \(\sqrt{|S|/L}\).

## Consequence and scope

For both promise bits the later exact hybrid equalities are unchanged. The total final trace distance between the ordinary-query SAME and DIFF experiments is at most \(2\sqrt{q(q-1)/L}\). The single self-SWITCH distinguishes the two with certainty on the fixed starter input. A uniform simulator of that switch at trace-distance error \(\varepsilon<1/2\) would distinguish with advantage \(1-2\varepsilon\) in trace distance. Since Goldin chooses \(L=\lfloor(D-1)/2\rfloor\), it would need \(\Omega_\varepsilon(\sqrt D)\) ordinary forward channel queries. This covers fixed or classically controlled order. The identical-channel promise reduces both oracle slots to calls to one fixed unknown channel. [Goldin §7, Proposition 7.7 and Remark 7.3](https://arxiv.org/pdf/2611.04573)

The derivation uses the exact overlap of two explicit uniform launches and elementary pure-state trace distance. It has no load-bearing weekly release. It is outside the promotion workflow.
