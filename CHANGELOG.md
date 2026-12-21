# Release history

The version numbers identify software releases. The numbering of results follows the manuscript listed for each release.

## v2.0 · December 2026 manuscript

The [v2.0 project](proofs/v2/README.md) gives matching upper and lower bounds for ordinary simulation at positive error below one half. A separate bound quantifies the error when the two channels have different call budgets.

### Reading across versions

| Question | November preprint | December manuscript |
| --- | --- | --- |
| Can a finite circuit simulate the switch exactly? | Theorem 1 rules out a finite uniform budget. | [Theorem 1](proofs/v2/THEOREMS.md#entry-1) already gives an obstruction for a single unknown uniform mixture of two unitaries used in both slots. |
| How many calls are needed? | Theorem 2 gives a fixed-error lower bound of $\Omega(d^{1/4})$. | [Theorem 2](proofs/v2/THEOREMS.md#entry-2) gives $\Theta(d^2/\varepsilon^{1/3})$ for $d\ge 2$ and $0<\varepsilon\le\varepsilon_0<1/2$. [Theorem 5](proofs/v2/THEOREMS.md#entry-5) supplies the three-batch circuit. |
| What do separate call budgets buy? | The main results use a total budget. | [Theorem 3](proofs/v2/THEOREMS.md#entry-3) bounds the infimum of the worst-case error from both sides for $1\le M_A\le M_B$. |
| Can one distinguish a fixed dephasing basis from a fresh one? | Theorem 3 gives an ordinary lower bound of $\Omega(d^{1/16}/p)$ in qubit dimensions and a switch upper bound of $O(1/p)$. | [Theorem 4](proofs/v2/THEOREMS.md#entry-4) gives an ordinary lower bound of $\Omega(\sqrt d/p)$ and optimal block-switch cost $\Theta(1/p)$ for $d\ge2$ and $0<p\le1$. |

### Definitions and verification

* The [definition guide](proofs/v2/ALIGNMENT.md) identifies the channel model, the reference system in the error metric, worst-case path budgets and measurement laws. [Lemma 16](proofs/v2/THEOREMS.md#entry-16) retains both values of the returned control. [Lemma 17](proofs/v2/THEOREMS.md#entry-17) uses a common continuous record for the score and all three estimates.
* [Paper.lean](proofs/v2/Paper.lean) and the [offline explorer](proofs/v2/README.md#offline-explorer) give two ways to navigate the 21 numbered results. The [verification record](proofs/v2/audit/README.md) covers every project module and the bundled quantum libraries.
* Build the two projects in their respective directories. Each uses its own snapshot of ICO and Lean-QIT. The v1.0 source files and certificates remain unchanged.

## v1.0 · November 2026 preprint

The [original release](https://github.com/dtlics/Indefinite-Causal-Order/releases/tag/v1.0) corresponds to [arXiv:2611.16229v1](https://arxiv.org/abs/2611.16229v1). It includes the [original statement index](proofs/lean/THEOREMS.txt), [audit of 221 selected theorems](proofs/lean/audit/README.md) and [exact certificates for Appendix B](proofs/lean/certificates/README.md).
