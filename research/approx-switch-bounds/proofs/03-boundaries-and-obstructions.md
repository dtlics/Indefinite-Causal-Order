# Exact Comparison & Proof-Route Boundaries

Concise summary of the accompanying impossibility composition and four method boundaries from the 2026-12-03 / 2026-12-04 exploratory notes (all finite-case calculations verified by `check_4` and `check_6` in [`checks/verify_all.py`](../checks/verify_all.py)).

## 1. Exact Weak Two-Slot Random-Dilation Impossibility (All Finite Budgets)

Yoshida et al. ([arXiv:2512.21260v2](https://arxiv.org/abs/2512.21260v2), Theorem 8) rule out exact weak two-slot simulation of a shared random dilation with $\le \max\{2, 2^{\lfloor\log_2\min(d_{\mathrm{in}}, d_{\mathrm{out}})\rfloor}-1\}$ ordinary queries, and their **Fig. 8** reduces implementing the full two-channel quantum switch $\mathcal S[\Lambda, \Phi]$ to **two** weak sequential calls to a shared random dilation of $\Lambda$ (no environment feedback, only a final controlled-SWAP on delayed environments) plus **one** ordinary call to $\Phi$.

Composing Fig. 8 with the exact finite-query switch impossibility of **Cheng** ([arXiv:2611.10615](https://arxiv.org/abs/2611.10615), Theorem 1) or **Li** ([arXiv:2611.16229](https://arxiv.org/abs/2611.16229), Theorem 1)—both allowing classically controlled order and arbitrary quantum memory—immediately rules out **every finite query budget** for deterministic exact weak two-slot random-dilation simulation whenever $d_{\mathrm{in}}, d_{\mathrm{out}} \ge 2$ (using Appendix B's fixed embedding/retraction for rectangular channels).

## 2. Single-Step Coherence Loss in Goldin's `SAME` Channel ($\Omega(L^{-1/2})$)

In Goldin's $\mathrm{Hyb}_1 \to \mathrm{Hyb}_2$ transition, excluding one already-seen index $x \in S$ has classical launch probability only $1/L$, yet a single query's **observable** trace distance can be $\Omega(L^{-1/2})$:

- Fix $x \in S$ and feed the starter–challenge superposition $(|s\rangle + |x, \phi_{x,1}\rangle)/\sqrt{2}$.
- In `SAME`, the environment branch $(x, b=0)$ produces
  $$|v_1\rangle = \frac{1}{2\sqrt{L}}|x, \phi_{x,0}\rangle + \frac{1}{\sqrt{2}}|s\rangle \quad (\mathrm{Hyb}_1) \qquad\text{vs}\qquad |v_2\rangle = \frac{1}{\sqrt{2}}|s\rangle \quad (\mathrm{Hyb}_2).$$
- The norm-one operator swapping $|x, \phi_{x,0}\rangle \leftrightarrow |s\rangle$ witnesses half trace distance at least $\frac{1}{2\sqrt{2L}}$ (verified for $L \in \{4, 16, 64, 256\}$ in `check_4`).

This explains why scalar collision probabilities alone do not bound Goldin's Claim 4—and why the shared-Stinespring overlap argument in [`01-sqrt-d-lower-bound.md`](01-sqrt-d-lower-bound.md) is non-trivial: it controls how those $O(L^{-1/2})$ per-step coherences accumulate across $q$ adaptive queries ($O(q/\sqrt{L})$ rather than $O(q^{3/2}/\sqrt{L})$).

## 3. Gram-Matrix Moment Summary Barrier for Li's Mixed-Unitary Bound (`arXiv:2611.16229` §4)

In Li §4 (Eq. (10), Lemma 10), improving the mixed-unitary lower bound past $\Omega(d^{1/4})$ requires controlling the operator norm of the Gram matrix $G = S^\dagger S$ of $m = r^2$ switched-product Choi vectors beyond $r = O(\sqrt{d})$. Second-moment off-diagonal counts ($\sum_{i \neq j} |G_{ij}|^2 = (m^2 - m)/d^2$) and large stable rank alone are **insufficient**: for any sign vector $z \in \{\pm 1\}^m$,

$$G \;=\; \left(1 - \frac{1}{d}\right) I_m + \frac{1}{d} z z^\dagger$$

has unit diagonal, squared off-diagonal modulus $1/d^2$ everywhere, operator-norm deviation $\|G - I_m\|_{\mathrm{op}} = (m-1)/d$ (already $\Theta(1)$ at $m = d$), and large stable rank $\operatorname{Tr}(G)/\|G\|_{\mathrm{op}} = m / (1 + (m-1)/d) = \Theta(m)$ at $m = d$ (verified for $d \in \{4, 8, 16, 32\}$ in `check_6`). *(Compare also `C4-R05` in the paper's research notes: aggregate off-diagonal coherence $r^2 \sqrt{b_d} = \Theta(r^2/d)$ is a separate bottleneck.)*

## 4. High-Stable-Rank Covariance Obstruction for Deterministic PBT Resources

Covariance / stable-rank rounding certificates alone cannot certify conditional port transfer in deterministic PBT: for even $N \ge 4$ ($D = 2^N$), let $P$ be the rank-$D/4$ stabilizer projector of $\langle X^{\otimes N}, Z^{\otimes N}\rangle$ on Bob's $N$ qubit ports. Every weight-one nontrivial Pauli anticommutes with at least one generator, so $P E_j P = \frac{1}{2}\operatorname{Tr}(E_j) P$ for every single-qubit operator $E_j$ on port $j$. Consequently, *any* bipartite state supported on $P$ at Bob yields the completely depolarizing channel (entanglement fidelity $1/4$, half-diamond error $3/4$) under arbitrary Alice POVMs—even though it shares the exact same Schmidt spectrum, stable rank $D/4$, and single-port marginals $I/2$ as $N - 2$ useful Bell pairs plus one local Bob Bell pair (verified for $N = 4, 6$ in `check_6`; full details in [`source-notes/deterministic-pbt-screen.md`](../source-notes/deterministic-pbt-screen.md)).

## 5. Shared vs. Independent Random-Dilation Environment Gap

For complete dephasing, repeating a single-slot random dilation with *fresh* independent Haar gauges gives the maximally mixed state $I/r^m$ on $m$ environment outputs (dimension $r$), whereas a *single shared* Haar gauge $R$ outputs the uniform mixture of $(R|e\rangle)^{\otimes m}$—maximally mixed on the symmetric subspace of dimension $\binom{r+m-1}{m}$. The symmetric-subspace projector separates them with trace distance

$$1 - \frac{\binom{r+m-1}{m}}{r^m},$$

which equals $(r-1)/(2r)$ at $m = 2$ via a standard swap test (verified in `check_6`), even though all single-slot marginals match identically.
