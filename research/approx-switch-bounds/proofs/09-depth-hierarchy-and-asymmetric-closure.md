# Causal Resolvent Monogamy, Unrestricted $\Omega(\delta^2 d)$ and Asymmetric Curve Closure, and the Depth / Alternation Hierarchy

> **Status & Disclaimer:** Exploratory, self-contained analytical research note covering **ASB-30**, **ASB-31**, **ASB-32**, and **ASB-33** (see [`RESULTS.md`](../RESULTS.md)), cross-checked numerically by [`checks/verify_milestone2.py`](../checks/verify_milestone2.py) (output [`evidence/validation_milestone2.json`](../evidence/validation_milestone2.json)). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.** All proofs are complete and self-contained (with explicit **Bisio-free** vs. **uses Bisio et al.** flags wherever a result invokes Bisio et al., *Phys. Rev. A* 81, 032324 (2010), [`arXiv:0903.0543`](https://arxiv.org/abs/0903.0543), or cross-references shared lemmas from [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md) and [`06-depth-parallel-and-dPBT-tightness.md`](06-depth-parallel-and-dPBT-tightness.md)) and incorporate every correction from internal adversarial review.

---

## Contents

1. [Overview, Conventions, and Updated Hierarchy Tables](#1-overview-conventions-and-updated-hierarchy-tables)
2. [Core Operator Tools: Causal Resolvent, Output Bell-Sum Capacity, and Parallel Twirl (**ASB-30**)](#2-core-operator-tools)
3. [Log-Free, Bisio-Free Unrestricted $\Omega(\delta^2 d)$ Lower Bound (**ASB-30**)](#3-unrestricted-omega-delta2-d-lower-bound)
4. [Closing the Unrestricted Adaptive Asymmetric Curve: $q_A q_B = \tilde\Omega(d^2)$ (**ASB-31**)](#4-asymmetric-curve-closure)
5. [Adaptive Post-Block Monogamy, Tightness, and Depth-2 / $L \le 2$ Bounds (**ASB-32**)](#5-depth-2-and-alternation-2-bounds)
6. [Sharp $L = 3$ Flagged Cliff, Trailing/Leading Widths, and Depth-3 Separation (**ASB-33**)](#6-sharp-l3-cliff-and-depth-3-bounds)
7. [Verification Summary and Open Problems](#7-verification-summary-and-open-problems)

---

<a id="1-overview-conventions-and-updated-hierarchy-tables"></a>
## 1. Overview, Conventions, and Updated Hierarchy Tables

We follow [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md) (cited as `04`) and [`06-depth-parallel-and-dPBT-tightness.md`](06-depth-parallel-and-dPBT-tightness.md) (cited as `06`) verbatim:
- **Choi vectors:** For $W \in U(d)$, $|W\rangle_{RF} := d^{-1/2}\sum_{a,b=1}^d W_{ba}|a\rangle_R |b\rangle_F$, $|\Phi_d^+\rangle := |I_d\rangle$, and $\Pi^{\Phi^+} := |\Phi_d^+\rangle\langle\Phi_d^+|$. Directly from this convention,
  $$
  (I_R \otimes W_F)|U\rangle_{RF} = |WU\rangle_{RF},
  \qquad
  (U_R^T \otimes I_F)|W\rangle_{RF} = |WU\rangle_{RF},
  \qquad
  (U_R^T \otimes I_F)|\Phi_d^+\rangle_{RF} = |U\rangle_{RF}.
  $$
- **Quantum switch $\mathcal{S}_d[A, B]$:** Control $|0\rangle_C \mapsto B \circ A$ (sending $|\Phi_d^+\rangle_{RT} \mapsto |VU\rangle_{RF}$ for $A = \mathrm{Ad}_U, B = \mathrm{Ad}_V$) and control $|1\rangle_C \mapsto A \circ B$ (sending $|\Phi_d^+\rangle_{RT} \mapsto |UV\rangle_{RF}$).
- **Error & margin:** $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$, worst-case half-diamond simulation error $\operatorname{err}(Q; d) := \sup_{A, B \in \mathrm{CPTP}(\mathbb{C}^d)} \frac{1}{2}\|Q[A, B] - \mathcal{S}_d[A, B]\|_\diamond$, $\delta := \frac{1}{2} - \varepsilon$ (for $\varepsilon \in [0, \frac{1}{2})$), and $\delta' := \frac{1}{4} - \varepsilon$ (for $\varepsilon \in [0, \frac{1}{4})$).
- **Unitary dSAR:** $F_{\mathrm{dSAR}}(n) := \sup_{\mathcal{P}} \mathbb{E}_{V \sim \mathrm{Haar}(SU(d))} \langle V | (\mathrm{id} \otimes \mathcal{P}_V)(\Pi^{\Phi^+}) | V \rangle \le \min\!\big(1, \frac{n+1}{d^2}\big)$ (`06` Lemma 2.1, invoking Bisio et al. 2010 [`arXiv:0903.0543`](https://arxiv.org/abs/0903.0543)).
- **Depolarizing channel:** $\Omega(\tau) := \mathbb{E}_{V \sim \mathrm{Haar}(SU(d))}[V \tau V^\dagger] = \operatorname{Tr}(\tau)\,\frac{I_d}{d}$.
- **Joint notation:** For parallel-layer and alternation counts, an ordinary adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ has *fixed-schedule alternation* $L$ if its oracle calls decompose into $L + 1$ contiguous adaptive blocks alternating between $A$ and $B$ (e.g., $L = 2$: $B^{q_1} \to A^{q_A} \to B^{q_2}$; $L = 3$: $B^{b_1} \to A^{a_1} \to B^{b_2} \to A^{a_2}$), *adaptive alternation* $\le L$ if at most $L$ switches between $A$ and $B$ occur on every run, and *parallel depth* $k$ if it has the form $(A^{\otimes a_1}\otimes B^{\otimes b_1}) \to \cdots \to (A^{\otimes a_k}\otimes B^{\otimes b_k})$ with arbitrary uncharged adaptive memory channels between layers.

### 1.1 Headline Results

We introduce **Causal Resolvent Telescoping (Lemma A)** together with the exact $U(d)$ Casimir / RSK **output Bell-sum capacity $\kappa(s, d)$ (Lemma B)** and a **factorial-free parallel $P_\perp$ Haar twirl (Lemma C)**, yielding four groups of upgrades (`ASB-30`–`ASB-33`):

| ID | Result | Status | Statement (Headline) | Log-Free? | Bisio-Free? | Section |
| :--- | :--- | :---: | :--- | :---: | :---: | :--- |
| **ASB-30** | **Lemma A** | `PROVED` | Causal resolvent telescoping: $\sqrt{\Lambda+1}\,F_t + R_t = P_t$, $\sum_{t=1}^s F_t^\dagger F_t \preceq I - \Lambda(\Lambda I + H_s)^{-1} \preceq I$, $R_t R_t^\dagger \preceq \frac{1}{4\Lambda} P_t H_{t-1} P_t$ (+ prefix-$P_0$ variant) | Yes | **Yes** | [§2.1](#lemma-a) |
| **ASB-30** | **Lemma B** | `PROVED` | Exact $\kappa_{\mathrm{exact}}(s, d) \le \kappa(s, d) < 25$ ($s \le d^2$); adaptive folding $\mathcal{D}_{\mathrm{eff}}$; 2-copy dual-RSK $\kappa_{\boldsymbol{\sigma}}(M, d) < 44$ ($M \le d^2/2$) | Yes | **Yes** | [§2.2](#lemma-b) |
| **ASB-30** | **Lemma C** | `PROVED` | Parallel $P_\perp$ Haar twirl $\le \frac{m + d - 1}{d(d(d-1)+m)}\Vert\psi_\perp\Vert_2^2$ for **all** $d \ge 2, m \ge 0$ (incl. $m \ge d$, zero factorial growth) | Yes | **Yes** | [§2.3](#lemma-c) |
| **ASB-30** | **Theorem 4** | `PROVED` | Unrestricted `QC-CC` (upgrades `ASB-10`): $Q_\varepsilon(\mathcal{S}_d) = \Omega(\delta^2 d)$; $q_A q_B = \Omega(\delta^4 d^2)$ ($q_A, q_B \le d$); $q_A q_B(1 + \frac{q_B - 1}{d}) = \Omega(\delta^5 d^2)$ ($\forall\,1 \le q_A \le q_B$); exact $821 = \frac{2}{3} + 4 + 816$ | **Yes** | **Yes** | [§3](#theorem-4) |
| **ASB-31** | **Theorem 5** | `PROVED` | Unrestricted `QC-CC` ($\forall\,1 \le q_A \le q_B$, closes `ASB-11`): $q_A q_B \ge c_5 d^2 \min\!\big(\delta^6,\, \frac{\delta^4}{\ln(2d)}\big)$; log-free for $q_A = 1$ or $q_A \ge \frac{c_2}{K}\delta^4 d$ | $\ln(2d)$ | No | [§4](#theorem-5) |
| **ASB-32** | **Theorem 1** | `PROVED` | Adaptive post-block singleton monogamy: $\mathcal{L} \le 2 F_{\mathrm{dSAR}}(q_A) + 2\sqrt{F_{\mathrm{dSAR}}(q_A)\frac{s-1}{d^2}\kappa_{\mathrm{exact}}(s, d)} = O\!\big(\frac{(q_A+1) + \sqrt{(q_A+1)s}}{d^2}\big)$ ($s \le d^2$) | Yes | No | [§5.1](#theorem-1) |
| **ASB-32** | **Props. 1a–1b** | `PROVED` / `REFUTED` | Bipartite Bell-PGM tightness $\ge \frac{1}{d}\frac{\mu}{1+\mu}$ (refutes naive $O(F_{\mathrm{dSAR}}(q_A))$); Subspace-PBT $\ge \frac{\mu}{1+\mu-1/d^2}$ (refutes classical-$V$ reduction) | Yes | **Yes** | [§5.2](#proposition-1a) |
| **ASB-32** | **Theorem 2** | `PROVED` | Fixed $L = 2$: $\delta q_A + q_B(1 + \frac{\max(q_2-1,0)}{d}) \ge c_*\delta^3 d^2$ (decouples $q_A \ge \frac{c_*}{4}\delta^2 d^2$); Depth-2 parallel: **$\alpha \in [0, \frac{3}{2}) \implies \beta = 2$**; adaptive $L \le 2$: $\Omega(\min\{\delta'^3 d^2, \delta'^{3/2} d^{3/2}\})$ | Yes | No | [§5.3](#theorem-2) |
| **ASB-32** | **Lem. 4.1 & Thm. 2b** | `PROVED` | Parallel-trailing 2-switch $B^{b_1}\!\to\!A^{q_A}\!\to\!B^{\otimes b_2}$: $\max\{\frac{q_A}{\delta^2 d^2}, \frac{b_1+b_2}{\delta^3 d^2}, \frac{b_1 b_2}{\delta^3 d^3}, \frac{b_2^3}{\delta^5 d^5}\} \ge c_{2b}$; yields $\Omega(\min\{\delta^3 d^2, \delta^{5/3} d^{5/3}\})$ when $b_1 \le c'_{2b}\min\{\delta^3 d^2, \delta^{4/3} d^{4/3}\}$ | Yes | No | [§5.4](#theorem-2b) |
| **ASB-33** | **Props. 3a–3b** | `PROVED` | Depth-$k \hookrightarrow$ fixed $L \le k$; explicit **unknown-rank** fixed-$L = 3$ simulator on all $r_A r_B \le d^2$ in $O(d/\varepsilon^2)$: depth-5 cost $(m+2q, 2q)$ and **true simultaneous depth-4 & $L = 3$** cost $(m+2q+1, 2q+1)$ | Yes | **Yes** | [§6.1](#proposition-3a) |
| **ASB-33** | **Theorem 3c** | `PROVED` | Fixed $L = 3$ ($B^{b_1}\!\to\!A^{a_1}\!\to\!B^{b_2}\!\to\!A^{a_2}$): $\Omega(\min\{\delta^6 d^{2-\gamma}, \delta^3 d^{(3-\gamma)/2}\})$ when $a_2 = d^\gamma$ ($\gamma \in [0, 1)$); forces $a_3, b_3 = \Omega(d)$ for $O(d)$ Depth-3 | Yes for $a_2 \le \frac{\delta^2}{2K_3}d$ | No | [§6.3](#theorem-3c) |
| **ASB-33** | **Theorem 3d** | `PROVED` | Depth-3 parallel ($\varepsilon < \frac{1}{4}$): either $\max(a_1, b_1) \ge c_0\delta' d$ or $q_A + q_B \ge c_0\min\{\delta'^3 d^2, \delta'^{3/2} d^{3/2}\}$ (separates from adaptive $L = 3$ on $\mathcal{D}_{\mathrm{bi}}$) | Yes | No | [§6.4](#theorem-3d) |

### 1.2 Updated Alternation & Depth Hierarchy ($\varepsilon \in [0, \frac{1}{4})$)

| Model | Prior Lower Bound (`04`, `06`) | **New Lower Bound (`ASB-30`–`ASB-33`)** | Flagged Upper Bound (all $r_A r_B \le d^2$) |
| :--- | :--- | :--- | :--- |
| $L = 1$ / Depth-1 parallel | $\Omega(d^2/\sqrt{\varepsilon})$ (`ASB-20`) | $\Theta(d^2/\sqrt{\varepsilon})$ (tight) | $\Theta(d^2/\sqrt{\varepsilon})$ (`06` §2) |
| Fixed $L = 2$ ($B^{q_1}\!\to\!A^{q_A}\!\to\!B^{q_2}$) | $\Omega(\min\{\delta^4 d^2, \delta^2 d^{3/2}\})$; $\Omega(\delta^4 d^2)$ if $q_2 \le d$ | **$\Omega(\min\{\delta^3 d^2, \delta^{3/2} d^{3/2}\})$**; **$q_A \ge \frac{c_*}{4}\delta^2 d^2$** if $q_B < \frac{1}{2}\min\{c_*\delta^3 d^2, \sqrt{c_*}\delta^{3/2} d^{3/2}\}$; **$\Omega(\min\{\delta^3 d^2, \delta^{5/3} d^{5/3}\})$** if trailing $B^{\otimes b_2}$ parallel & $b_1 \le c'_{2b}\min\{\delta^3 d^2, \delta^{4/3} d^{4/3}\}$ | $O(r_B/\varepsilon^2)$ (known $r_B$) |
| Depth-2 parallel | $\Omega(\min\{\delta^4 d^2, \delta^2 d^{3/2}\})$ | **$\alpha \in [0, \frac{3}{2}) \implies \beta = 2$**; **$\Omega(\min\{\delta^3 d^2, \delta^{5/3} d^{5/3}\})$** if $\min(a_1, b_1, a_2, b_2) \le c'_{2b}\min\{\delta^3 d^2, \delta^{4/3} d^{4/3}\}$ | Open ($O(d^2)$ via dPBT) |
| Adaptive $L \le 2$ | $\Omega(\min\{\delta'^4 d^2, \delta'^2 d^{3/2}\})$ | **$\Omega(\min\{\delta'^3 d^2, \delta'^{3/2} d^{3/2}\})$** (+ $\beta = 2 - \alpha$ via Thm. 5) | Open |
| Fixed $L = 3$ ($B^{b_1}\!\to\!A^{a_1}\!\to\!B^{b_2}\!\to\!A^{a_2}$) | $\Omega(\delta^3 d)$ | **$\Omega(\delta^2 d)$**; **$\Omega(\min\{\delta^6 d^{2-\gamma}, \delta^3 d^{(3-\gamma)/2}\})$** when $a_2 = d^\gamma$ ($\gamma \in [0, 1)$) | **$O(d/\varepsilon^2)$ (unknown ranks, Prop. 3b)** |
| Depth-3 parallel | $\Omega(\delta^3 d)$ | **$\Omega(\delta^2 d)$**; **$\Omega(\min\{\delta'^3 d^2, \delta'^{3/2} d^{3/2}\})$** if $\max(a_1, b_1) < c_0\delta' d$; **$\Omega(\min\{\delta^6 d^{2-\gamma}, \delta^3 d^{(3-\gamma)/2}\})$** if $\min(a_3, b_3) = d^\gamma$ | $O(d/\varepsilon^2)$ at Depth 4 (Prop. 3b) |
| Unrestricted `QC-CC` ($L = \infty$) | $\Omega(\delta^3 d)$ (`ASB-10`) | **$\Omega(\delta^2 d)$** (log-free, Bisio-free, Thm. 4) | $O(d/\varepsilon^2)$ (Prop. 3b) |

### 1.3 Unrestricted `QC-CC` Asymmetric Tradeoff ($q_A = d^\alpha, q_B = d^\beta, \alpha \in [0, 1]$, fixed $\varepsilon < \frac{1}{2}$)

| $\alpha$ | `04` Thm. 4.6(2) ($q_A^{3/2} q_B = \tilde\Omega(d^2)$) | `04` Cor. 3.6 ($q_A q_B^2 = \Omega(d^3)$) | **Theorem 5 ($q_A q_B = \tilde\Omega(d^2)$)** | Flagged UB (`04` Prop. 7.1(3)) |
| :---: | :---: | :---: | :---: | :---: |
| $0$ | $\beta \ge 2.000$ | $\beta \ge 1.500$ | **$\beta \ge 2.000$** (log-free) | $\beta = 2.000$ |
| $0.25$ | $\beta \ge 1.625$ | $\beta \ge 1.375$ | **$\beta \ge 1.750$** | $\beta = 1.750$ |
| $0.50$ | $\beta \ge 1.250$ | $\beta \ge 1.250$ | **$\beta \ge 1.500$** | $\beta = 1.500$ |
| $0.75$ | $\beta \ge 0.875$ | $\beta \ge 1.125$ | **$\beta \ge 1.250$** | $\beta = 1.250$ |
| $1.00$ | $\beta \ge 0.500$ | $\beta \ge 1.000$ | **$\beta \ge 1.000$** (log-free, Thm. 4) | $\beta = 1.000$ |

---

<a id="2-core-operator-tools"></a>
## 2. Core Operator Tools: Causal Resolvent, Output Bell-Sum Capacity, and Parallel Twirl (**ASB-30**)

<a id="lemma-a"></a>
### 2.1 Lemma A — Causal Resolvent Telescoping (`PROVED`, Bisio-Free)

**Lemma A (Causal Resolvent Telescoping).** *Let $P_1, \dots, P_s$ be (possibly non-commuting) orthogonal projectors on a finite-dimensional Hilbert space $\mathcal{H}$. Put $H_0 := 0$ and $H_t := \sum_{t'=1}^t P_{t'}$ ($1 \le t \le s$). For any real parameter $\Lambda > 0$, define $A_t := \Lambda I + H_{t-1} \succ 0$, $B_t := \Lambda I + H_t = A_t + P_t$, and*
$$
F_t \;:=\; \frac{\Lambda}{\sqrt{\Lambda + 1}}\, P_t\, A_t^{-1},
\qquad
R_t \;:=\; P_t\, H_{t-1}\, A_t^{-1}
\qquad (t = 1, \dots, s).
\tag{2.1}
$$
*Then:*
1. *(Exact decomposition & support):* $\sqrt{\Lambda + 1}\,F_t + R_t = P_t$, $P_t F_t = F_t$, and $P_t R_t = R_t$ for all $t \in [s]$.
2. *(Causality):* $F_t, R_t \in \mathrm{Alg}(I, P_1, \dots, P_t)$ — both operators act exclusively on the support registers of $P_1, \dots, P_t$ and intertwine every rectangular isometry $V$ acting on disjoint tensor factors: $(F_t \otimes I)(I \otimes V) = (I \otimes V)(F_t \otimes I)$.
3. *(Sub-POVM telescoping bound):*
   $$
   \sum_{t=1}^s F_t^\dagger F_t \;\preceq\; I - \Lambda(\Lambda I + H_s)^{-1} \;\preceq\; I
   \tag{2.2}
   $$
   *(with exact equality at $s = 1$: $F_1^\dagger F_1 = \frac{1}{\Lambda + 1} P_1 = I - \Lambda(\Lambda I + P_1)^{-1}$).*
4. *(Remainder bound):* For every $t \in [s]$,
   $$
   R_t R_t^\dagger \;\preceq\; \frac{1}{4\Lambda}\, P_t H_{t-1} P_t.
   \tag{2.3}
   $$
   In particular, if $P_t H_{t-1} P_t \preceq \mu_t P_t$ ($\mu_t \ge 0$), then $\|R_t^\dagger R_t\|_\infty = \|R_t R_t^\dagger\|_\infty \le \frac{\mu_t}{4\Lambda}$, i.e., $R_t^\dagger R_t \preceq \frac{\mu_t}{4\Lambda} I$.
5. *(Prefix-$P_0$ variant):* If an additional orthogonal projector $P_0$ is prepended before $P_1, \dots, P_s$ (setting $\tilde H_0 := P_0$, $\tilde H_t := P_0 + H_t$, $\tilde A_t := \Lambda I + \tilde H_{t-1}$, $\tilde F_t := \frac{\Lambda}{\sqrt{\Lambda+1}} P_t \tilde A_t^{-1}$, $\tilde R_t := P_t \tilde H_{t-1} \tilde A_t^{-1}$), then
   $$
   \sum_{t=1}^s \tilde F_t^\dagger \tilde F_t \;\preceq\; I - \frac{1}{\Lambda + 1}\, P_0.
   \tag{2.4}
   $$

*Proof.*
- **(1)–(2):** $\sqrt{\Lambda + 1}\,F_t + R_t = P_t(\Lambda I + H_{t-1})A_t^{-1} = P_t$ (non-commutativity of $P_t$ and $H_{t-1}$ never interferes because $P_t$ stands on the left and $A_t^{-1}$ on the right). Since $P_t^2 = P_t$, left-multiplication by $P_t$ fixes both $F_t$ and $R_t$. By Cayley–Hamilton, $A_t^{-1}$ is a polynomial in $A_t = \Lambda I + H_{t-1} \in \mathrm{Alg}(I, P_1, \dots, P_{t-1})$.
- **(3):** Set $X_t := A_t^{-1/2} P_t A_t^{-1/2}$. Because $A_t \succeq \Lambda I$ (so $A_t^{-1} \preceq \Lambda^{-1} I$ by operator antitonicity of inversion) and $0 \preceq P_t \preceq I$, we have $0 \preceq X_t \preceq \Lambda^{-1} I$. By scalar functional calculus on the single Hermitian operator $X_t$, $I - (I + X_t)^{-1} = X_t(I + X_t)^{-1} \succeq \frac{\Lambda}{\Lambda + 1} X_t$. Conjugating by $A_t^{-1/2}$ preserves Löwner order:
  $$
  A_t^{-1} - B_t^{-1}
  \;=\; A_t^{-1/2}\!\big(I - (I + X_t)^{-1}\big)A_t^{-1/2}
  \;\succeq\; \frac{\Lambda}{\Lambda + 1}\, A_t^{-1} P_t A_t^{-1}
  \;=\; \Lambda^{-1} F_t^\dagger F_t.
  $$
  Since $B_t = A_{t+1}$, telescoping over $t = 1, \dots, s$ gives $\sum_{t=1}^s F_t^\dagger F_t \preceq \Lambda\big(\Lambda^{-1} I - (\Lambda I + H_s)^{-1}\big) = I - \Lambda(\Lambda I + H_s)^{-1} \preceq I$.
- **(4):** For every scalar $x \ge 0$, $(\Lambda + x)^2 \ge 4\Lambda x \implies \frac{x^2}{(\Lambda + x)^2} \le \frac{x}{4\Lambda}$. By functional calculus on $H_{t-1} \succeq 0$, $H_{t-1}^2(\Lambda I + H_{t-1})^{-2} \preceq \frac{1}{4\Lambda} H_{t-1}$. Conjugating by $P_t$ gives $R_t R_t^\dagger = P_t H_{t-1}^2 A_t^{-2} P_t \preceq \frac{1}{4\Lambda} P_t H_{t-1} P_t$.
- **(5):** Apply (3) to $(P_0, P_1, \dots, P_s)$: since $F_0 = \frac{\Lambda}{\sqrt{\Lambda+1}} P_0 (\Lambda I)^{-1} = \frac{1}{\sqrt{\Lambda+1}} P_0$, subtracting $F_0^\dagger F_0 = \frac{1}{\Lambda+1} P_0$ from $F_0^\dagger F_0 + \sum_{t=1}^s \tilde F_t^\dagger \tilde F_t \preceq I$ gives (2.4). $\square$

*(Remark: Hard spectral truncation $Q_{\le \Lambda} = \mathbf{1}[H_s \le \Lambda]$ breaks causality because it touches all future shelf wires $S_{t+1}, \dots, S_s$ and fails to commute with the adaptive shelving isometry $V_{s \leftarrow t}$; Lemma A avoids this with zero defect.)*

---

<a id="lemma-b"></a>
### 2.2 Lemma B — Exact Output Bell-Sum Capacity $\kappa(s, d)$, Adaptive Folding, and Dual-RSK (`PROVED`, Bisio-Free)

For integers $d \ge 2, s \ge 1$, let $\lambda \vdash_d s$ denote a partition of $s$ into at most $d$ parts ($\lambda_1 \ge \cdots \ge \lambda_d \ge 0$, $\sum_{i=1}^d \lambda_i = s$), $m_1(\lambda) := \#\{i \in [d] : \lambda_i = \lambda_1\} \ge 1$ the multiplicity of its largest part, $f^\lambda := \dim S^\lambda$, and $V_\lambda$ the corresponding $U(d)$-irrep. Under Schur–Weyl duality, $(\mathbb{C}^d)^{\otimes s} \cong \bigoplus_{\lambda \vdash_d s} V_\lambda \otimes S^\lambda$ with orthogonal isotypic projectors $P_\lambda$, inducing the Schur–Weyl distribution $\mathrm{SW}(s, d)(\lambda) := \frac{f^\lambda \dim V_\lambda}{d^s}$.

**Lemma B (Exact Output Bell-Sum Capacity & Extensions).** *Let $d \ge 2$ and $s \ge 1$, and define $H_{\mathrm{out}} := \sum_{t=1}^s \Pi^{\Phi^+}_{B_t F}$ on $B_1 \cdots B_s \otimes F \cong (\mathbb{C}^d)^{\otimes(s+1)}$.*
1. *(Exact $U(d)$ Casimir spectrum):* Under $U^{\otimes s} \otimes U^*$ ($F \cong V^*$), each $V_\lambda \otimes V^*$ ($\lambda \vdash_d s$) decomposes multiplicity-free into $V_{\lambda - e_i}$ (for each removable corner $(i, \lambda_i)$ of $\lambda$, i.e. $i = \ell(\lambda)$ or $\lambda_i > \lambda_{i+1}$) plus $V_{(\lambda_1, \dots, \lambda_{d-1}, -1)}$ when $\ell(\lambda) < d$. The operator $H_{\mathrm{out}}$ acts as the scalar
   $$
   \frac{d + \lambda_i - i}{d} \quad \text{on } V_{\lambda - e_i} \otimes S^\lambda,
   \qquad\text{and}\qquad
   0 \quad \text{on } V_{(\lambda_1, \dots, \lambda_{d-1}, -1)} \otimes S^\lambda.
   \tag{2.5}
   $$
   On every block $P_\lambda \otimes I_F$, the largest eigenvalue of $H_{\mathrm{out}}$ is uniquely achieved at $(m_1(\lambda), \lambda_1)$ and equals $\frac{d + \lambda_1 - m_1(\lambda)}{d} \le \frac{d + \lambda_1 - 1}{d}$, while every **nonzero** eigenvalue is $\ge \max\!\big(\frac{1}{d},\, \frac{d + 1 - s}{d}\big)$ (when $\ell(\lambda) = d$, $\lambda_d \ge 1$ and $H_{\mathrm{out}}$ has **trivial kernel** on $P_\lambda \otimes I_F$).
2. *(Exact channel capacity & self-contained RSK bound):* For every CPTP map $\mathcal{E} : (\mathbb{C}^d)^{\otimes s} \to \mathbb{C}^d$ with unnormalized Choi operator $J_{\mathcal{E}} := d^s(\mathrm{id} \otimes \mathcal{E})(\Pi^{\Phi^+}_{d^s})$ ($\operatorname{Tr}_F J_{\mathcal{E}} = I_{d^s}$),
   $$
   \frac{1}{d^s}\operatorname{Tr}\!\big(J_{\mathcal{E}}\, H_{\mathrm{out}}\big)
   \;\le\; \kappa_{\mathrm{exact}}(s, d) := \mathbb{E}_{\lambda \sim \mathrm{SW}(s, d)}\!\left[\frac{d + \lambda_1 - m_1(\lambda)}{d}\right]
   \;\le\; \kappa(s, d) := 1 + \frac{\mathbb{E}_{\lambda \sim \mathrm{SW}(s, d)}[\lambda_1] - 1}{d},
   \tag{2.6}
   $$
   with exact equality in the first inequality attained by $J_{\mathcal{E}^*} := \bigoplus_{\lambda \vdash_d s} \frac{\dim V_\lambda}{\dim V_{\lambda - e_{m_1(\lambda)}}}\,\Pi_{\lambda, \lambda - e_{m_1(\lambda)}}$. Moreover,
   $$
   \kappa(s, d) \;\le\; \min\!\left\{1 + \frac{s - 1}{d},\;\; 1 + 2 e^2\,\frac{s}{d^2} + 3 e\,\frac{\sqrt{s}}{d} + \frac{2}{d}\right\}.
   \tag{2.7}
   $$
   In particular, **$\kappa(s, d) \le 2 + 2 e^2 + 3 e < 24.94 < 25$** for all $d \ge 2$ and $1 \le s \le d^2$ (attained at $d = 2, s = 4$). *(Using O'Donnell–Wright 2015, $\mathbb{E}[\lambda_1] \le \frac{s}{d} + 2\sqrt{s}$ gives $\kappa(s, d) < 4$ for $s \le d^2$; (2.7) is completely self-contained.)*
3. *(Adaptive folding identity):* Let $\mathcal{C}$ be any finite-dimensional adaptive $s$-slot comb (possibly with classical adaptive branching and early halting) whose $s$ open slots $X_1, \dots, X_s \cong \mathbb{C}^d$ are indexed in chronological visit order, outputting a subnormalized state on $F$ ($\operatorname{Tr} \le 1$). Let $\bar\omega^{(t)}_{M_{t-1}}$ be the memory state entering the $t$-th visited open slot when all prior slots $t' < t$ are replaced by $\Omega$, and let $\overline{\mathcal{E}}_t : X_t M_{t-1} \to F$ be the trace-non-increasing post-slot-$t$ map when all later slots $t' > t$ are replaced by $\Omega$. For any fixed unitary $W \in U(d)$,
   $$
   \sum_{t=1}^s \Big\langle W \,\Big|\, (\mathrm{id}_{A'_O} \otimes \overline{\mathcal{E}}_t)\!\big(\Pi^{\Phi^+}_{A'_O X_t} \otimes \bar\omega^{(t)}_{M_{t-1}}\big) \,\Big|\, W \Big\rangle_{A'_O F}
   \;\le\; \kappa_{\mathrm{exact}}(s, d) \;\le\; \kappa(s, d).
   \tag{2.8}
   $$
4. *(2-copy dual-RSK extension):* Let $M \ge 1$, $s = 2M$, $\boldsymbol{\sigma} = (\sigma_1, \dots, \sigma_M) \in \{+, -\}^M$, and $\tau_{\boldsymbol{\sigma}} := \bigotimes_{m=1}^M \frac{P_{\sigma_m}}{d_{\sigma_m}}$ on $(\mathbb{C}^d)^{\otimes 2M}$, where $P_\pm := \frac{I \pm \mathrm{SWAP}}{2}$ and $d_\pm := \frac{d(d \pm 1)}{2}$. For every CPTP map $\mathcal{D} : (\mathbb{C}^d)^{\otimes 2M} \to \mathbb{C}^d$,
   $$
   \operatorname{Tr}\!\big((\tau_{\boldsymbol{\sigma}} \otimes I_F)\, J_{\mathcal{D}}\, H_{\mathrm{out}}\big)
   \;\le\; \kappa_{\boldsymbol{\sigma}}(M, d) := \sum_{\lambda \vdash_d 2M} \operatorname{Tr}(P_\lambda \tau_{\boldsymbol{\sigma}})\,\frac{d + \lambda_1 - 1}{d}
   \;\le\; 1 + 8 e^2\,\frac{M}{d^2} + 6 e\,\frac{\sqrt{M}}{d} + \frac{2}{d}.
   \tag{2.9}
   $$
   In particular, **$\kappa_{\boldsymbol{\sigma}}(M, d) \le 2 + 4 e^2 + 3\sqrt{2}\,e < 43.09 < 44$** for all $d \ge 2$ and $1 \le M \le d^2/2$.

*Proof.*
- **(1):** Let $E_{ab} := |a\rangle\langle b|$ be the standard basis of $\mathfrak{gl}(d)$. Differentiating $(e^{tX})^* = e^{-t X^T}$ for $X \in \mathfrak{u}(d)$ and extending $\mathbb{C}$-linearly shows $E_{ab}$ acts as $-E_{ba}$ on $V^*$. With quadratic Casimir $C_2 := \sum_{a,b=1}^d E_{ab} E_{ba}$ and $E_{ab}^{\mathrm{tot}} = E_{ab}^{(B)} \otimes I_F - I_B \otimes E_{ba}^{(F)}$,
  $$
  C_2^{\mathrm{tot}} - C_2^{(B)} \otimes I_F - I_B \otimes C_2^{(F)}
  \;=\; -2\sum_{a,b=1}^d E_{ab}^{(B)} \otimes E_{ab}^{(F)}
  \;=\; -2\sum_{t=1}^s \sum_{a,b=1}^d |a\rangle\langle b|_{B_t} \otimes |a\rangle\langle b|_F
  \;=\; -2 d\, H_{\mathrm{out}}.
  $$
  On highest weight $\nu = (\nu_1 \ge \cdots \ge \nu_d) \in \mathbb{Z}^d$, $C_2(\nu) = \sum_{k=1}^d \nu_k(\nu_k + d + 1 - 2k)$ (so $C_2(V^*) = d$). For $\nu = \lambda - e_i$, $C_2(\lambda) - C_2(\lambda - e_i) = 2\lambda_i + d - 2i$, yielding $\frac{(2\lambda_i + d - 2i) + d}{2d} = \frac{d + \lambda_i - i}{d}$. For $\nu = (\lambda_1, \dots, \lambda_{d-1}, -1)$ ($\lambda_d = 0$), $C_2(\lambda) - C_2(\nu) = -d$, yielding $0$. Any removable corner $(i, \lambda_i) \ne (m_1(\lambda), \lambda_1)$ satisfies $i > m_1(\lambda)$ and $\lambda_i < \lambda_1$, so $\lambda_i - i \le \lambda_1 - m_1(\lambda) - 2$. Since $i \le \min(d, s)$ and $\lambda_i \ge 1$, every nonzero eigenvalue is $\ge \max(\frac{1}{d}, \frac{d + 1 - s}{d})$.
- **(2):** Put $Y_B := \bigoplus_{\lambda \vdash_d s} \frac{d + \lambda_1 - m_1(\lambda)}{d}\, P_\lambda$. By (1), $H_{\mathrm{out}} \preceq Y_B \otimes I_F$, so $\frac{1}{d^s}\operatorname{Tr}(J_{\mathcal{E}} H_{\mathrm{out}}) \le \frac{1}{d^s}\operatorname{Tr}((\operatorname{Tr}_F J_{\mathcal{E}}) Y_B) = \kappa_{\mathrm{exact}}(s, d) \le \kappa(s, d)$. For $J_{\mathcal{E}^*}$, $U(d) \times S_s$-invariance of $\Pi_{\lambda, \lambda - e_{m_1(\lambda)}}$ and Schur's lemma on $V_\lambda \otimes S^\lambda$ give $\operatorname{Tr}_F(\Pi_{\lambda, \lambda - e_{m_1(\lambda)}}) = \frac{\dim V_{\lambda - e_{m_1(\lambda)}}}{\dim V_\lambda} P_\lambda$ (with $\dim V_{\lambda - e_{m_1(\lambda)}} \ge 1$ for all $s \ge 1$), so $\operatorname{Tr}_F(J_{\mathcal{E}^*}) = I_{d^s}$ and equality holds.  
  For (2.7): $\lambda_1 \le s$ yields $1 + \frac{s-1}{d}$. Under the Robinson–Schensted–Knuth (RSK) bijection on $[d]^s$, the shape of $w \sim \mathrm{Unif}([d]^s)$ is distributed as $\mathrm{SW}(s, d)$, and by Schensted's theorem $\lambda_1(w)$ equals the length of the longest weakly increasing subsequence of $w$. For any integer $L \ge L_0 := \lceil 2 e^2 s/d + 3 e \sqrt{s} \rceil$: if $L > s$ then $\Pr[\lambda_1 \ge L] = 0$; if $L \le s$, union bounding over $\binom{s}{L}$ index subsets and $\binom{L + d - 1}{L}$ weakly increasing words (using $\binom{n}{k} \le (en/k)^k$) gives
  $$
  \Pr[\lambda_1 \ge L]
  \;\le\; \binom{s}{L}\binom{L + d - 1}{L} d^{-L}
  \;\le\; \left(\frac{e^2 s}{L^2} + \frac{e^2 s}{L d}\right)^L
  \;\le\; \left(\frac{1}{9} + \frac{1}{2}\right)^L
  \;=\; \left(\frac{11}{18}\right)^L.
  $$
  Hence $\mathbb{E}[\lambda_1] \le (L_0 - 1) + \sum_{L = L_0}^\infty (11/18)^L < 2 e^2\frac{s}{d} + 3 e\sqrt{s} + \frac{11}{7} < 2 e^2\frac{s}{d} + 3 e\sqrt{s} + 3$. Subtracting $1$ and dividing by $d$ yields (2.7).
- **(3):** Define a single CPTP map $\mathcal{D}_{\mathrm{eff}} : X_1 \cdots X_s \to F$ by executing $\mathcal{C}$ sequentially: whenever $\mathcal{C}$ reaches its $t$-th open slot (along any adaptive classical branch; unused slots on early-halting branches are simply traced out), trace out the circuit's slot-$t$ input register and inject the external wire $X_t$ as slot $t$'s output; complete the final trace-non-increasing map to CPTP (routing any trace defect to $I_F/d$); finally apply $\mathrm{Ad}_{W^\dagger}$ on $F$. Feeding $\Pi^{\Phi^+}_{A'_O X_t} \otimes \bigotimes_{t' \ne t}\frac{I_{X_{t'}}}{d}$ replaces every slot $t' \ne t$ with $\Omega$ identically, so the $t$-th summand of (2.8) is $\le \langle \Phi_d^+ | (\mathrm{id}_{A'_O} \otimes \mathcal{D}_{\mathrm{eff}})(\Pi^{\Phi^+}_{A'_O X_t} \otimes \frac{I}{d^{s-1}}) | \Phi_d^+ \rangle$. Summing over $t = 1, \dots, s$ equals $\frac{1}{d^s}\operatorname{Tr}(J_{\mathcal{D}_{\mathrm{eff}}} H_{\mathrm{out}}) \le \kappa_{\mathrm{exact}}(s, d)$.
- **(4):** Put $\tilde Y_B := \bigoplus_{\lambda \vdash_d 2M} \frac{d + \lambda_1 - 1}{d} P_\lambda \succeq H_{\mathrm{out}}$ (by (1)). Because $H_{\mathrm{out}}$ is **$S_{2M}$-invariant** and $\tau_{\boldsymbol{\sigma}} \in \mathrm{Alg}(S_{2M})$, we have **$[\tau_{\boldsymbol{\sigma}}^{1/2} \otimes I_F,\, H_{\mathrm{out}}] = 0$** (and $[\tau_{\boldsymbol{\sigma}}, \tilde Y_B] = 0$). Hence cyclicity yields
  $$
  \operatorname{Tr}\!\big((\tau_{\boldsymbol{\sigma}} \otimes I_F) J_{\mathcal{D}} H_{\mathrm{out}}\big)
  \;=\; \operatorname{Tr}\!\big((\tau_{\boldsymbol{\sigma}}^{1/2} \otimes I_F) J_{\mathcal{D}} (\tau_{\boldsymbol{\sigma}}^{1/2} \otimes I_F) H_{\mathrm{out}}\big)
  \;\le\; \operatorname{Tr}\!\big(\tau_{\boldsymbol{\sigma}}\operatorname{Tr}_F(J_{\mathcal{D}})\tilde Y_B\big)
  \;=\; \kappa_{\boldsymbol{\sigma}}(M, d).
  $$
  Draw independent pairs $(a_m, b_m) \in [d]^2$ uniformly from $\{a \le b\}$ (size $d_+$) if $\sigma_m = +$ and from $\{a > b\}$ (size $d_-$) if $\sigma_m = -$, and form the insertion tableau $P_m$ by sequentially applying Schensted row insertion of $a_m$ then $b_m$. By induction on $m = 0, \dots, M$, we maintain the two-part invariant: (i) $\Pr[\mathrm{sh}(P_m) = \mu] = \operatorname{Tr}(P_\mu \tau_{\sigma_1, \dots, \sigma_m})$, and (ii) **conditioned on $\mathrm{sh}(P_m) = \mu$, $P_m$ is uniformly distributed over $\mathrm{SSYT}_d(\mu)$**. Indeed, by the Row Bumping Lemma and reverse Schensted bumping, for each $\lambda$ obtained from $\mu$ by adding a horizontal $2$-strip (if $\sigma_m = +$; vertical $2$-strip if $\sigma_m = -$) and each fixed $T \in \mathrm{SSYT}_d(\lambda)$, reverse-bumping the two outer corners of $\lambda \setminus \mu$ recovers a **unique** pair $(P_{m-1}, (a_m, b_m))$ with $P_{m-1} \in \mathrm{SSYT}_d(\mu)$ and $a_m \le b_m$ (resp. $a_m > b_m$); summing over $\mu$ matches Pieri's rule for $V_\mu \otimes \mathrm{Sym}^2(V)$ (resp. $V_\mu \otimes \wedge^2(V)$), keeping $P_m$ uniform on $\mathrm{SSYT}_d(\lambda)$ with total weight $\sum_\mu \frac{\operatorname{Tr}(P_\mu \tau_{<m})}{\dim V_\mu}\cdot \frac{\dim V_\lambda}{d_{\sigma_m}} = \operatorname{Tr}(P_\lambda \tau_{\le m})$. Thus $\lambda_1(w)$ has the exact distribution $\operatorname{Tr}(P_\lambda \tau_{\boldsymbol{\sigma}})$.  
  For any subset $I \subseteq [2M]$ of size $L$ and weakly increasing $z \in [d]^L$, factor $\Pr[w_I = z]$ across the $M$ independent pairs:
  - if $\sigma_m = +$: 1 coordinate has prob $\le \frac{d}{d_+} = \frac{2}{d+1} < \frac{2}{d}$; 2 coordinates have prob $\frac{1}{d_+} = \frac{2}{d(d+1)} < (\frac{2}{d})^2$;
  - if $\sigma_m = -$: 2 coordinates have prob $0$ ($a_m > b_m$ cannot be weakly increasing); 1 coordinate has prob $\le \frac{d-1}{d_-} = \frac{2}{d}$.
  Hence $\Pr[w_I = z] \le (2/d)^L$. Taking $L_0 := \lceil 8 e^2 M/d + 6 e\sqrt{M} \rceil$ gives $\Pr[\lambda_1 \ge L] \le \big(\frac{4 e^2 M}{L^2}(1 + \frac{L}{d})\big)^L \le (\frac{11}{18})^L$ for all $L \ge L_0$, whence $\mathbb{E}[\lambda_1] \le 8 e^2 M/d + 6 e\sqrt{M} + 3$, giving (2.9). $\square$

---

<a id="lemma-c"></a>
### 2.3 Lemma C — Factorial-Free Parallel $P_\perp$ Haar Twirl (`PROVED`, Bisio-Free)

**Lemma C (Factorial-Free Parallel $P_\perp$ Haar Twirl).** *Let $d \ge 2$ and $m \ge 0$ (arbitrary, including $m \ge d$). Let $M_0$ be any finite-dimensional memory space, let $|\psi_\perp\rangle \in \ker\!\big(\sum_{a=1}^m \Pi^{\Phi^+}_{R A_I(a)}\big) \otimes M_0$ (with $\ker(0) = R$ for $m = 0$), let $\mathcal{G} : (\mathbb{C}^d)^{\otimes m} \otimes M_0 \to F \cong \mathbb{C}^d$ be any trace-non-increasing CP map, and let $W \in U(d)$ be any fixed unitary. Then*
$$
\mathbb{E}_{U \sim \mathrm{Haar}(SU(d))} \Big\langle W U \,\Big|\, (\mathrm{id}_R \otimes \mathcal{G})\!\big((I_R \otimes U^{\otimes m} \otimes I_{M_0})|\psi_\perp\rangle\langle\psi_\perp|(I_R \otimes U^{\dagger\otimes m} \otimes I_{M_0})\big) \,\Big|\, W U \Big\rangle_{RF}
\;\le\; \frac{m + d - 1}{d\big(d(d - 1) + m\big)}\,\|\psi_\perp\|_2^2.
\tag{2.10}
$$
*(For $m \le d$, the prefactor is $\le \frac{2d - 1}{d^2(d - 1)} \le \frac{3}{d^2}$ for $d \ge 3$ and $\le \frac{4}{d^2}$ for $d = 2$ — eliminating the $m^3 2^m m!$ growth of `04` Lemma 3.1 in the parallel regime.)*

*Proof.* For $m = 0$, $\mathbb{E}_U |WU\rangle\langle WU| = I_{d^2}/d^2$, matching $\frac{d - 1}{d^2(d - 1)} = \frac{1}{d^2}$. Assume $m \ge 1$. Absorb $W^\dagger$ into $\mathcal{G}$ so $W = I_d$, and dilate $\mathcal{G}$ to a contraction $K : (\mathbb{C}^d)^{\otimes m} \otimes M_0 \to F \otimes E$ ($\|K\|_\infty \le 1$). Using $\langle U|_{RF} = \langle\Phi_d^+|_{RF}(U_R^* \otimes I_F)$, the LHS of (2.10) equals $\mathbb{E}_U \|(\langle\Phi_d^+|_{RF}\otimes I_E)(I_R\otimes K)(U_R^*\otimes U^{\otimes m}\otimes I_{M_0})|\psi_\perp\rangle\|_2^2$.

By **Lemma B(1)**, every $V_{\lambda - e_i}$ inside $R \otimes (\mathbb{C}^d)^{\otimes m}$ has strictly positive eigenvalue $\frac{d + \lambda_i - i}{d} \ge \frac{1}{d} > 0$ (for **every** $m \ge 1$, including $m \ge d$, where $\ell(\lambda) = d$ has trivial kernel!). Thus
$$
\ker\!\left(\sum_{a=1}^m \Pi^{\Phi^+}_{R A_I(a)}\right) \otimes M_0
\;=\; \bigoplus_{\substack{\lambda \vdash_d m \\ \ell(\lambda) < d}} V_{(\lambda; -1)} \otimes \big(S^\lambda \otimes M_0\big),
$$
where $(\lambda; -1) := (\lambda_1, \dots, \lambda_{d-1}, -1)$ restrict to **pairwise non-isomorphic $SU(d)$-irreps**: if two highest weights $\nu = (\lambda; -1)$ and $\nu' = (\lambda'; -1)$ differed by a constant shift $(c, \dots, c)$, comparing the $d$-th coordinates $\nu_d = \nu'_d = -1$ immediately forces $c = 0$, hence $\lambda' = \lambda$. Decompose $|\psi_\perp\rangle = \sum_{\lambda : \ell(\lambda) < d} |\psi_\lambda\rangle$ orthogonally and set $T_\lambda := (\langle\Phi_d^+|_{RF}\otimes I_E)(I_R\otimes K)\big|_{V_{(\lambda;-1)}\otimes(S^\lambda\otimes M_0)}$. By Peter–Weyl orthogonality over $SU(d)$ (treating $S^\lambda \otimes M_0$ as a single multiplicity space, avoiding any $f^\lambda$ factor),
$$
\mathrm{LHS} \;=\; \sum_{\substack{\lambda \vdash_d m \\ \ell(\lambda) < d}} \frac{1}{\dim V_{(\lambda;-1)}}\,\operatorname{Tr}\!\big(T_\lambda^\dagger T_\lambda\,(I_{V_{(\lambda;-1)}} \otimes \sigma_\lambda)\big),
\qquad \sigma_\lambda := \operatorname{Tr}_{V_{(\lambda;-1)}}(|\psi_\lambda\rangle\langle\psi_\lambda|),
\quad \operatorname{Tr}\sigma_\lambda = \|\psi_\lambda\|_2^2.
$$
Enlarging the partial trace from $V_{(\lambda;-1)} \subset V_R^* \otimes V_\lambda$ to $V_R^* \otimes V_\lambda$ yields
$$
\operatorname{Tr}_{V_{(\lambda;-1)}}(T_\lambda^\dagger T_\lambda)
\;\preceq\; \operatorname{Tr}_{V_R^* \otimes V_\lambda}\!\big((I_R \otimes K^\dagger)(\Pi^{\Phi^+}_{RF}\otimes I_E)(I_R \otimes K)\big)
\;=\; \frac{1}{d}\operatorname{Tr}_{V_\lambda}(K^\dagger K)
\;\preceq\; \frac{\dim V_\lambda}{d}\, I_{S^\lambda \otimes M_0},
$$
so $\mathrm{LHS} \le \max_{\lambda \vdash m,\, \ell(\lambda) < d} \frac{\dim V_\lambda}{d\,\dim V_{(\lambda;-1)}}\|\psi_\perp\|_2^2$. By the Weyl dimension formula, for $\lambda = (\lambda_1, \dots, \lambda_{d-1}, 0)$, all factors with $1 \le i < j \le d - 1$ cancel, leaving
$$
\frac{\dim V_{(\lambda;-1)}}{\dim V_\lambda}
\;=\; \prod_{i=1}^{d-1} \frac{\lambda_i + 1 + d - i}{\lambda_i + d - i}
\;=\; \prod_{i=1}^{d-1}\!\left(1 + \frac{1}{x_i}\right),
\qquad x_i := \lambda_i + d - i.
$$
The strictly decreasing vector $x_1 > \cdots > x_{d-1} \ge 1$ has the same sum as $y_i := \frac{m}{d-1} + d - i$ and majorizes it ($\sum_{i=1}^k (x_i - y_i) = \sum_{i=1}^k(\lambda_i - \frac{m}{d-1}) \ge 0$ since $\lambda_1 \ge \cdots \ge \lambda_{d-1}$). Because $g(x) := \ln(1 + 1/x)$ is strictly convex on $(0, \infty)$ ($g''(x) = \frac{2x+1}{x^2(x+1)^2} > 0$), **Karamata's inequality** yields
$$
\frac{\dim V_{(\lambda;-1)}}{\dim V_\lambda}
\;\ge\; \prod_{i=1}^{d-1} \frac{\frac{m}{d-1} + d - i + 1}{\frac{m}{d-1} + d - i}
\;=\; \frac{\frac{m}{d-1} + d}{\frac{m}{d-1} + 1}
\;=\; \frac{d(d - 1) + m}{m + d - 1}.
$$
Inverting and dividing by $d$ gives (2.10) (exact equality at $d = 2$ for all $m \ge 0$). $\square$

---

<a id="3-unrestricted-omega-delta2-d-lower-bound"></a>
## 3. Log-Free, Bisio-Free Unrestricted $\Omega(\delta^2 d)$ Lower Bound (**ASB-30**)

<a id="theorem-4"></a>
**Theorem 4 (`ASB-30`: Two-Sided Multi-Call Bootstrap; Upgrades `ASB-10`).** *Let $d \ge 4$, $q_A, q_B \ge 1$, $4 q_A \le r_A$ (when $q_A \ge 2$; if $q_A = 1$, allow any $r_A \ge 1$), $4 q_B \le r_B$ (when $q_B \ge 2$; if $q_B = 1$, allow any $r_B \ge 1$), and $r_A r_B \le c_1 d^2$. In the exact setup of [`04`](04-omega-d-unrestricted-lower-bound.md#theorem-3-4) Theorem 3.4 (uniform Haar mixtures of $r_A, r_B$ unitaries in $SU(d)$, fixed probe $|+\rangle_C |\Phi_d^+\rangle_{RT}$, average-case trace distance), every unrestricted adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ obeys (completely log-free and **Bisio-free**):*
$$
\operatorname{err}(Q; d) \;\ge\; \frac{1}{2} - 2\mu_S - \frac{r_A r_B}{2 d^2} - \eta_{\mathrm{high}} - \sqrt{(1+\mu_S)\,\frac{28\,q_A q_B}{3 d^2}} - \sqrt{\Delta_A \min(1+\mu_S, \tilde\Delta_A)} - \sqrt{\Delta_A \Delta_B} - \sqrt{\Delta_B \min(1+\mu_S, \tilde\Delta_B)},
\tag{3.1}
$$
*where we adopt the convention **$\Delta_A = \tilde\Delta_A := 0$ when $q_A = 1$** (since $\mathcal{I}_{3a} = \mathcal{I}_{3b} = \emptyset$ identically) and **$\Delta_B = \tilde\Delta_B := 0$ when $q_B = 1$** (since $\mathcal{I}_{3b} = \mathcal{I}_4 = \emptyset$), and for $q_A \ge 2$ (resp. $q_B \ge 2$, symmetrically swapping $A \leftrightarrow B$), $\Delta_A$ is as in `04` Theorem 3.4:*
$$
\Delta_A \;:=\; \frac{8(q_A - 1)}{r_A}\!\left(1 + \frac{q_A - 1}{d}\right) + \frac{816\,q_A^2 q_B}{r_A d^2} + 2 r_A r_B e^{-c'' d^2},
$$
$$
\tilde\Delta_A \;:=\; \frac{16(q_A - 1)}{3 r_A}\!\left(1 + \frac{q_A - 1}{d}\right)\!\left(1 + \frac{q_B - 1}{d}\right) + \frac{821\,q_A^2 q_B}{r_A d^2}
\qquad \Big(821 > 820\tfrac{2}{3} = \tfrac{2}{3} + 4 + 816\Big).
\tag{3.2}
$$
*Consequently, there exist absolute constants $c_0, c'_1, c''_1 > 0$ (log-free, **Bisio-free**) such that for **every** $d \ge 2$ and **every** $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$):*
1. *(Symmetric total queries):* **$Q_\varepsilon(\mathcal{S}_d) \ge c_0\,\delta^2 d$** *(upgrades `04` Cor. 3.5's $\Omega(\delta^3 d)$; beats `04` Thm. 4.3's $\Omega(\delta\sqrt{d})$ all the way down to $\delta = d^{-1/2}$).*
2. *(Bounded-slot asymmetric, $1 \le q_A, q_B \le d$):* **$q_A q_B \ge c'_1\,\delta^4 d^2$** *(upgrades `04` Cor. 3.6's $\Omega(\delta^6 d^2)$).*
3. *(All $1 \le q_A \le q_B$, unrestricted):* **$q_A q_B\big(1 + \frac{q_B - 1}{d}\big) \ge c''_1\,\delta^5 d^2$** *(upgrades `04` Cor. 3.6's $\Omega(\delta^6 d^2)$).*

*Proof.* In `04` Theorem 3.4, split Case 3 ($\mathcal{I}_3 = \{2 \le m_i \le \lfloor d/2\rfloor,\; n_j \ge 1\}$) into $\mathcal{I}_{3a} := \{2 \le m_i \le \lfloor d/2\rfloor,\; n_j = 1\}$ and $\mathcal{I}_{3b} := \{2 \le m_i, n_j \le \lfloor d/2\rfloor\}$ (empty when $q_A = 1$, giving $\Delta_A = \tilde\Delta_A = 0$, and symmetrically for $\mathcal{I}_4$ when $q_B = 1$).
- **On $\mathcal{I}_{3b}$:** Pair the `00`-sum ($\le \Delta_A$) with the `11`-sum ($\le \Delta_B$) via block-PSD Cauchy–Schwarz to get $\sqrt{\Delta_A \Delta_B}$.
- **On $\mathcal{I}_{3a}$ (assuming $q_A \ge 2$):** Pair the `00`-sum ($\le \Delta_A$) with the `11`-sum $\Sigma_A^{(11)} := \mathbb{E}\sum_{(i, j) \in \mathcal{I}_{3a}} \langle U_i V_j | \rho_{11} | U_i V_j \rangle$. Fix $(\mathbf{s}_B, V_{\mathrm{fix}})$ and each singleton-$B$ slot $b \in \mathrm{Sing}_B(\mathbf{s}_B)$ (calling $V_{j_b}$ once). Apply `04` Lemma 2.1(2) to $V_{j_b}$ with $W = U_i$:
  $$
  \mathbb{E}_{V_{j_b}}\langle U_i V_{j_b} | \rho_{11} | U_i V_{j_b} \rangle
  \;\le\; \frac{1}{d^2 - 1} + \Big\langle U_i \,\Big|\, (\mathrm{id}_{A'_O} \otimes \mathcal{E}_b)\!\big(\Pi^{\Phi^+}_{A'_O B_O(b)} \otimes \nu_b\big) \,\Big|\, U_i \Big\rangle_{A'_O F}.
  $$
  Average over $V_{\mathrm{sing}, \setminus b}$ (replacing every $b' \in \mathrm{Sing}_B \setminus \{b\}$ by $\Omega$). Realize the second term as the output of a single forward-causal normalized adaptive circuit $\mathcal{A}_b(U)$ leaving a fresh reference $A'_O$ untouched (initialized in $|\Phi_d^+\rangle_{A'_O X}$ with $X$ kept untouched in private memory until slot $b$, so $A'_O$ has reduced state $I_{A'_O}/d$ decoupled from the circuit prior to slot $b$): maintain a monotone 1-bit classical flag `has_hit_b` initialized to $0$. At call $b$ to $B$, measure $\{\Pi^{\Phi^+}_{R B_I(b)},\, I - \Pi^{\Phi^+}_{R B_I(b)}\}$:
  - *On success (probability $\beta_b$):* set `has_hit_b := 1`, discard $(R, B_I(b))$, and inject $X$ into $B_O(b)$.
  - *On failure (probability $1 - \beta_b$):* keep `has_hit_b = 0` (`abort = 1`), trace out $X$, feed dummy $|0\rangle$ into all subsequent $A$-calls (so **all** $m_i$ calls to $U_i$ still execute on every run), and zero out the final subnormalized output block $\sigma_b(U)_{A'_O F}$.

  Apply **`04` Lemma 3.2** directly as a black box to $U_i$ (for each $i$ with $2 \le m_i \le \lfloor d/2\rfloor$) inside $\mathcal{A}_b(U)$ with singleton target $J = \{I_d\}$ ($\|G_J\|_\infty = |J| = 1$):
  1. *From `Lemma 2.1(2)` $\frac{1}{d^2 - 1} \le \frac{4}{3 d^2}$:* $\mathbb{E}[\#\{i : m_i \ge 2\}] \le \frac{q_A(q_A - 1)}{2 r_A}$; summed over $b \in \mathrm{Sing}_B$ ($\le q_B$) yields $\le \frac{2 q_A^2 q_B}{3 r_A d^2}$.
  2. *Never-hit sum of `Lemma 3.2`:* Since $q_A / r_A \le 1/4$, $2 \cdot 16 \sum_{m=2}^\infty m^3 2^{-m} = 32 \cdot 25.5 = 816$, contributing $\le \frac{816\,q_A^2}{r_A d^2}$ per slot $b$, hence $\le \frac{816\,q_A^2 q_B}{r_A d^2}$ total.
  3. *Query weights when `has_hit_b == 0` (either $a \prec b$, where $X$ is untouched, or $b \prec a$ and `abort = 1`, where $X$ was traced out):* $A'_O$ is strictly in product state $\frac{I_{A'_O}}{d}$, so $\langle\Phi_d^+|\omega^{(a,\mathrm{no\text{-}hit})}_{A'_O A_I(a)}|\Phi_d^+\rangle \le \frac{1}{d^2}$. Using $m^2\mathbf{1}[m \ge 2] \le 2m(m - 1)$ ($\forall m \ge 1$) and $\sum_{i=1}^{r_A}\mathbb{E}[m_i(m_i - 1)] = \frac{q_A(q_A - 1)}{r_A}$ gives $\frac{2}{d^2}\sum_i \mathbb{E}[m_i^2\mathbf{1}[m_i \ge 2]] \le \frac{4 q_A(q_A - 1)}{r_A d^2}$ per slot $b$, summing to $\le \frac{4 q_A^2 q_B}{r_A d^2}$. Combining (1)–(3): **$\frac{2}{3} + 4 + 816 = 820\frac{2}{3} < 821$**.
  4. *Query weights when `has_hit_b == 1` ($\tilde\beta_{a, b}$):* Shelve each $a \in \mathrm{Sing}_A$ into $S_a \cong \mathbb{C}^{d+1} = \mathbb{C}^d \oplus \mathbb{C}|\bot\rangle$, placing $|\bot\rangle$ whenever `has_hit_b == 0` (including when $a \prec b$ and $b$ later hits!) and $A_I(a) \in \mathbb{C}^d$ whenever `has_hit_b == 1`, while feeding $\frac{I_d}{d}$ into $A_O(a)$ (so $\operatorname{Tr}_{S_a}\circ\tilde\Omega_a = \Omega$ on both branches). The projector sum $\sum_{a \in \mathrm{Sing}_A} \Pi^{\Phi^+}_{A'_O S_a}$ (which kills $|\bot\rangle$) vanishes identically on the final `has_hit_b == 0` branch (trace $1 - \beta_b$, since `has_hit_b` is monotone non-decreasing) and obeys $\preceq (1 + \frac{q_A - 1}{d}) I$ on the final `has_hit_b == 1` branch (trace $\beta_b$, as $\|P_a P_{a'}\|_\infty = 1/d$). Thus $\sum_{a \in \mathrm{Sing}_A}\mathbb{E}_{U_{\mathrm{sing}}}[\tilde\beta_{a, b}] \le (1 + \frac{q_A - 1}{d})\mathbb{E}_{U_{\mathrm{sing}}}[\bar\beta_b]$. By `04` Lemma 3.3 bootstrapping on $\mathbf{s}_A$ (since $\tilde\beta_{a, b}$ depends only on $\mathbf{s}_{A, <a}$), $\mathbb{E}_{\mathbf{s}_A, U}\sum_{a=1}^{q_A}\tilde\beta_{a, b} \le \frac{4}{3}(1 + \frac{q_A - 1}{d})\mathbb{E}[\beta_b]$. Multiplying by $2\,\mathbb{E}[m_{i_a}\mathbf{1}[m_{i_a} \ge 2]\mid \mathbf{s}_{A, <a}] \le \frac{4(q_A - 1)}{r_A}$ and summing over $b \in \mathrm{Sing}_B$ using `04` Lemma 3.3 Step 2 ($\sum_{b \in \mathrm{Sing}_B}\mathbb{E}_{V_{\mathrm{sing}}}[\beta_b] \le 1 + \frac{q_B - 1}{d}$ for every fixed $(\mathbf{s}_A, U, V_{\mathrm{fix}})$) yields $\frac{16(q_A - 1)}{3 r_A}(1 + \frac{q_A - 1}{d})(1 + \frac{q_B - 1}{d})$.

This gives $\Sigma_A^{(11)} \le \tilde\Delta_A$ (while the trivial bound $\Sigma_A^{(11)} \le 1 + \mu_S$ remains valid). Bounding $\mathcal{I}_4$ symmetrically yields (3.1).

**Deduction of Corollaries 1–3:** Pick $c_2 \in (0, \min(c_1, \frac{1}{16})]$ with $2\mu_S \le \frac{\delta}{3}$ and $1 + \mu_S \le \frac{13}{12} < 2$. Choose a universal dimension threshold $d_* \ge 4$ such that **$2 c_2 d^2 e^{-c'' d^2} \le 10^{-4}$** for all $d \ge d_*$, and require $c_0, c'_1, c''_1 > 0$ to be small enough that whenever a claimed lower bound exceeds $1$ we automatically have $d \ge d_*$ (for $2 \le d < d_*$, choosing $c_0 \le 1/d_*$, $c'_1, c''_1 \le 1/d_*^2$ makes all three bounds $\le 1 \le q_A q_B$ hold trivially, since $\varepsilon < \frac{1}{2}$ forces $q_A, q_B \ge 1$). Assume $d \ge d_*$:
1. Pad any budget-$q$ circuit to $q_A = q_B = q \ge 1$, set $r_A = r_B = \lfloor \sqrt{c_2}\,\delta d \rfloor$ and $K_{\mathrm{sym}} = 500$. If $q < c_0\,\delta^2 d$ with $c_0 \le \min(\frac{\sqrt{c_2}}{500}, \frac{1}{d_*})$, then $\sqrt{c_2}\delta d > 500/\delta \ge 1000$, and substituting into (3.1) yields total loss $\le 0.5641\,\delta < \delta$ (using $\Delta_A = \tilde\Delta_A = \Delta_B = \tilde\Delta_B = 0$ if $q = 1$), contradiction.
2. If $1 \le q_A, q_B \le d$ and $q_A q_B < c'_1\,\delta^4 d^2$ with $c'_1 \le \min(\frac{c_2}{4 \cdot 500^2}, \frac{1}{d_*^2})$, set $r_A := \lceil 500 q_A / \delta \rceil$ and $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor$ (valid since $r_A \le \frac{c_2}{2}\delta^2 d^2$); (3.1) yields $\eta_{\mathrm{high}} \le 2.60 \times 10^{-10}\,\delta$ and total loss $\le 0.4654\,\delta < \delta$ (using the $q_A = 1 / q_B = 1$ zero convention if applicable), contradiction.
3. If $q_A = 1$, $\Delta_A = \tilde\Delta_A = 0$ identically; setting $r_A = 1, r_B = \lfloor c_2 \delta^2 d^2 \rfloor$ in (3.1) leaves only $\mathcal{I}_4$, giving $\sqrt{\Delta_B \tilde\Delta_B} \le c\delta \implies q_B(1 + \frac{q_B - 1}{d}) = \Omega(\delta^3 d^2) \ge \Omega(\delta^5 d^2)$ (completely Bisio-free). If $q_A > d$, $q_A q_B > d^2 \ge \delta^5 d^2$ trivially. For $2 \le q_A \le d$ and $q_A q_B(1 + \frac{q_B - 1}{d}) < c''_1\,\delta^5 d^2$, set $r_A := \lceil K q_A / \delta^2 \rceil$ ($K = 4000$) and $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor$: we have $r_A \le \frac{c_2}{2}\delta^2 d^2$ (as $q_A^2 < c''_1\delta^5 d^2 \implies \delta^{3/2} d > 1/\sqrt{c''_1}$), $\sqrt{\Delta_A(1 + \mu_S)} = O(\delta/\sqrt{K})$, $\sqrt{\Delta_B \tilde\Delta_B} = O(\frac{q_B}{r_B}(1 + \frac{q_B - 1}{d})) = O(\frac{K c''_1}{c_2}\delta)$, and $\sqrt{\Delta_A \Delta_B} = O(\delta^{3/2}/\sqrt{K})$. For sufficiently small $c''_1 > 0$, total loss is $\le 0.45298\,\delta < \delta$, contradicting $\operatorname{err}(Q; d) \le \frac{1}{2} - \delta$. $\square$

*Remark (Remaining $\delta^2 d \to \delta d$ gap — `OPEN`):* The sole source of $\delta^2$ instead of $\delta$ in Theorem 4(1) is the Gram deviation $2\mu_S = O(r/d) \le \delta/3$, forcing $r = \Theta(\delta d)$ instead of $\Theta(\sqrt{\delta}\,d)$. Numerically (in [`checks/verify_milestone2.py`](../checks/verify_milestone2.py)), the polar witness $W := W_0 W_1^\dagger$ ($W_k := S_k(S_k^\dagger S_k)^{-1/2}$) has $\frac{1}{2} - \mathbb{E}\operatorname{Tr}(W^\dagger\rho_{\mathrm{sw},01}) = \frac{1}{2} - \frac{1}{2 r_A r_B}\mathbb{E}\operatorname{Tr}(G_0^{1/2} G_1^{1/2}) = O(r_A r_B/d^2)$ (e.g., $0.0191$ vs. $\mu_S = 0.9824$ at $d = 8, r_A = r_B = 4$), but decoupling $(S_k^\dagger S_k)^{-1/2}$ across used vs. unused pairs remains open.

---

<a id="4-asymmetric-curve-closure"></a>
## 4. Closing the Unrestricted Adaptive Asymmetric Curve: $q_A q_B = \tilde\Omega(d^2)$ (**ASB-31**)

<a id="theorem-5"></a>
**Theorem 5 (`ASB-31`: Exact Unrestricted Asymmetric Query Tradeoff; Upgrades `ASB-11` Thm. 4.6(2)).** *There exist absolute constants $c_5, c_2 > 0$ and $K := 4000$ such that for **every** $d \ge 2$, **every** $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), and **every** unrestricted adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ with per-slot budgets $1 \le q_A \le q_B$ and $\operatorname{err}(Q; d) \le \varepsilon$ (already on uniform Haar mixtures of $SU(d)$ unitaries; uses Bisio et al. 2010 inside `pre-only`):*
$$
q_A\, q_B \;\ge\; c_5\, d^2 \min\!\left(\delta^6,\;\; \frac{\delta^4}{\ln(2 d)}\right).
\tag{4.1}
$$
*Moreover, the bound is **completely log-free** ($q_A q_B = \Omega(\delta^6 d^2)$) whenever $q_A = 1$ (`04` Thm. 4.2 gives $\Omega(\delta^4 d^2)$; [Theorem 2](#theorem-2) gives $\Omega(\delta^3 d^2)$ when $q_2 \le d$) or **$q_A \ge \frac{c_2}{K}\,\delta^4 d$** (via `04` Prop. 5.1; and [Theorem 4](#theorem-4) gives log-free, Bisio-free $\Omega(\delta^4 d^2)$ whenever $q_A, q_B \le d$).*

*Proof.* For $q_A = 1$, `04` Theorem 4.2 gives $q_B = \Omega(\delta^4 d^2)$ log-free. Assume $2 \le q_A \le q_B$ and suppose for contradiction that (4.1) fails. Pick $c_2 \in (0, \min(c_1, \frac{1}{16})]$ as in `04` Theorem 4.6 ($2\mu_S \le \frac{\delta}{3}$, $1 + \mu_S < 2$) and $K := 4000$. Since $4 \le q_A^2 \le q_A q_B < c_5 \delta^6 d^2$, we have $q_A < \sqrt{c_5}\,\delta^3 d$ and $\delta d \ge \delta^3 d > 2/\sqrt{c_5}$. For $c_5 > 0$ small enough, $d \ge 4$, $2 c_2 d^2 e^{-c'' d^2} \le 10^{-4}$, and $q_A < \frac{d}{2} < k_*$, so $\eta_{\mathrm{high}, A} = 0$ identically **and** $\kappa(q_A, d) \le 1 + \frac{q_A - 1}{d} < 2$ automatically (RSK is not even needed!). Set $r_A := \lceil K q_A / \delta^2 \rceil \le \frac{2 K q_A}{\delta^2}$; then $\frac{r_A}{(c_2/2)\delta^2 d^2} < \frac{4 K \sqrt{c_5}}{c_2 \delta d} < \frac{2 K c_5}{c_2} \le 1$ (for $c_5 \le \frac{c_2}{2K}$). Put $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor \ge \frac{c_2 \delta^4 d^2}{4 K q_A}$, so $r_A r_B \le c_2 \delta^2 d^2 \le c_1 d^2$ and $q_A \le r_A / 4$.

In `04` Theorem 4.6, keep the exact same bounds on:
- `unused`: magnitude $\le \frac{r_A r_B}{2 d^2}$;
- `multi-call A` (**post-square-root** single-sided CS contribution): $\le \sqrt{2\Delta_A}$ with $\Delta_A < 0.005\,\delta^2$ (keeping single-sided CS intentionally avoids any $q_B/d$ factor);
- `singleton A, pre-only` (**pre-square-root** `00`-sum): $\le \frac{10 q_A q_B}{3 d^2}$ (via `04` Lemma 2.5, invoking Bisio et al.);
- `singleton A, post-only` (**pre-square-root** `11`-sum): $\le \frac{7 q_A q_B}{3 d^2}$.

We upgrade **only** the `singleton A, both` pre-square-root `11`-sum $\Sigma_{\mathrm{both}}$ (pairs $(i, j)$ where $U_i$ is called once at slot $a_k$ and $V_j$ is called both strictly before and strictly after $a_k$).

Fix $(\mathbf{s}_A, \mathbf{s}_B, V, U_{\mathrm{mult}})$ and let $a_1 < \cdots < a_s$ ($s := |\mathrm{Sing}_A(\mathbf{s}_A)| \le q_A$) be the singleton-$A$ slots in chronological visit order. Decompose each slot $a_k$ by the classical stopping time $T_{a_k} = t \in \{0, \dots, q_B\}$ (number of $B$-calls executed strictly before $A_{a_k}$, recorded by orthogonal projectors $\{\Pi_t^{(k)}\}_{t=0}^{q_B}$ on memory $M_{k-1}$). Applying `04` Lemma 2.1(2) to $U_{i_{a_k}}$ on `11` (via $|U_{i_{a_k}} V_j\rangle = (V_{j, R}^T \otimes I_F)|U_{i_{a_k}}\rangle$, shifting $V_j$ onto $|V_j\rangle\langle V_j|_{R A_I(a_k)}$ and leaving target $W = I_d$, **independent of $j$**) and averaging over $U_{\mathrm{sing}, \setminus a_k}$ gives, for every $k \in [s]$, $t \in \{0, \dots, q_B\}$, and $j \in J_{\mathrm{pre}}(t)$,
$$
\mathbb{E}_{U_{\mathrm{sing}}}\langle U_{i_{a_k}} V_j | \rho_{11}^{(a_k, t)} | U_{i_{a_k}} V_j \rangle
\;\le\; \frac{p_{a_k, t}}{d^2 - 1} + \operatorname{Tr}\!\Big[\big(|V_j\rangle\langle V_j|_{R A_I(a_k)} \otimes \bar A_{a_k, t}(\mathbf{s}_{B, >t})\big)\,\bar\omega^{(a_k, t)}(\mathbf{s}_{B, \le t})\Big],
$$
where $0 \preceq \bar A_{a_k, t}(\mathbf{s}_{B, >t}) \preceq I_{M_{k-1}}$. Taking $\mathbb{E}_{\mathbf{s}_{B, >t} \mid \mathbf{s}_{B, \le t}}$ on $\frac{p_{a_k, t}}{d^2 - 1}\mathbf{1}[j \in \mathbf{s}_{B, >t}]$ and summing over $j, t, k$ gives $\le \frac{q_A q_B^2}{r_B(d^2 - 1)}$.

On $\mathcal{E}_V^c := \{\|G_V - I_{r_B}\|_\infty > \frac{1}{2}\}$ ($\Pr[\mathcal{E}_V^c] \le 2 e^{-c'' d^2}$), the trivial bound is $\le q_A q_B$, contributing $\le 2 q_A q_B e^{-c'' d^2}$. On $\mathcal{E}_V$, construct the coherent shelving state $|\Upsilon(\mathbf{s}_B, V, U_{\mathrm{mult}})\rangle$ by shelving each $A_I(a_k)$ into $S_k$ and injecting $|\Phi_d^+\rangle_{E_k A_O(a_k)}$ (holding all $V_{j_b}$ and $U_{\mathrm{mult}}$ fixed), with orthogonal stopping-time slices $|\Upsilon^{(k-1, t)}\rangle := \Pi_t^{(k)}|\Upsilon^{(k-1)}\rangle$ depending **only on $\mathbf{s}_{B, \le t}$**. Let $P_V$ project onto $\operatorname{span}\{|V_j\rangle\}_{j=1}^{r_B}$ and put $P_k := (P_V)_{R S_k}$ (so $\frac{1}{2} P_V \preceq \Pi_V \preceq \frac{3}{2} P_V$, and $P_k P_{k'} P_k \preceq 4\|M\|_\infty P_k$ for $k \ne k'$ by `04` §2.2, Lemma 2.4). Apply **Lemma A** with a **deterministic** $\Lambda > 0$ (independent of $\mathbf{s}_B$!) to split $|V_j\rangle\langle V_j| = P_k |V_j\rangle\langle V_j| P_k$ via $P_k = \sqrt{\Lambda + 1}\,F_k + R_k$ and $\|u + v\|_2^2 \le 2\|u\|_2^2 + 2\|v\|_2^2$:

1. **$F_k$ sum:** Drop $\bar A_{a_k, t} \preceq I_{M_{k-1}}$. Because $F_k$ acts strictly on $(R, S_{\le k})$ and depends only on $(V, \Lambda)$ (independent of $\mathbf{s}_B$), $F_k$ commutes identically with both $\Pi_t^{(k)}$ and $V_{s \leftarrow k}(\mathbf{s}_B)$, so $F_k|\Upsilon^{(k-1, t)}\rangle$ is independent of $\mathbf{s}_{B, >t}$. For each fixed $t$, take $\mathbb{E}_{\mathbf{s}_{B, >t}\mid \mathbf{s}_{B, \le t}}$ using $\Pr[j \in \mathbf{s}_{B, >t}] \le q_B / r_B$; sum over $j \in J_{\mathrm{pre}}(t)$ using $\Pi_V \preceq \frac{3}{2} P_k$ and $P_k F_k = F_k$; restore $\mathbb{E}_{\mathbf{s}_B}$ by linearity of expectation, sum over $t$ via $\sum_t \Pi_t^{(k)} = I_{M_{k-1}}$, un-shelve via $V_{s \leftarrow k}(\mathbf{s}_B)^\dagger V_{s \leftarrow k}(\mathbf{s}_B) = I_{M_{k-1}}$ *for each fixed $\mathbf{s}_B$*, and sum over $k \in [s]$ via **Lemma A(3)** ($\sum_{k=1}^s F_k^\dagger F_k \preceq I$): total $\le 3(\Lambda + 1)\frac{q_B}{r_B}$.
2. **$R_k$ sum:** For each fixed $(\mathbf{s}_B, V)$, drop $\mathbf{1}[j \in \mathbf{s}_{B, >t}] \le 1$, use $\sum_{j \in J_{\mathrm{pre}}(t)} |V_j\rangle\langle V_j| \preceq \frac{3}{2} P_k$ and **Lemma A(4)** ($R_k^\dagger R_k \preceq \frac{(q_A - 1)\|M\|_\infty}{\Lambda} I$), and apply **Lemma B(3)** (adaptive folding $\mathcal{D}_{\mathrm{eff}}$ over the $s$ singleton-$A$ slots, treating all $V_{j_b}$ and $U_{\mathrm{mult}}$ as fixed internal gates of the comb):
   $$
   \sum_{k=1}^s \sum_{t=0}^{q_B} \operatorname{Tr}_{M_{k-1}}\!\big(\bar\omega^{(a_k, t)}_{M_{k-1}}\,\bar A_{a_k, t}(\mathbf{s}_{B, >t})\big)
   \;\le\; \kappa(s, d) \;\le\; 1 + \frac{q_A - 1}{d} \;<\; 2.
   $$
   Total: $\le \frac{3(q_A - 1)\|M\|_\infty\,\kappa(q_A, d)}{\Lambda}$.

Taking $\mathbb{E}_V[\mathbf{1}_{\mathcal{E}_V}(\cdot)]$ and setting $\Lambda := \sqrt{\frac{(q_A - 1)\,\mathbb{E}_V\|M\|_\infty\,\kappa(q_A, d)}{q_B / r_B}} > 0$ yields
$$
\Sigma_{\mathrm{both}} \;\le\; \frac{3 q_B}{r_B} + 6\sqrt{\frac{q_B}{r_B}\,(q_A - 1)\,\mathbb{E}_V\|M\|_\infty\,\kappa(q_A, d)} + \frac{q_A q_B^2}{r_B(d^2 - 1)} + 2 q_A q_B e^{-c'' d^2}.
\tag{4.2}
$$
Insert `04` Lemma 2.4 ($\mathbb{E}_V\|M\|_\infty \le 3 C_M \frac{r_B \ln(2d)}{d^2}$ — **$r_B$ cancels identically** inside the square root! Moreover, whenever $q_A \ge \frac{c_2}{K}\,\delta^4 d$, we have $r_A \ge c_2 \delta^2 d \implies r_B \le d$, so **`04` Proposition 5.1** removes the $\ln(2d)$ factor completely!) and $\kappa(q_A, d) < 2$:
- $\frac{3 q_B}{r_B} \le \frac{12 K q_A q_B}{c_2 \delta^4 d^2} < \frac{12 K c_5}{c_2}\delta^2$;
- $6\sqrt{2\,\frac{q_B}{r_B}(q_A - 1)\,\mathbb{E}_V\|M\|_\infty} \le 6\sqrt{6 C_M}\sqrt{\frac{q_A q_B \ln(2d)}{d^2}} < 6\sqrt{6 C_M c_5}\,\delta^2$;
- $\frac{q_A q_B^2}{r_B(d^2 - 1)} < \frac{16 K c_5^2}{3 c_2}\delta^8$; and $2 q_A q_B e^{-c'' d^2} \le C_{\mathrm{tail}} c_5 \delta^2$.

Applying block-PSD Cauchy–Schwarz with $\sqrt{1 + \mu_S} < \sqrt{2}$ and choosing $c_5 > 0$ sufficiently small yields $\operatorname{err}(Q; d) > \frac{1}{2} - \delta = \varepsilon$, a contradiction. *(Consistent with the flagged upper bound of `04` Prop. 7.1(2)–(3), which achieves $q_A q_B = \Theta(\delta^2 d^2)$ as $\delta \to 0$ and $\Theta(d^2)$ at fixed $\varepsilon$ on $r_A r_B \le d^2$.)* $\square$

---

<a id="5-depth-2-and-alternation-2-bounds"></a>
## 5. Adaptive Post-Block Monogamy, Tightness, and Depth-2 / $L \le 2$ Bounds (**ASB-32**)

<a id="theorem-1"></a>
### 5.1 Theorem 1 — Optimal Adaptive Post-Block Singleton Monogamy (`PROVED`, uses Bisio et al.)

Consider the exact adaptive setup of [`06`](06-depth-parallel-and-dPBT-tightness.md#lemma-4-1) Lemma 4.1: an initial pure state $|\Psi_0(U)\rangle_{R B_I(b_1) M_0}$ prepared using $q_A \ge 0$ adaptive forward queries to $U \sim \mathrm{Haar}(SU(d))$ (leaving $R$ untouched), followed by $s \ge 1$ adaptive slots $b_1 < \cdots < b_s$ querying independent unitaries $V_1, \dots, V_s \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$ with intermediate $(U, V)$-independent isometries $G_t : B_O(b_t) M_{t-1} \to B_I(b_{t+1}) M_t$ ($1 \le t \le s - 1$) and a final trace-non-increasing CP map $\mathcal{F}_s : B_O(b_s) M_{s-1} \to F$. Put $\nu_t(U, V_{<t}) := \operatorname{Tr}_{R B_I(b_t)}\!\big(\Pi^{\Phi^+}_{R B_I(b_t)} \omega^{(t)}_{R B_I(b_t) M_{t-1}}(U, V_{<t})\big)$ and let $\mathcal{E}_t(V_{>t})$ be the post-$b_t$ subnormalized evolution (with average $\overline{\mathcal{E}}_t := \mathbb{E}_{V_{>t}}[\mathcal{E}_t(V_{>t})] : B_O(b_t) M_{t-1} \to F$).

**Theorem 1 (`ASB-32`: Optimal Adaptive Post-Block Singleton Monogamy).** *For every $d \ge 2$, $q_A \ge 0$, and $s \ge 1$,*
$$
\begin{aligned}
\mathcal{L}(q_A, s, d) &\;:=\; \sum_{t=1}^s \mathbb{E}_{U, V_1, \dots, V_s} \Big\langle U \,\Big|\, \big(\mathrm{id}_{A'_O} \otimes \mathcal{E}_t(V_{>t})\big)\!\big(\Pi^{\Phi^+}_{A'_O B_O(b_t)} \otimes \nu_t(U, V_{<t})\big) \,\Big|\, U \Big\rangle_{A'_O F} \\
&\;\le\; \min\!\left\{\left(1 + \frac{s - 1}{d}\right) F_{\mathrm{dSAR}}(q_A),\;\; 2 F_{\mathrm{dSAR}}(q_A) + 2\sqrt{F_{\mathrm{dSAR}}(q_A)\,\frac{s - 1}{d^2}\,\kappa_{\mathrm{exact}}(s, d)}\right\}.
\end{aligned}
\tag{5.1}
$$
*Using $F_{\mathrm{dSAR}}(q_A) \le \frac{q_A + 1}{d^2}$ (Bisio et al. 2010) and **Lemma B(2)** ($\kappa_{\mathrm{exact}}(s, d) \le \kappa(s, d) < 25$ for $1 \le s \le d^2$), for all $d \ge 2$, $q_A \ge 0$, and $1 \le s \le d^2$:*
$$
\mathcal{L}(q_A, s, d) \;\le\; \frac{2(q_A + 1) + 10\sqrt{(q_A + 1)(s - 1)}}{d^2} \;=\; O\!\left(\frac{(q_A + 1) + \sqrt{(q_A + 1) s}}{d^2}\right) \;\le\; O\!\left(\frac{q_A + s}{d^2}\right)
\tag{5.2}
$$
*(which simplifies to $O(\frac{q_A + \sqrt{q_A s}}{d^2})$ when $q_A \ge 1$).*

*Proof.* The first branch in (5.1) is `06` Lemma 4.1. For the second branch ($s = 1$ is immediate since $2 F_{\mathrm{dSAR}}(q_A) \ge F_{\mathrm{dSAR}}(q_A)$; assume $s \ge 2$), apply the coherent shelving isometries $W_{t \to t+1} : M_{t-1} \to E_t S_{t+1} M_t$ of `06` Lemma 4.1 Step 1, yielding pure states $|\Upsilon^{(t-1)}(U)\rangle_{R S_{\le t} E_{<t} M_{t-1}}$ and $|\Upsilon(U)\rangle = (I_{R S_{\le t} E_{<t}} \otimes V_{s \leftarrow t})|\Upsilon^{(t-1)}(U)\rangle$. Define the PSD operator on $M_{t-1}$ via the Hilbert–Schmidt adjoint $\overline{\mathcal{E}}_t^\dagger : \mathcal{L}(F) \to \mathcal{L}(B_O(b_t) M_{t-1})$:
$$
A_t(U) \;:=\; \operatorname{Tr}_{A'_O B_O(b_t)}\!\Big[\big(\Pi^{\Phi^+}_{A'_O B_O(b_t)} \otimes I_{M_{t-1}}\big)\,(\mathrm{id}_{A'_O} \otimes \overline{\mathcal{E}}_t^\dagger)\big(|U\rangle\langle U|_{A'_O F}\big)\Big],
\qquad 0 \preceq A_t(U) \preceq I_{M_{t-1}}.
$$
With $P_t := \Pi^{\Phi^+}_{R S_t}$ ($t \in [s]$), the $t$-th summand of $\mathcal{L}$ equals $\mathbb{E}_U \langle\Upsilon^{(t-1)}(U)|(P_t \otimes A_t(U))|\Upsilon^{(t-1)}(U)\rangle$. Apply **Lemma A** with any $\Lambda > 0$ to $P_1, \dots, P_s$: substituting $P_t = \sqrt{\Lambda + 1}\,F_t + R_t$ and applying $\|u + v\|_2^2 \le 2\|u\|_2^2 + 2\|v\|_2^2$ to $(P_t \otimes A_t(U)^{1/2})|\Upsilon^{(t-1)}(U)\rangle$ yields
$$
\langle\Upsilon^{(t-1)}(U)|(P_t \otimes A_t(U))|\Upsilon^{(t-1)}(U)\rangle
\;\le\; 2(\Lambda + 1)\operatorname{Tr}\!\big(A_t(U)\,\tilde\nu_t(U)\big) + 2\langle\Upsilon^{(t-1)}(U)|(R_t^\dagger R_t \otimes A_t(U))|\Upsilon^{(t-1)}(U)\rangle,
$$
where $\tilde\nu_t(U) := \operatorname{Tr}_{R S_{\le t} E_{<t}}\!\big(F_t|\Upsilon^{(t-1)}(U)\rangle\langle\Upsilon^{(t-1)}(U)|F_t^\dagger\big)$ on $M_{t-1}$.
1. *$F_t$ sum:* By **Lemma A(2)**, $F_t$ acts strictly on $(R, S_{\le t})$ and commutes with $V_{s \leftarrow t}$. By **Lemma A(3)**, $\{F_1, \dots, F_s, F_0 := \sqrt{I - \sum_{t=1}^s F_t^\dagger F_t}\}$ is a valid $(U, V)$-independent instrument on $|\Upsilon(U)\rangle$. On outcome $t \in [s]$, apply the zero-defect Stinespring uncomputation $V_{s \leftarrow t}^\dagger(\cdot)V_{s \leftarrow t}$ to store $\tilde\nu_t(U)$; online, inject $\rho_X$ into $B_O(b_t)$ and run the CPTP completion of $\overline{\mathcal{E}}_t$. This is a valid adaptive $q_A \to 1$ unitary dSAR protocol, so $\sum_{t=1}^s \mathbb{E}_U\operatorname{Tr}(A_t(U)\tilde\nu_t(U)) \le F_{\mathrm{dSAR}}(q_A)$.
2. *$R_t$ sum:* For $t' \ne t$, $P_t P_{t'} P_t = \frac{1}{d^2} P_t$, so $P_t H_{t-1} P_t = \frac{t - 1}{d^2} P_t \preceq \frac{s - 1}{d^2} P_t$. By **Lemma A(4)**, $R_t^\dagger R_t \preceq \frac{s - 1}{4\Lambda d^2} I$, so by **Lemma B(3)** (with $W = U$):
   $$
   \sum_{t=1}^s \langle\Upsilon^{(t-1)}(U)|(R_t^\dagger R_t \otimes A_t(U))|\Upsilon^{(t-1)}(U)\rangle
   \;\le\; \frac{s - 1}{4\Lambda d^2}\sum_{t=1}^s \operatorname{Tr}_{M_{t-1}}\!\big(\bar\omega^{(t)}_{M_{t-1}}(U)\,A_t(U)\big)
   \;\le\; \frac{s - 1}{4\Lambda d^2}\,\kappa_{\mathrm{exact}}(s, d).
   $$

Combining gives $\mathcal{L} \le 2(\Lambda + 1) F_{\mathrm{dSAR}}(q_A) + \frac{s - 1}{2\Lambda d^2}\kappa_{\mathrm{exact}}(s, d)$. Setting $\Lambda := \sqrt{\frac{(s - 1)\kappa_{\mathrm{exact}}(s, d)}{4 d^2 F_{\mathrm{dSAR}}(q_A)}} > 0$ (valid since $s \ge 2$ and $F_{\mathrm{dSAR}}(q_A) \ge d^{-2} > 0$) yields (5.1). $\square$

*(Numerical illustration: at $(d, q_A, s) = (1000, 31622, 31622) \approx (1000, d^{3/2}, d^{3/2})$, `ASB-21` Lemma 4.1 gives the vacuous bound $1.0316 > 1$, whereas Theorem 1 gives **$0.1713$** with the self-contained RSK bound (2.7) ($\kappa_{\mathrm{RSK}} = 2.9195$) and **$0.1377$** ($= 2F + 2\sqrt{F\frac{s-1}{d^2}\kappa_{\mathrm{OW}}} = 0.06325 + 0.07446$, with $\kappa_{\mathrm{OW}} = 1.3863$) using O'Donnell–Wright.)*

---

<a id="proposition-1a"></a>
### 5.2 Propositions 1a–1b — Refutations of Naive $O(F_{\mathrm{dSAR}})$ and Classical-$V$ Reductions (`PROVED`, Bisio-Free)

**Proposition 1a (`ASB-32`: Exact Tightness via Bipartite Bell-PGM; Refutes $O(F_{\mathrm{dSAR}}(q_A))$).** *For every $d \ge 2$, $q_A \ge 1$, and $s \ge 1$, there exists an explicit parallel black-box circuit ($A^{\otimes q_A} \to B^{\otimes s}$) achieving*
$$
\mathcal{L}(q_A, s, d) \;\ge\; \frac{1}{d}\cdot\frac{\mu}{1 + \mu - 1/d^2} \;>\; \frac{1}{d}\cdot\frac{\mu}{1 + \mu},
\qquad \mu := \frac{s q_A}{d^2}.
\tag{5.3}
$$
*At $(q_A, s) = (1, d^2)$, $\mathcal{L}(1, d^2, d) \ge \frac{1}{2d} = \Theta(1/d)$, matching Theorem 1's $O(\frac{\sqrt{q_A s}}{d^2}) = O(1/d)$ and beating $F_{\mathrm{dSAR}}(1) = \frac{2}{d^2}$ by $\Theta(d)$.*

*Proof.* Prepare $|\Psi_0(U)\rangle := |0\rangle_R \otimes |0\rangle_{B_I(1)\cdots B_I(s)}^{\otimes s} \otimes |U\rangle_{I_1 O_1 \cdots I_{q_A} O_{q_A}}^{\otimes q_A}$ ($q_A$ parallel calls to $U$). For every $t \in [s]$, $\nu_t(U, V_{<t}) = \frac{1}{d}|U\rangle\langle U|^{\otimes q_A}$ (as $|\langle\Phi_d^+|0, 0\rangle|^2 = 1/d$). Define the $s q_A$ bipartite Bell projectors $R_{t,a} := \Pi^{\Phi^+}_{B_O(t), I_a}$ ($t \in [s], a \in [q_A]$) on $\mathcal{H}_{BI} := B_O(1)\cdots B_O(s) I_1\cdots I_{q_A}$ (dimension $D := d^{s + q_A}$, rank $r_0 := D / d^2$). Put $H := \sum_{t,a} R_{t,a}$ and apply the pretty good measurement (PGM) $M_{t,a} := H^{-1/2} R_{t,a} H^{-1/2}$ (Moore–Penrose pseudoinverse), outputting port $O_a$ on outcome $(t, a)$ (and $I_F/d$ on $M_0 := I - \sum_{t,a} M_{t,a}$).

On $\Pi^{\Phi^+}_{A'_O B_O(t)}\otimes \frac{I}{d^{s-1}}\otimes |U\rangle\langle U|^{\otimes q_A}$, outcome $(t, a)$ teleports $A'_O$ through $R_{t,a}$ into $O_a$ with exact overlap $\frac{1}{D}\operatorname{Tr}(M_{t,a} R_{t,a})$, giving $\mathcal{L} \ge \frac{1}{d} p_{\mathrm{hit}}$ with $p_{\mathrm{hit}} := \frac{1}{D}\sum_{t,a}\operatorname{Tr}(R_{t,a} H^{-1/2} R_{t,a} H^{-1/2})$. Applying Cauchy–Schwarz inside each $R_{t,a}$ ($\|R_{t,a} H^{-1/2} R_{t,a}\|_F^2 \ge (\operatorname{Tr}(R_{t,a} H^{-1/2}))^2 / r_0$), summing over $(t, a)$ via Cauchy–Schwarz, and applying Hölder ($\mathbb{E}[H] \le (\mathbb{E}[H^{1/2}])^{2/3}(\mathbb{E}[H^2])^{1/3}$ for $\mathbb{E}[\cdot] := D^{-1}\operatorname{Tr}[\cdot]$):
$$
p_{\mathrm{hit}} \;\ge\; \frac{1}{s q_A r_0 D}\big(\operatorname{Tr}(H^{1/2})\big)^2 \;=\; \frac{(\mathbb{E}[H^{1/2}])^2}{\mathbb{E}[H]} \;\ge\; \frac{(\mathbb{E}[H])^2}{\mathbb{E}[H^2]}.
$$
For $(t, a) \ne (t', a')$, either edges are disjoint ($\operatorname{Tr}(R_{t,a} R_{t',a'})/D = d^{-4}$) or share one wire ($\operatorname{Tr}_v(\Pi^{\Phi^+}_{uv}\Pi^{\Phi^+}_{vw}) = \frac{1}{d}\Pi^{\Phi^+}_{uw}$, trace $d^{-4}$). Hence $\mathbb{E}[H] = \mu$ and $\mathbb{E}[H^2] = \mu + s q_A(s q_A - 1)d^{-4} = \mu(1 + \mu - d^{-2})$, yielding (5.3). $\square$

<a id="proposition-1b"></a>
**Proposition 1b (`ASB-32`: Refutation of Classical-$V$ Reduction via Subspace-PBT).** *Let $d \ge 2$ and $q_A, s \ge 1$. Suppose a protocol makes $q_A$ parallel calls to $U \sim \mathrm{Haar}(SU(d))$ (offline, before seeing $V_1, \dots, V_s$ or the untouched reference $R$ entangled in $|\Phi_d^+\rangle_{RX}$), then receives full **classical descriptions** of $V_1, \dots, V_s \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$, and applies a $\mathbf{V}$-dependent CPTP map $\mathcal{D}_{\mathbf{V}} : X O_1 \cdots O_{q_A} \to F$. Then the explicit rank-1 projector PGM achieves*
$$
\mathbb{E}_{U, V_1, \dots, V_s}\!\left[\sum_{t=1}^s \langle U V_t | \rho_{RF}(U, \mathbf{V}) | U V_t \rangle\right]
\;\ge\; \frac{\mu}{1 + \mu - 1/d^2} \;>\; \frac{\mu}{1 + \mu},
\qquad \mu := \frac{q_A s}{d^2}.
\tag{5.4}
$$
*At $q_A = s = d$, the sum already exceeds $\frac{1}{2}$ (refuting any $O((q_A + s)/d^2)$ classical-$V$ bound and showing black-box post-query access to $V$ is essential).*

*Proof.* Store $|U\rangle_{I_1 O_1\cdots I_{q_A} O_{q_A}}^{\otimes q_A}$ offline. Given $\mathbf{V}$ and $X$, set $R_{a,t} := |V_t^*\rangle\langle V_t^*|_{X I_a}$ ($a \in [q_A], t \in [s]$) on $X I_1\cdots I_{q_A}$ ($D_{XI} := d^{q_A + 1}$, rank $r_0 = d^{q_A - 1}$), $H := \sum_{a,t} R_{a,t}$, and measure the PGM $M_{a,t} := H^{-1/2} R_{a,t} H^{-1/2}$, outputting port $O_a$ on outcome $(a, t)$ (and $I_F/d$ on $M_0$). Because $\langle V_t^*|_{X I_a}(|\Phi_d^+\rangle_{RX}|U\rangle_{I_a O_a}) = \frac{1}{d}|U V_t\rangle_{R O_a}$, dropping off-diagonal terms $(t' \ne t)$ and repeating Proposition 1a's Cauchy–Schwarz + Hölder chain gives $\sum_t \langle UV_t|\rho_{RF}|UV_t\rangle \ge \mu^2 / \mathbb{E}[H^2]$ for every fixed $\mathbf{V}$. Now compute $\mathbb{E}_{\mathbf{V}}[\mathbb{E}[H^2]]$:
- $(a, t) = (b, t')$: $\frac{1}{d^2}$ ($q_A s$ terms);
- $a \ne b$ (any $t, t'$): since $\operatorname{Tr}_{I_a}(|V_t^*\rangle\langle V_t^*|) = I_X / d$, $\operatorname{Tr}(R_{a,t} R_{b,t'})/D_{XI} = d^{-4}$ identically ($q_A(q_A - 1) s^2$ terms);
- $a = b, t \ne t'$: $\frac{1}{d^2}\mathbb{E}_{\mathbf{V}}|\langle V_t|V_{t'}\rangle|^2 = d^{-4}$ ($q_A s(s - 1)$ terms).

Hence $\mathbb{E}_{\mathbf{V}}[\mathbb{E}[H^2]] = \mu + \mu^2 - \mu/d^2$. Applying Jensen's inequality to the convex function $x \mapsto 1/x$ ($x > 0$) yields (5.4). $\square$

---

<a id="theorem-2"></a>
### 5.3 Theorem 2 — Decoupling $q_A$, Full $\alpha \in [0, \frac{3}{2}) \implies \beta = 2$ Collapse, and $\delta^4 \to \delta^3$ (`PROVED`, uses Bisio et al.)

**Theorem 2 (`ASB-32`: Sharpened Fixed 2-Switch, Depth-2 Parallel, and Adaptive $L \le 2$).** *Let $d \ge 4$, $q_1, q_2, q_A \ge 1$, $q_B := q_1 + q_2 \ge 2$, and $4 q_B \le r_B \le d^2$. Under the exact setup of [`06`](06-depth-parallel-and-dPBT-tightness.md#theorem-4-2) Theorem 4.2 ($A = \mathrm{Ad}_U$, $B = \frac{1}{r_B}\sum_{j=1}^{r_B}\mathrm{Ad}_{V_j}$, arbitrary normalized initial state $\tau_{RCTM_0}$ leaving $R$ untouched, witness $\Theta = S S^\dagger / \max(1, \|G_V\|_\infty)$), any adaptive $B^{q_1} \to A^{q_A} \to B^{q_2}$ circuit obeys (using Bisio et al. 2010):*
$$
\mathbb{E}_{U, V}\operatorname{Tr}\!\big(\Theta\,\rho(U, V)\big)
\;\le\; \frac{1}{2} + \frac{\mu_V}{2} + \frac{r_B}{2 d^2} + \eta_{\mathrm{high}} + \sqrt{1 + \mu_V}\!\left(\sqrt{\Sigma_{\mathrm{pre}}} + \sqrt{\Sigma_{\mathrm{post\text{-}sing}}^{\mathrm{new}}}\right) + \sqrt{\Sigma_{\mathrm{mult}}^{(11)}\,\Sigma_{\mathrm{mult}}^{(00)}},
\tag{5.5}
$$
*where $\Sigma_{\mathrm{pre}} := \frac{2 q_1}{d^2}$,*
$$
\Sigma_{\mathrm{post\text{-}sing}}^{\mathrm{new}} := \frac{q_2}{d^2 - 1} + \frac{2(q_A + 1)}{d^2} + 2\sqrt{\frac{q_A + 1}{d^2}\cdot\frac{q_2 - 1}{d^2}\,\kappa(q_2, d)},
\tag{5.6}
$$
$$
\Sigma_{\mathrm{mult}}^{(11)} := \frac{6 q_2}{r_B}\!\left(1 + \frac{q_1 - 1}{d}\right) + \frac{16(q_B - 1)}{3 r_B}\!\left(1 + \frac{q_2 - 1}{d}\right) + \frac{816\,q_B^2}{r_B d^2},
\tag{5.7}
$$
$$
\Sigma_{\mathrm{mult}}^{(00)} := \frac{9 q_1 q_2}{2 r_B d^2} + \frac{16(q_B - 1)}{3 r_B}\!\left(1 + \frac{q_2 - 1}{d}\right) + \frac{816\,q_B^2}{r_B d^2}.
\tag{5.8}
$$
*Consequently, there exist absolute constants $c_2 \in (0, \frac{1}{32}]$ and $c_*, c' > 0$ (log-free) such that for **every** $d \ge 2$ and **every** $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$):*
1. **(Fixed adaptive 2-switch $B^{q_1}\!\to\!A^{q_A}\!\to\!B^{q_2}$, any $q_1, q_2, q_A \ge 0$):** Any circuit achieving average trace distance $\le \varepsilon$ on $|+\rangle_C|\Phi_d^+\rangle_{RT}$ over $r_B \in \{1,\, \max(1, \lfloor c_2 \delta^2 d^2 \rfloor)\}$ (only $r_B = 1$ is needed when $c_2 \delta^2 d^2 < 1$) satisfies
   $$
   \delta\, q_A + (q_1 + q_2)\!\left(1 + \frac{\max(q_2 - 1, 0)}{d}\right) \;\ge\; c_*\,\delta^3 d^2.
   \tag{5.9}
   $$
   In particular:
   - *Total queries:* $q_1 + q_2 + q_A \ge \frac{1}{2}\min\!\big\{c_*\,\delta^3 d^2,\; \sqrt{c_*}\,\delta^{3/2} d^{3/2}\big\}$.
   - *Complete $q_A$ decoupling:* Whenever $q_1 + q_2 < \frac{1}{2}\min\!\big\{c_*\,\delta^3 d^2,\; \sqrt{c_*}\,\delta^{3/2} d^{3/2}\big\}$, we have **$q_A \ge \frac{c_*}{4}\,\delta^2 d^2$** *(since $q_B < \frac{1}{2} c_*\delta^3 d^2$ and $q_B \frac{\max(q_2-1,0)}{d} \le \frac{q_B^2}{d} < \frac{1}{4} c_*\delta^3 d^2$, summing to $< \frac{3}{4} c_*\delta^3 d^2$ and leaving $\delta q_A > \frac{c_*}{4}\delta^3 d^2$).*
   - *Whenever $q_2 \le d$:* $q_1 + q_2 + \delta q_A \ge \frac{c_*}{2}\delta^3 d^2$.
2. **(Depth-2 parallel $(A^{\otimes a_1}\otimes B^{\otimes b_1}) \to (A^{\otimes a_2}\otimes B^{\otimes b_2})$):** Rewriting as **both** $B^{\otimes b_1}\!\to\!A^{a_1+a_2}\!\to\!B^{\otimes b_2}$ and $A^{\otimes a_1}\!\to\!B^{b_1+b_2}\!\to\!A^{\otimes a_2}$ yields the **full $\alpha \in [0, \frac{3}{2}) \implies \beta = 2$ collapse**: if $\min(q_A, q_B) < \frac{1}{2}\min\!\big\{c_*\,\delta^3 d^2,\; \sqrt{c_*}\,\delta^{3/2} d^{3/2}\big\}$, then **$\max(q_A, q_B) \ge \frac{c_*}{4}\,\delta^2 d^2$** (log-free).
3. **(Adaptive $L \le 2$ `QC-CC`, $\varepsilon \in [0, \frac{1}{4})$, $\delta' := \frac{1}{4} - \varepsilon$):** Conditioning on the first oracle call (`06` Corollary 4.4; one of `BAB`/`ABA` occurs with probability $p \ge \frac{1}{2}$),
   $$
   q_A + q_B \;\ge\; c'\,\min\!\big\{\delta'^3 d^2,\; \delta'^{3/2} d^{3/2}\big\} \qquad (\text{log-free}).
   \tag{5.10}
   $$
   *(Because $p \ge \frac{1}{2}$ holds for only one of `BAB`/`ABA`, the $\alpha < \frac{3}{2} \implies \beta = 2$ collapse applies to depth-2 parallel; for adaptive $L \le 2$, Theorem 5 still gives $\beta = 2 - \alpha$ up to $\ln(2d)$.)*

*Proof.* Follow `06` Theorem 4.2's partition $\mathcal{J}_1 \sqcup \mathcal{J}_2 \sqcup \mathcal{J}_3 \sqcup \mathcal{J}_4 = [r_B]$ on $\mathcal{G}_{\mathrm{mult}} = \{\forall j, n_j \le \lfloor d/2\rfloor\}$ with two upgrades:
- **On $\mathcal{J}_3$ (post-only singletons):** Replace `06` Lemma 4.1 by **Theorem 1**, yielding $\Sigma_{\mathrm{post\text{-}sing}}^{\mathrm{new}}$ in (5.6).
- **On $\mathcal{J}_4$ (multi-call intersecting $B^{q_2}$):** Apply **two-sided block-PSD Cauchy–Schwarz**:
  $$
  \left|\mathbb{E}\sum_{j \in \mathcal{J}_4}\langle V_j U|\rho_{01}^{(\mathbf{s}_B)}|U V_j\rangle\right|
  \;\le\; \sqrt{\mathbb{E}\sum_{j \in \mathcal{J}_4}\langle U V_j|\rho_{11}^{(\mathbf{s}_B)}|U V_j\rangle}\,\sqrt{\mathbb{E}\sum_{j \in \mathcal{J}_4}\langle V_j U|\rho_{00}^{(\mathbf{s}_B)}|V_j U\rangle}.
  $$
  The `11`-sum obeys $\Sigma_{\mathrm{mult}}^{(11)}$ from `06` Eq. (4.3). For the `00`-sum, use $|V_j U\rangle_{RF} = (U_R^T \otimes I_F)|V_j\rangle_{RF}$: since $R$ is untouched, put $\tilde\rho_{00} := (U_R^* \otimes I_F)\rho_{00}(U_R^T \otimes I_F)$, so $\langle V_j U|\rho_{00}|V_j U\rangle = \langle V_j|\tilde\rho_{00}|V_j\rangle$. Applying `04` Lemma 3.2 to $V_j$ on $\tilde\rho_{00}$ with singleton target $J = \{I_d\}$ replaces $\beta_b$ by $\beta_b^{(U)} := \langle\Phi_d^+|(U_R^* \otimes I)\omega^{(b)}_{R B_I(b)}(U_R^T \otimes I)|\Phi_d^+\rangle = \langle U|\omega^{(b)}_{R B_I(b)}|U\rangle$:
  - *Pre-block slots ($b \in [q_1]$):* $\omega^{(b)}$ occurs strictly before $A^{q_A}$ and is independent of $U$, so $\mathbb{E}_U[\beta_b^{(U)}] = \operatorname{Tr}(\frac{I_{d^2}}{d^2}\omega^{(b)}) = \frac{1}{d^2}$ identically (without needing $\tau_R = I_R/d$!). Multiplying by $2\,\mathbb{E}[n_{j_b}\mathbf{1}[n_{j_b}^{\mathrm{post}} \ge 1]\mid \mathbf{s}_{\mathrm{pre}, <b}] \le \frac{9 q_2}{2 r_B}$ and summing over $b \in [q_1]$ gives $\frac{9 q_1 q_2}{2 r_B d^2}$.
  - *Post-block slots ($b \in [q_2]$):* For fixed $U$, the projectors $(U_R^T\otimes I)\Pi^{\Phi^+}_{R B_I(b)}(U_R^*\otimes I)$ are unitarily equivalent to $\Pi^{\Phi^+}_{R B_I(b)}$ (same pairwise overlap $1/d$), so `04` Lemma 3.3 bootstrapping gives $\le \frac{16(q_B - 1)}{3 r_B}(1 + \frac{q_2 - 1}{d})$.
  - *Never-hit sum:* Identical $\le \frac{816\,q_B^2}{r_B d^2}$ (since $4 q_B \le r_B$). This proves (5.8) and (5.5).

**Deduction of (5.9):** Pick $c_2 \in (0, \frac{1}{32}]$ with $\frac{3}{2} C_{\mathrm{Gram}}(\sqrt{c_2} + c_2) \le \frac{1}{3}$ (so $\frac{3}{2}\mu_V \le \frac{\delta}{3}$, $1 + \mu_V \le \frac{10}{9}$), and put $c_* := \min(c_2/400, 10^{-5})$. For boundary cases on probe $|+\rangle_C|\Phi_d^+\rangle_{RT}$: if $q_A = 0$ or $q_B = 0$, $\operatorname{err} \ge \frac{1}{2}$ (contradicting $\varepsilon < \frac{1}{2}$); if $q_2 = 0$ (resp. $q_1 = 0$), **[`06`](06-depth-parallel-and-dPBT-tightness.md#theorem-3-4) Theorem 3.4(2)** on $r_B = 1$ yields $q_1 + 1 \ge \delta^2 d^2$ (resp. $q_A + 1 \ge \delta^2 d^2$), easily implying (5.9). If $d \le 3$ or $c_2 \delta^2 d^2 < 2$, then $c_*\delta^3 d^2 < 1 \le q_1 + q_2$ trivially. Otherwise $d \ge 4$, $q_1, q_2, q_A \ge 1$, and $r_B := \lfloor c_2 \delta^2 d^2 \rfloor \ge \frac{1}{2} c_2 \delta^2 d^2$. Suppose for contradiction the LHS of (5.9) is $< c_*\delta^3 d^2$. Then $q_B / r_B < \frac{2 c_*}{c_2}\delta \le \frac{1}{400} < \frac{1}{4}$, $q_A + 1 \le 2 q_A < 2 c_*\delta^2 d^2$, $q_2 < \frac{1}{2} c_*\delta^2 d^2 \le d^2$ (so $\kappa(q_2, d) < 25$), and $q_2\frac{q_1 - 1}{d} \le 2 q_B(1 + \frac{q_2 - 1}{d})$. Evaluating (5.5) gives $\eta_{\mathrm{high}} \le 1.02 \times 10^{-9}\,\delta$ and total loss $\le 0.4054\,\delta < \delta$ (against $\mathbb{E}\operatorname{Tr}(\Theta\rho_{\mathrm{sw}}) \ge 1 - \mu_V$), contradicting average trace distance $\le \frac{1}{2} - \delta$. Claims (2) and (3) follow immediately by applying (5.9) to the dual rewriting and to `06` Corollary 4.4's first-call conditioning (with $\delta'$ replacing $\delta$). $\square$

---

<a id="theorem-2b"></a>
### 5.4 Lemma 4.1 & Theorem 2b — Breaking $d^{3/2}$ to $\Omega(\min\{\delta^3 d^2, \delta^{5/3} d^{5/3}\})$ (`PROVED`, uses Bisio et al.)

When the trailing block $B^{\otimes b_2}$ is **strictly parallel** (while the leading block $B^{b_1}$ and middle block $A^{q_A}$ may both be **arbitrary adaptive**!), we eliminate post-only pairs `(0, 2)` via the exact 2-copy parallel Schur–Weyl twirl, 1-to-2 Werner cloners, Lemma A, and Lemma B(4).

<a id="lemma-4-1"></a>
**Lemma 4.1 (2-Copy Parallel Schur–Weyl Identities; `PROVED`, Bisio-Free).** *For $d \ge 2$, define $W_1, W_2 : \mathbb{C}^d \to R \otimes B_1 \otimes B_2$ by $W_1|x\rangle := |\Phi_d^+\rangle_{R B_1}|x\rangle_{B_2}$ and $W_2|x\rangle := |\Phi_d^+\rangle_{R B_2}|x\rangle_{B_1}$, and set*
$$
W_\pm \;:=\; \frac{W_1 \pm W_2}{\sqrt{2(1 \pm 1/d)}},
\qquad
P_\pm^{\mathrm{in}} \;:=\; W_\pm W_\pm^\dagger,
\qquad
\mathcal{I}_\pm(\rho) \;:=\; \frac{2}{d \pm 1}\, P_\pm(\rho \otimes I_d)P_\pm.
\tag{5.11}
$$
*Then:*
1. *(Orthonormal isometries & exact projectors):* $W_\pm^\dagger W_\pm = I_d$, $W_+^\dagger W_- = 0$, and $P_\sigma^{\mathrm{in}} = \frac{d}{d + \sigma}(I_R \otimes P_\sigma)(\Pi^{\Phi^+}_{R B_1} + \Pi^{\Phi^+}_{R B_2})(I_R \otimes P_\sigma)$ for $\sigma \in \{+1, -1\}$.
2. *(Exact 1-to-2 Werner cloners):* $\mathcal{I}_\pm : \mathcal{L}(\mathbb{C}^d) \to \mathcal{L}(B_1 B_2)$ are CPTP maps with normalized Choi states $J(\mathcal{I}_\pm) = \frac{1}{d} W_\pm W_\pm^\dagger = \frac{1}{d} P_\pm^{\mathrm{in}}$.
3. *(Exact pairwise overlap for disjoint pairs):* For disjoint pairs $(B_1, B_2)$ and $(B_3, B_4)$ sharing $R$, and any $\sigma_1, \sigma_2 \in \{+1, -1\}$,
   $$
   P_{1,\sigma_1}^{\mathrm{in}}\, P_{2,\sigma_2}^{\mathrm{in}}\, P_{1,\sigma_1}^{\mathrm{in}}
   \;\preceq\; \frac{4}{(d + \sigma_1)(d + \sigma_2)}\, P_{1,\sigma_1}^{\mathrm{in}}
   \;\preceq\; \frac{4}{(d - 1)^2}\, P_{1,\sigma_1}^{\mathrm{in}}
   \tag{5.12}
   $$
   *(exact norm equality: $\frac{4}{(d+1)^2}$ for $(+,+)$, $\min(1, \frac{4}{(d-1)^2})$ for $(-,-)$, and $\min(1, \frac{3}{d^2 - 1})$ for $(+,-)$).*
4. *(Exact 2-copy Haar twirl on $P_\sigma$):* For $d \ge 3$, $\sigma \in \{+, -\}$, any pure state $|\psi_\sigma\rangle \in R \otimes \mathrm{im}(P_\sigma) \otimes M$, any trace-non-increasing CP map $\mathcal{E} : B_1 B_2 M \to F$, and any fixed $U \in U(d)$, putting $\nu_\sigma := \operatorname{Tr}_{R B_1 B_2}(P_\sigma^{\mathrm{in}}|\psi_\sigma\rangle\langle\psi_\sigma| P_\sigma^{\mathrm{in}})$,
   $$
   \mathbb{E}_V \langle UV|(\mathrm{id}_R\otimes\mathcal{E})\big((I_R\otimes V^{\otimes 2}\otimes I_M)|\psi_\sigma\rangle\langle\psi_\sigma|(I_R\otimes V^{\dagger\otimes 2}\otimes I_M)\big)|UV\rangle
   \;\le\; \langle U|(\mathrm{id}_{A'_O}\otimes\mathcal{E})\big(J(\mathcal{I}_\sigma)_{A'_O B_1 B_2}\otimes \nu_\sigma\big)|U\rangle + \frac{d_\sigma}{d^2(d_\sigma - 1)}\|\psi_\sigma\|_2^2.
   \tag{5.13}
   $$
5. *(Exact $\frac{1}{2}$-factor Choi contraction):* For any $\boldsymbol{\sigma} \in \{+, -\}^M$ and CPTP $\mathcal{D} : (\mathbb{C}^d)^{\otimes 2M} \to F$ (writing $\tau_{\setminus m} := \bigotimes_{m' \ne m}\frac{P_{\sigma_{m'}}}{d_{\sigma_{m'}}}$),
   $$
   \sum_{m=1}^M \langle\Phi_d^+|(\mathrm{id}_{A'_O}\otimes\mathcal{D})\!\big(J(\mathcal{I}_{\sigma_m})_{A'_O B^{(m)}}\otimes \tau_{\setminus m}\big)|\Phi_d^+\rangle
   \;=\; \frac{1}{2}\operatorname{Tr}\!\big((\tau_{\boldsymbol{\sigma}}\otimes I_F)\,J_{\mathcal{D}}\,H_{\mathrm{out}}\big)
   \;\le\; \frac{1}{2}\,\kappa_{\boldsymbol{\sigma}}(M, d).
   \tag{5.14}
   $$

*Proof.*
- **(1)–(2):** $W_1^\dagger W_1 = W_2^\dagger W_2 = I_d$, $W_1^\dagger W_2 = \frac{1}{d} I_d$, so $W_\pm^\dagger W_\pm = I_d$ and $W_+^\dagger W_- = 0$. Since $\mathrm{SWAP}_{12} W_1 = W_2$, $(I_R\otimes P_\sigma)(\Pi_{R B_1} + \Pi_{R B_2})(I_R\otimes P_\sigma) = \frac{1}{2}(W_1 + \sigma W_2)(W_1 + \sigma W_2)^\dagger = \frac{d + \sigma}{d} W_\sigma W_\sigma^\dagger$. Similarly $(\mathrm{id}_R\otimes\mathcal{I}_\sigma)(\Pi^{\Phi^+}_{R B_1}) = \frac{2}{d+\sigma}(I_R\otimes P_\sigma)W_1 W_1^\dagger(I_R\otimes P_\sigma) = \frac{1}{d} W_\sigma W_\sigma^\dagger$, with $\operatorname{Tr}_{B_1 B_2}(\frac{1}{d} W_\sigma W_\sigma^\dagger) = I_R/d$ by $U(d)$-invariance.
- **(3):** Since $[P_{\sigma_2}^{(34)}, \Pi_{R,3} + \Pi_{R,4}] = 0$, (1) gives $P_{2,\sigma_2}^{\mathrm{in}} \preceq \frac{d}{d+\sigma_2}(\Pi_{R,3} + \Pi_{R,4})$. For $b \in \{3, 4\}$, operator Cauchy–Schwarz $(A+B)^\dagger(A+B) \preceq 2(A^\dagger A + B^\dagger B)$ on $A = \Pi_{R,b}\Pi_{R,1}, B = \Pi_{R,b}\Pi_{R,2}$ yields $(\Pi_{R,1} + \Pi_{R,2})\Pi_{R,b}(\Pi_{R,1} + \Pi_{R,2}) \preceq \frac{2}{d^2}(\Pi_{R,1} + \Pi_{R,2})$. Conjugating by $\frac{d}{d+\sigma_1}(I_R\otimes P_{\sigma_1}^{(12)})$ and summing $b \in \{3, 4\}$ gives (5.12).
- **(4):** Under $V_R^* \otimes V^{\otimes 2}$, $R \otimes \mathrm{im}(P_\sigma)$ splits into two non-isomorphic $SU(d)$-irreps: $\mathrm{im}(W_\sigma) \cong V_{\mathrm{fund}}$ ($\dim d$) and $V_{(\lambda_\sigma; -1)}$ ($\dim d d_\sigma - d$, $\lambda_+ = (2), \lambda_- = (1,1)$). Writing $|\psi_\sigma\rangle = W_\sigma|\phi\rangle + |\psi_{\sigma,\perp}\rangle$, Peter–Weyl orthogonality gives exact first term $\frac{1}{d} W_\sigma W_\sigma^\dagger \otimes \operatorname{Tr}_X(|\phi\rangle\langle\phi|) = J(\mathcal{I}_\sigma)\otimes \nu_\sigma$, while the traceless piece is bounded by $\frac{d_\sigma}{d(d d_\sigma - d)}\|\psi_{\sigma,\perp}\|_2^2$ via Lemma C's Peter–Weyl argument.
- **(5):** By (1)–(2), $J(\mathcal{I}_{\sigma_m}) = \frac{1}{d+\sigma_m}(I_{A'_O}\otimes P_{\sigma_m})(\Pi_{A'_O, b_{m,1}} + \Pi_{A'_O, b_{m,2}})(I_{A'_O}\otimes P_{\sigma_m})$. Using $P_\sigma^T = P_\sigma$, $\frac{1}{d(d+\sigma_m)} = \frac{1}{2 d_{\sigma_m}}$, commuting $P_{\sigma_m}$ past $\Pi_{b_{m,1},F} + \Pi_{b_{m,2},F}$, summing over $m \in [M]$, and invoking **Lemma B(4)** gives (5.14). $\square$

**Theorem 2b (`ASB-32`: Breaking $d^{3/2}$ for Parallel-Trailing 2-Switch & Depth-2 Parallel).** *There exist absolute constants $c_{2b}, c'_{2b} > 0$ (log-free) such that for every $d \ge 2$, $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), and every adaptive circuit of the form **$B^{b_1} \to A^{q_A} \to B^{\otimes b_2}$** (allowing arbitrary **adaptive** leading block $B^{b_1}$ and middle block $A^{q_A}$, with **strictly parallel** trailing block $B^{\otimes b_2}$) achieving average trace distance $\le \varepsilon$ on $|+\rangle_C|\Phi_d^+\rangle_{RT}$ over $(r_A = 1,\; r_B \in \{1, \max(1, \lfloor c_2 \delta^2 d^2 \rfloor)\})$ (using Bisio et al. 2010):*
$$
\max\!\left\{\frac{q_A}{\delta^2 d^2},\;\; \frac{b_1 + b_2}{\delta^3 d^2},\;\; \frac{b_1 b_2}{\delta^3 d^3},\;\; \frac{b_2^3}{\delta^5 d^5}\right\} \;\ge\; c_{2b}.
\tag{5.15}
$$
*In particular:*
- *Whenever $b_1 \le c'_{2b}\,\delta^{4/3} d^{4/3}$, **$q_A + b_1 + b_2 = \Omega\!\big(\min\{\delta^3 d^2,\; \delta^{5/3} d^{5/3}\}\big)$**; and whenever **$b_1 \le c'_{2b}\,\min\{\delta^3 d^2,\; \delta^{4/3} d^{4/3}\}$**, **$q_A + b_2 = \Omega\!\big(\min\{\delta^3 d^2,\; \delta^{5/3} d^{5/3}\}\big)$**.* *(Note that $b_1 \le d$ implies $b_1 \le c'_{2b}\delta^{4/3} d^{4/3}$ whenever $\delta = \Omega(d^{-1/4})$, including every fixed $\varepsilon < \frac{1}{2}$; keeping the $\min\{\delta^3 d^2, \cdot\}$ guard is essential in the sub-constant regime $\delta \ll d^{-1/4}$.)*
- *For **every Depth-2 parallel circuit** $(A^{\otimes a_1}\otimes B^{\otimes b_1}) \to (A^{\otimes a_2}\otimes B^{\otimes b_2})$, applying Theorem 2 and Theorem 2b to both $(A, B)$ and $(B, A)$ shows that any circuit using $o(d^{5/3})$ queries at fixed $\varepsilon < \frac{1}{2}$ **must satisfy $\min(a_1, b_1, a_2, b_2) = \Omega(d^{4/3})$** (and $\Omega(d^{3/2})$ to attain $O(d^{3/2})$).*

*Proof.* Set $c_{2b} := \min(c_2/2000,\, c_2^2 / 10^5,\, 10^{-6})$ with $c_2 \in (0, \frac{1}{32}]$ from Theorem 2 ($\frac{3}{2}\mu_V \le \frac{\delta}{3}$, $1 + \mu_V \le \frac{10}{9}$). Boundary cases $d \le 3$, $c_2 \delta^2 d^2 < 2$, or $\min(b_1, b_2, q_A) = 0$ follow identically to Theorem 2 (using `06` Thm. 3.4(2)). Assume $d \ge 4$, $b_1, b_2, q_A \ge 1$, $q_B := b_1 + b_2$, $r_B := \lfloor c_2 \delta^2 d^2 \rfloor \ge \frac{1}{2} c_2 \delta^2 d^2$, and suppose the LHS of (5.15) is $< c_{2b}$ (so $q_B / r_B < \frac{2 c_{2b}}{c_2}\delta \le \frac{1}{2000} < \frac{1}{4}$ and $b_2 < c_{2b}\delta^3 d^2 < d^2$, giving $\kappa(b_2, d) < 25$ and $\kappa_{\max} := \max_{M \le b_2/2, \boldsymbol\sigma} \kappa_{\boldsymbol\sigma}(M, d) < 44$). Partition $[r_B]$ on $\mathcal{G}_{\mathrm{mult}}$ into **five** disjoint sets:

1. **Unused** ($n_j = 0$): $\le \frac{r_B}{2 d^2} \le \frac{c_2 \delta^2}{2}$.
2. **Pre-only** ($n_j^{\mathrm{pre}} \ge 1, n_j^{\mathrm{post}} = 0$): $\Sigma_{\mathrm{pre}} \le \frac{2 b_1}{d^2}$ (valid for arbitrary adaptive $B^{b_1}$).
3. **Post-only singleton `(0, 1)`**: **Theorem 1** gives $\Sigma_{(0,1)} \le \frac{b_2}{d^2 - 1} + \frac{2(q_A + 1)}{d^2} + 2\sqrt{\frac{q_A + 1}{d^2}\frac{b_2 - 1}{d^2}\kappa(b_2, d)}$.
4. **Post-only parallel pair `(0, 2)`** ($\mathcal{J}_{(0,2)} := \{j : n_j^{\mathrm{pre}} = 0, n_j^{\mathrm{post}} = 2\}$, size $M \le b_2 / 2$): Fix $\mathbf{s}_B$ and $V_{\mathrm{fix}} := \{V_j : j \notin \mathcal{J}_{(0,2)}\}$. Since $B^{\otimes b_2}$ is **parallel**, absorb all fixed post-block unitaries into the final post-processing map $\mathcal{F} : B_O^{(1)}\cdots B_O^{(M)} M_0 \to F$ acting after $V_{j_1}^{\otimes 2}\otimes\cdots\otimes V_{j_M}^{\otimes 2}$ on the post-$A^{q_A}$ pure state $|\Psi_0(U)\rangle$ (which may come from arbitrary adaptive $B^{b_1} \to A^{q_A}$). For each fixed $m \in [M]$:
   - Decouple the $(+, -)$ input cross term on pair $m$ **alone** (factor of **$2$**, not $2^M$!) via $(P_+^{(m)} + P_-^{(m)})\mathcal{M}_m(P_+^{(m)} + P_-^{(m)}) \preceq 2(P_+^{(m)}\mathcal{M}_m P_+^{(m)} + P_-^{(m)}\mathcal{M}_m P_-^{(m)})$.
   - Apply **Lemma 4.1(4)** to $V_{j_m}$: since $d \ge 4 \implies d_- \ge 6 \implies \frac{d_\sigma}{d_\sigma - 1} \le \frac{6}{5} < \frac{3}{2}$, the traceless remainder contributes $\le 2\cdot\frac{3}{2 d^2} = \frac{3}{d^2}$ per pair, summing to $\le \frac{3 M}{d^2} \le \frac{3 b_2}{2 d^2}$.
   - Take $\mathbb{E}_{V_{\setminus m}}$: each other pair $m' \ne m$ undergoes the exact 2-copy Werner twirl $\mathcal{W}_2(\tau) = \sum_{\sigma_{m'} \in \{+,-\}} \operatorname{Tr}(P_{\sigma_{m'}}^{(m')}\tau)\frac{P_{\sigma_{m'}}}{d_{\sigma_{m'}}}$, automatically decohering into outcomes $\boldsymbol{\sigma} \in \{+, -\}^M$ with exact probabilities $p(\boldsymbol{\sigma} \mid U) := \|(\bigotimes_{m=1}^M P_{\sigma_m}^{(m)})|\Psi_0(U)\rangle\|_2^2$.
   - Conditioned on $\boldsymbol{\sigma}$: if $M \le 1$, no overlap occurs ($R_m = 0$) and the remaining term is directly $\le 2 F_{\mathrm{dSAR}}(q_A) \le 4 F_{\mathrm{dSAR}}(q_A)$. If $M \ge 2$, apply **Lemma A** to $P_{m,\sigma_m}^{\mathrm{in}}$ ($m = 1, \dots, M$) on $|\Psi^{(\boldsymbol{\sigma})}(U)\rangle$:
     - *$F_m$ sum:* Measuring $\{P_\pm^{(m)}\}_{m=1}^M$ to sample $\boldsymbol{\sigma}$ and then running $\{F_m^{(\boldsymbol{\sigma})}\}$ offline (no uncomputation needed since the block is parallel!), then online injecting $\mathcal{I}_{\sigma_m}(\rho_X)$ into $B_O^{(m)}$ and $\tau_{\setminus m}$ into $B_O^{(\setminus m)}$, gives a valid adaptive $q_A \to 1$ dSAR protocol: bound $2 \cdot 2(\Lambda + 1) F_{\mathrm{dSAR}}(q_A) = 4(\Lambda + 1) F_{\mathrm{dSAR}}(q_A)$.
     - *$R_m$ sum:* **Lemma 4.1(3)** gives $P_{m,\sigma_m}^{\mathrm{in}} H_{m-1} P_{m,\sigma_m}^{\mathrm{in}} \preceq \frac{4(M - 1)}{(d - 1)^2} P_{m,\sigma_m}^{\mathrm{in}}$, so $R_m^\dagger R_m \preceq \frac{M - 1}{\Lambda(d - 1)^2} I$; **Lemma 4.1(5)** bounds the channel sum by $\frac{1}{2}\kappa_{\boldsymbol{\sigma}}(M, d) \le \frac{1}{2}\kappa_{\max}$. Total: $\le 2 \cdot 2 \cdot \frac{M - 1}{\Lambda(d - 1)^2}\cdot\frac{\kappa_{\max}}{2} = \frac{2(M - 1)\kappa_{\max}}{\Lambda(d - 1)^2}$.
   - Optimizing over $\Lambda > 0$ (using $2\sqrt{4 F \cdot \frac{2(M-1)\kappa_{\max}}{(d-1)^2}} = 4\sqrt{F\,\frac{2(M-1)\kappa_{\max}}{(d-1)^2}}$ and $M - 1 < b_2 / 2$) yields
     $$
     \Sigma_{(0, 2)}
     \;\le\; \frac{3 b_2}{2 d^2} + 4 F_{\mathrm{dSAR}}(q_A) + \mathbf{8}\sqrt{F_{\mathrm{dSAR}}(q_A)\,\frac{b_2}{2(d - 1)^2}\cdot\frac{\kappa_{\max}}{2}}
     \;=\; \frac{3 b_2}{2 d^2} + 4 F_{\mathrm{dSAR}}(q_A) + 4\sqrt{F_{\mathrm{dSAR}}(q_A)\,\frac{b_2\,\kappa_{\max}}{(d - 1)^2}}.
     \tag{5.16}
     $$
5. **Remaining multi-call:** Split into **crossing** $\mathcal{J}_{\mathrm{cross}} := \{j : n_j^{\mathrm{pre}} \ge 1, n_j^{\mathrm{post}} \ge 1, n_j \le \lfloor d/2\rfloor\}$ and **post-only $\ge 3$** $\mathcal{J}_{(0,\ge 3)} := \{j : n_j^{\mathrm{pre}} = 0, 3 \le n_j^{\mathrm{post}} \le \lfloor d/2\rfloor\}$, applying two-sided `00`/`11` `04` Lemma 3.2 to each:
   - *On $\mathcal{J}_{\mathrm{cross}}$:* Adaptive pre-block slots give $\le \frac{6 b_2}{r_B}(1 + \frac{b_1 - 1}{d})$ on `11` and $\le \frac{9 b_1 b_2}{2 r_B d^2}$ on `00` (exactly as in Theorem 2). Because $B^{\otimes b_2}$ is **parallel**, every post-block weight $\beta_b^{\mathrm{post}}$ depends only on $(\mathbf{s}_{\mathrm{pre}}, U, V)$ and is **independent of $\mathbf{s}_{\mathrm{post}}$**, with deterministic sum $\sum_{b=1}^{b_2}\beta_b^{\mathrm{post}} \le 1 + \frac{b_2 - 1}{d}$. Since $\mathbb{E}[n_{j'_b}\mathbf{1}[n_{j'_b}^{\mathrm{pre}} \ge 1] \mid \mathbf{s}_{\mathrm{pre}}] \le \frac{b_1}{r_B}(2 + \frac{b_2 - 1}{r_B}) \le \frac{9 b_1}{4 r_B}$, post-block slots contribute $\le \frac{9 b_1}{2 r_B}(1 + \frac{b_2 - 1}{d})$ on **both** `11` and `00`, plus never-hit $\le \frac{816\,q_B^2}{r_B d^2}$, so $\sqrt{\Sigma_{\mathrm{cross}}^{(11)}\Sigma_{\mathrm{cross}}^{(00)}} \le \sqrt{21 \cdot 9}\cdot\frac{2 c_{2b}}{c_2}\delta + O(c_{2b}^2 \delta^4 / c_2)$.
   - *On $\mathcal{J}_{(0, \ge 3)}$:* Only post-block slots appear. Using $m\mathbf{1}[m \ge 3] \le 3\binom{m-1}{2}$ ($\forall m \ge 1$), $\mathbb{E}[n_{j'_b}\mathbf{1}[n_{j'_b} \ge 3]] \le \frac{3(b_2 - 1)(b_2 - 2)}{2 r_B^2}$, multiplying $2\sum_{b=1}^{b_2}\beta_b^{\mathrm{post}} \le 2(1 + \frac{b_2 - 1}{d})$. The $m \ge 3$ never-hit sum obeys $\sum_{m=3}^{\lfloor d/2\rfloor} \frac{2 m^3 2^m m!}{d^2} r_B \binom{b_2}{m} r_B^{-m} \le \frac{C_3 b_2^3}{r_B^2 d^2}$ with exact constant $C_3 := 2 \cdot 64 \sum_{m=3}^\infty m^3 2^{-m} = 128 \cdot 23.5 = 3008$ (for $b_2 / r_B \le 1/4$). Thus $\Sigma_{(0,\ge 3)} \le \frac{3 b_2^2}{r_B^2}(1 + \frac{b_2 - 1}{d}) + \frac{3008\,b_2^3}{r_B^2 d^2}$ on both `11` and `00`.

With the corrected factor-$8$ coefficient in (5.16), evaluating every term at the worst case $d = 4$, $\delta = \frac{1}{2}$, $c_2 \le \frac{1}{32}$, $c_{2b} = \min(c_2/2000, c_2^2/10^5, 10^{-6})$ gives total loss (divided by $\delta$) at most
$$
\frac{1}{3} + \frac{c_2}{4} + 1.02\times 10^{-9} + \sqrt{\frac{10}{9}}\!\left(\sqrt{10^{-6}} + \sqrt{14.667\times 10^{-6}} + \sqrt{44.128\times 10^{-6}}\right) + 0.013748 + 0.030202
\;\le\; \mathbf{0.39719} \;<\; 1
$$
(i.e. total loss $\le \mathbf{0.39719\,\delta < \delta}$ for **all** $d \ge 4$ and $\delta \in (0, \frac{1}{2}]$), contradicting average trace distance $\le \frac{1}{2} - \delta$. $\square$

*Remark (Sole remaining bottleneck for symmetric Depth-2 $\Omega(d^2)$ — `OPEN`):*
- On $a_1 \sim b_1 \sim a_2 \sim b_2 \sim d^{3/2}$ ($r_B = \Theta(d^2)$), every single class except **Type `(1, 1)` crossing pairs** ($n_j^{\mathrm{pre}} = 1, n_j^{\mathrm{post}} = 1$, expected count $\sim b_1 b_2 / r_B \sim d$) is already controlled past $d^{3/2}$ by Theorems 1, 2, and 2b. (In contrast to a parallel `(0, 2)` pair, replacing a non-Bell pre-input $|0\rangle$ with $|\Phi_d^+\rangle$ in a sequential `(1, 1)` pair $B_1 \xrightarrow{G(U)} B_2$ creates an antisymmetric component detectable by a SWAP test if $G$ routes $B_O^{\mathrm{pre}}$ to $B_I^{\mathrm{post}}$.)
- Replacing the 2-copy Werner twirl on `(0, 2)` by the $k$-copy parallel Schur–Weyl twirl on `(0, m)` ($m \le k$) heuristically pushes `(0, >= k+1)` to $b_2^{k+1}/(r_B^k d) \sim b_2^{k+1}/d^{2k+1}$, toward $b_2 = \Omega_k(d^{2 - 1/(k+1)})$ when $b_1 = O(d)$.
- Stitching Theorem 2 with [`08-zero-cutoff-joint-and-resolvent-bounds.md`](08-zero-cutoff-joint-and-resolvent-bounds.md) Theorem B gives $\Omega(\max\{\delta^{3/2} d^{3/2},\, \min(\varepsilon^{-1/2}, d\,\varepsilon^{-1/4})\})$ for Depth-2 parallel (switching at $\varepsilon = d^{-2}$ to $d\,\varepsilon^{-1/4}$ at $\varepsilon = d^{-4}$); proving a joint product boost $\Omega(d^{3/2}\varepsilon^{-c})$ remains open.

---

<a id="6-sharp-l3-cliff-and-depth-3-bounds"></a>
## 6. Sharp $L = 3$ Flagged Cliff, Trailing/Leading Widths, and Depth-3 Separation (**ASB-33**)

<a id="proposition-3a"></a>
### 6.1 Proposition 3a — Dual Rewriting of Depth-$k$ Parallel Circuits (`PROVED`, Bisio-Free)

**Proposition 3a (`ASB-33`: Depth-$k \hookrightarrow$ Fixed $L \le k$).** *Every depth-$k$ parallel circuit $(A^{\otimes a_1}\otimes B^{\otimes b_1}) \to (A^{\otimes a_2}\otimes B^{\otimes b_2}) \to \cdots \to (A^{\otimes a_k}\otimes B^{\otimes b_k})$ admits **two** exact causal rewritings as fixed-schedule alternation circuits with at most $L \le k$ switches:*
$$
B^{\otimes b_1} \to A^{a_1 + a_2} \to B^{b_2 + b_3} \to A^{a_3 + a_4} \to \cdots,
\qquad\text{and}\qquad
A^{\otimes a_1} \to B^{b_1 + b_2} \to A^{a_2 + a_3} \to B^{b_3 + b_4} \to \cdots.
$$
*For $k = 3$, these are fixed $L = 3$ schedules $B^{\otimes b_1} \to A^{a_1+a_2} \to B^{b_2+b_3} \to A^{\otimes a_3}$ and $A^{\otimes a_1} \to B^{b_1+b_2} \to A^{a_2+a_3} \to B^{\otimes b_3}$. Consequently:*
- *If $\min(a_1, b_1, a_3, b_3) = 0$, the circuit collapses to fixed $L = 2$ and immediately obeys **Theorem 2** ($\Omega(\min\{\delta^3 d^2, \delta^{3/2} d^{3/2}\})$).*
- *If **$\min(a_1, b_1) = 0$**, the circuit **also** obeys **Theorem 2b** ($\Omega(\min\{\delta^3 d^2, \delta^{5/3} d^{5/3}\})$ under its leading-width guard), because $b_1 = 0$ yields $A^{a_1+a_2} \to B^{b_2+b_3} \to A^{\otimes a_3}$ and $a_1 = 0$ yields $B^{b_1+b_2} \to A^{a_2+a_3} \to B^{\otimes b_3}$, both having an adaptive leading block and a **strictly parallel** trailing block.* *(By contrast, when $a_3 = 0$ or $b_3 = 0$, the trailing block $B^{b_2+b_3}$ or $A^{a_2+a_3}$ is depth-2 adaptive rather than strictly parallel, so Theorem 2b does **not** directly apply.)*

*Proof.* Inside each parallel layer $A^{\otimes a_\ell}\otimes B^{\otimes b_\ell}$, the $A$-gates and $B$-gates act on disjoint wires and commute. Ordering odd layers as $B_\ell \to A_\ell$ and even layers as $A_\ell \to B_\ell$ merges adjacent pairs $(A_{2j-1}, A_{2j})$ and $(B_{2j}, B_{2j+1})$ into single adaptive blocks ($k + 1$ blocks, $L = k$ switches); ordering odd layers as $A_\ell \to B_\ell$ and even layers as $B_\ell \to A_\ell$ gives the dual rewriting. $\square$

---

<a id="proposition-3b"></a>
### 6.2 Proposition 3b — Unknown-Rank Fixed-$L = 3$ & Depth-4 Flagged Simulators (`PROVED`, Bisio-Free)

On fixed $L = 3$, setting $r_A = 1$ ($A = \mathrm{Ad}_U$) is solved exactly in **3 queries** via $C_{u3}$ ($A \to B \to A$), so any $L = 3$ hard ensemble must have $r_A, r_B \ge 2$. More sharply, any coin-history-conditioned proof using independent Haar mixtures with $r_A r_B \le d^2$ hits an **exact $\Theta(d)$ ceiling at $L = 3$**, even when $(r_A, r_B)$ are **unknown** to the simulator:

**Proposition 3b (`ASB-33`: Unknown-Rank Flagged Simulators at $L = 3$ and Depth 4).** *For every $d \ge 2$ and $\varepsilon \in (0, \frac{1}{2})$, consider the post-call flagged-oracle model of `04` Proposition 7.1, where calling $\tilde A$ draws $i \sim \mathrm{Unif}([r_A])$, applies $U_i$, and outputs the classical flag $i$ (similarly $\tilde B$ with $j \sim \mathrm{Unif}([r_B])$). Set*
$$
m \;:=\; \max\!\big(8 d,\; \lceil 16\ln(1/\varepsilon)\rceil\big),
\qquad
q \;:=\; \left\lceil \frac{2 d}{\varepsilon^2} \right\rceil.
\tag{6.1}
$$
*With **no prior knowledge of $(r_A, r_B)$**, there exist explicit circuits achieving*
$$
\frac{1}{2}\big\|Q_{\mathrm{est}}[\tilde A, \tilde B] - \mathcal{S}_d[A, B]\big\|_\diamond \;\le\; \varepsilon
\tag{6.2}
$$
*for **every** pair of integers $(r_A, r_B)$ obeying $r_A r_B \le d^2$ and **every** choice of unitaries $\{U_i\}_{i=1}^{r_A}, \{V_j\}_{j=1}^{r_B} \subset U(d)$:*
1. *(Fixed-$L = 3$, parallel depth 5):* Schedule $\tilde A^{m + q} \to \tilde B^q \to \tilde A^q \to \tilde B^q$ (parallel layers $\tilde A^{\otimes m} \to \tilde A^{\otimes q} \to \tilde B^{\otimes q} \to \tilde A^{\otimes q} \to \tilde B^{\otimes q}$, **depth 5**), making **$(m + 2q,\; 2q)$** calls to $(\tilde A, \tilde B)$.
2. *(Simultaneous parallel depth 4 **and** fixed $L = 3$):* Overlaid 4-layer parallel circuit
   $$
   \tilde A^{\otimes m} \;\to\; \big(\tilde A^{\otimes q} \otimes \tilde B^{\otimes q}\big) \;\to\; \big(\tilde A \otimes \tilde B\big) \;\to\; \big(\tilde A^{\otimes q} \otimes \tilde B^{\otimes q}\big),
   \tag{6.3}
   $$
   making **$(m + 2q + 1,\; 2q + 1)$** calls to $(\tilde A, \tilde B)$ (still $Q_{\mathrm{tot}} = O(d/\varepsilon^2)$), which by disjoint-wire commutation (Proposition 3a: order Layer 2 as $A \to B$, Layer 3 as $B \to A$, Layer 4 as $A \to B$) simultaneously rewrites as the fixed-$L = 3$ schedule $\tilde A^{m + q} \to \tilde B^{q + 1} \to \tilde A^{q + 1} \to \tilde B^q$.

*Proof.* In both circuits, execute the same two-stage algorithm:
1. **Rank-threshold estimator (on Layer 1, $\tilde A^{\otimes m}$):** Make $m$ parallel dummy calls to $\tilde A$ on $|0\rangle$, record the classical flags $i_1, \dots, i_m$, and compute the number of distinct flags observed, $D_A := |\{i_1, \dots, i_m\}|$.
2. **Routing:**
   - If $D_A \le 2d$: execute `04` Proposition 7.1's flagged simulator $\mathcal{Q}_{\mathrm{flag}}^{(A, B)}(q)$ inside $\tilde A^{\otimes q} \to \tilde B^{\otimes 1} \to \tilde A^{\otimes q}$ (in (1), using the first $\tilde A^q$, one slot of the first $\tilde B^q$, and the second $\tilde A^q$; in (2), using $\tilde A^{\otimes q}$ in Layer 2, $\tilde B$ in Layer 3, and $\tilde A^{\otimes q}$ in Layer 4), feeding discarded dummy states into all unused slots.
   - If $D_A > 2d$: execute the swapped flagged simulator $\mathcal{Q}_{\mathrm{flag}}^{(B, A)}(q)$ inside $\tilde B^{\otimes q} \to \tilde A^{\otimes 1} \to \tilde B^{\otimes q}$ (in (1), using the first $\tilde B^q$, one slot of the second $\tilde A^q$, and the second $\tilde B^q$; in (2), using $\tilde B^{\otimes q}$ in Layer 2, $\tilde A$ in Layer 3, and $\tilde B^{\otimes q}$ in Layer 4), discarding all unused slots.

By `04` Proposition 7.1, $\mathcal{Q}_{\mathrm{flag}}^{(A, B)}(q)$ has worst-case half-diamond error $\le \min\!\big(\frac{1}{2},\, \sqrt{\frac{r_A - 1}{8 q}}\big)$ uniformly for all $r_A \ge 1$. Consider two exhaustive cases:
- **Case 1 ($r_A \le 4d$):** If $D_A \le 2d$, the error is $\le \sqrt{\frac{4d - 1}{8(2d/\varepsilon^2)}} < \frac{\varepsilon}{2}$. If $D_A > 2d$, deterministically $r_A \ge D_A > 2d$, so $r_B \le d^2 / r_A < d/2$, giving error $\le \sqrt{\frac{d/2}{16 d/\varepsilon^2}} = \frac{\varepsilon}{4\sqrt{2}} < \frac{\varepsilon}{2}$. Total error $< \frac{\varepsilon}{2} < \varepsilon$.
- **Case 2 ($r_A > 4d$):** While fewer than $2d + 1$ distinct flags have appeared, the next uniform draw reveals a new flag with probability $\ge \frac{r_A - 2d}{r_A} > \frac{1}{2}$. Hence $D_A$ stochastically dominates $\min(2d + 1, Z)$ with $Z \sim \mathrm{Bin}(m, \frac{1}{2})$, mean $\mu := \frac{m}{2} \ge 4d$. By the multiplicative Chernoff bound ($2d \le \mu/2$),
  $$
  \Pr[D_A \le 2d] \;\le\; \Pr\!\big[Z \le \tfrac{1}{2}\mu\big] \;\le\; e^{-\mu/8} \;=\; e^{-m/16} \;\le\; \varepsilon.
  $$
  On $D_A \le 2d$ (prob $\le \varepsilon$), the error is $\le \frac{1}{2}$; on $D_A > 2d$ (prob $\ge 1 - \varepsilon$), $r_B \le d^2 / r_A < d/4$, giving error $\le \sqrt{\frac{d/4}{16 d/\varepsilon^2}} = \frac{\varepsilon}{8}$. Total half-diamond error $\le \frac{\varepsilon}{2} + (1 - \varepsilon)\frac{\varepsilon}{8} < \varepsilon$. $\square$

*(Sharp flagged cliff: over coin-history-conditioned independent Haar mixtures with $r_A r_B \le d^2$, the optimal query complexity drops from $L = 1: \Theta(d^2/\sqrt{\varepsilon})$ and $L = 2: \Omega(d^{3/2})$ [$\Omega(d^2)$ asymmetric] to **$L = 3: \Theta(d)$**, matching Theorem 4's $\Omega(\delta^2 d)$!)*

---

<a id="theorem-3c"></a>
### 6.3 Theorem 3c — Fixed $L = 3$ Trailing-Width Lower Bound (`PROVED`, uses Bisio et al.)

**Theorem 3c (`ASB-33`: Fixed $L = 3$ Trailing-Width Lower Bound).** *There exist absolute constants $c_{3c} > 0$ and $K_3 := 1000$ such that for every $d \ge 2$, every $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), and every adaptive fixed-schedule $L = 3$ circuit $B^{b_1} \to A^{a_1} \to B^{b_2} \to A^{a_2}$ ($b_1, a_1, b_2 \ge 0$, $a_2 \ge 1$) with $\operatorname{err}(Q; d) \le \varepsilon$ (using Bisio et al. 2010):*
$$
\max\!\left\{\frac{a_1}{\delta^2 d^2},\;\; \frac{a_2(b_1 + b_2)}{\delta^6 d^2}\!\left(1 + \frac{b_2}{d}\right),\;\; \frac{a_2 b_2\,\ell(a_2, d, \delta)}{\delta^4 d^2}\right\} \;\ge\; c_{3c},
\tag{6.4}
$$
*where $\ell(a_2, d, \delta) := 1$ whenever $a_2 \le \frac{\delta^2}{2 K_3} d$ (**completely log-free**, absorbed by the second term), and $\ell(a_2, d, \delta) := \ln(2d)$ otherwise.*

*Corollaries:*
1. *(Smooth bridge $L = 2 \leftrightarrow L = 3$):* If $a_2 = d^\gamma$ with $\gamma \in [0, 1)$, then either $a_1 = \Omega(\delta^2 d^2)$ or
   $$
   b_1 + b_2 \;=\; \Omega\!\Big(\min\!\big\{\delta^6 d^{2 - \gamma},\;\; \delta^3 d^{(3 - \gamma)/2}\big\}\Big)
   $$
   (log-free whenever $\delta^2 d^{1 - \gamma} \ge 2 K_3$). At fixed $\varepsilon < \frac{1}{2}$, this equals $\Omega(d^{(3 - \gamma)/2})$, strictly surpassing $\Omega(d)$ for all $\gamma \in [0, 1)$ and hitting $\Omega(d^{3/2})$ at $\gamma = 0$.
2. *(Depth-3 parallel trailing widths):* Applying (6.4) to both dual rewritings of Proposition 3a forces **both $a_3 = \Omega(d)$ and $b_3 = \Omega(d)$** for any Depth-3 parallel circuit achieving $O(d)$ total queries at fixed $\varepsilon < \frac{1}{2}$.

*Proof.* Put $q_B := b_1 + b_2$ (if $q_B = 0$ or $b_2 = 0$, the circuit has $L \le 1$, so `06` Thm. 3.4(2) implies (6.4)). Pick $c_2 \in (0, \min(c_1, \frac{1}{16})]$ with $2\mu_S \le \frac{\delta}{3}$, $1 + \mu_S \le \frac{13}{12} < 2$, fix $K_3 := 1000$, and suppose the LHS of (6.4) is $< c_{3c}$ (choosing $c_{3c} > 0$ small handles small $d$ and guarantees $d \ge 4$ with $2 c_2 d^2 e^{-c'' d^2} \le 10^{-4}$). Set $r_A := \lceil K_3 a_2 / \delta^2 \rceil \le \frac{2 K_3 a_2}{\delta^2}$. Since $b_1 + b_2 \ge 1$, $\frac{a_2}{\delta^6 d^2} < c_{3c} \implies r_A < 2 K_3 c_{3c} \delta^4 d^2 \le \frac{c_2}{2}\delta^2 d^2$ (for $c_{3c} \le c_2 / K_3$). Put $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor \ge \frac{c_2 \delta^4 d^2}{4 K_3 a_2}$, so $r_A r_B \le c_2 \delta^2 d^2 \le c_1 d^2$ and $\frac{q_B}{r_B} \le \frac{4 K_3 a_2 q_B}{c_2 \delta^4 d^2} < \frac{4 K_3 c_{3c}}{c_2}\delta^2 \le \frac{1}{400} < \frac{1}{4}$.

Evaluate the Gram-normalized switch witness $\Theta$ (`04` §2.3) on $\mathcal{G}_{\mathrm{mult}, B} := \{\forall j \in [r_B], n_j(\mathbf{s}_B) \le \lfloor d/2\rfloor\}$ ($\Pr[\mathcal{G}_{\mathrm{mult}, B}^c] \le \eta_{\mathrm{high}, B} \le 1.02 \times 10^{-9}\delta$). Put $J_{A,\ell} := \{i \in [r_A] : m_i^{(\ell)} \ge 1\}$ ($\ell \in \{1, 2\}$) and partition $[r_A] \times [r_B]$ into five disjoint classes:
1. **Unused** ($m_i = 0$ or $n_j = 0$): `04` Lemma 2.2 gives magnitude $\le \frac{r_A r_B}{2 d^2} \le \frac{c_2 \delta^2}{2}$.
2. **$j$ pre-only** ($n_j^{\mathrm{pre}} \ge 1, n_j^{\mathrm{post}} = 0, m_i \ge 1$): `06` Lemma 3.1 Eq. (3.3) yields $\Sigma_{\mathrm{pre}} \le \frac{2 r_A b_1}{d^2} \le \frac{4 K_3 a_2 b_1}{\delta^2 d^2} < 4 K_3 c_{3c}\delta^4$.
3. **$j$ multi-call intersecting $B^{b_2}$** ($2 \le n_j \le \lfloor d/2\rfloor, n_j^{\mathrm{post}} \ge 1$, all $i \in [r_A]$): Apply `04` Lemma 3.2 Eq. (3.8) to $V_j$ on `11` simultaneously over $J = [r_A]$ (on $\mathcal{E}_U := \{\|G_U - I_{r_A}\|_\infty \le \frac{1}{2}\}$, $\|G_U\|_\infty \le \frac{3}{2}$; on $\mathcal{E}_U^c$, prob $\le 2 e^{-c'' d^2}$, trivial bound $\le r_A r_B$). Using `06` Theorem 4.2's pre/post expectations (with $\max(b_1 - 1, 0)$ covering $b_1 = 0$!) and $b_2\frac{\max(b_1 - 1, 0)}{d} \le q_B\frac{b_2}{d}$:
   $$
   \Sigma_{\mathrm{mult}}^{(11)}
   \;\le\; \frac{3}{2}\!\left[\frac{6 b_2}{r_B}\!\left(1 + \frac{\max(b_1 - 1, 0)}{d}\right) + \frac{16(q_B - 1)}{3 r_B}\!\left(1 + \frac{b_2 - 1}{d}\right)\right] + \frac{816\,r_A q_B^2}{r_B d^2} + 2 r_A r_B e^{-c'' d^2}
   \;=\; O\!\left(\frac{K_3 c_{3c}}{c_2}\delta^2\right) + 2 r_A r_B e^{-c'' d^2}.
   $$
4. **$j$ post-only singleton, $i \in J_{A,1}\setminus J_{A,2}$:** Each such $U_i$ is called $m_i^{(1)} \ge 1$ times in $A^{a_1}$ and never in $A^{a_2}$. Applying **Theorem 1** to $U_i$ (conditioning on $U_{\setminus i}$, with $\kappa(b_2, d) < 25$ since $b_2 < c_{3c} d^2 < d^2$) and summing via Cauchy–Schwarz ($\sum_i \sqrt{m_i^{(1)} + 1} \le \sqrt{r_A \cdot 2 a_1}$) and AM-GM gives
   $$
   \Sigma_{\mathrm{ps}, 1} \;\le\; \frac{4 r_A b_2}{3 d^2} + \frac{4 a_1}{d^2} + 5\sqrt{2}\,\frac{a_1 + r_A b_2}{d^2} \;=\; O\!\big((1 + K_3) c_{3c}\,\delta^2\big).
   $$
5. **$j$ post-only singleton, $i \in J_{A,2}$:** Let $b'_1 < \cdots < b'_s$ ($s \le b_2$) be the post-block slots calling post-only singletons of $B$. Apply `04` Lemma 2.1(2) to $V_{j_{b'_t}}$ on `00` (via $|V_{j_{b'_t}} U_i\rangle = (U_{i,R}^T \otimes I_F)|V_{j_{b'_t}}\rangle$, keeping all of $U$ fixed so $i \in J_{A,1}\cap J_{A,2}$ is allowed!):
   $$
   \mathbb{E}_{V_{j_{b'_t}}}\langle V_{j_{b'_t}} U_i | \rho_{00} | V_{j_{b'_t}} U_i \rangle
   \;\le\; \frac{1}{d^2 - 1} + \operatorname{Tr}\!\Big[\big(|U_i\rangle\langle U_i|_{R B_I(b'_t)} \otimes \bar A_t(\mathbf{s}_{A,2}, U)\big)\,\bar\omega^{(t)}(\mathbf{s}_{A,1}, U)\Big].
   $$
   Every $b'_t \in B^{b_2}$ precedes $A^{a_2}$, so $\bar\omega^{(t)}$ is independent of $\mathbf{s}_{A,2}$. Coherently shelve $b'_1, \dots, b'_s$ into $S_1, \dots, S_s$. On $\mathcal{E}_U$, set $P_t := (P_U)_{R S_t}$ ($\frac{1}{2} P_U \preceq \Pi_U \preceq \frac{3}{2} P_U$, $P_t P_{t'} P_t \preceq 4\|M_U\|_\infty P_t$) and apply **Lemma A** with deterministic $\Lambda > 0$:
   - *$F_t$ term:* Drop $\bar A_t \preceq I$, take $\mathbb{E}_{\mathbf{s}_{A,2}}$ ($\Pr[i \in J_{A,2}] \le a_2 / r_A$, $F_t$ independent of $\mathbf{s}_{A,2}$), sum over $i \in [r_A]$ ($\Pi_U \preceq \frac{3}{2} P_t$) and $t \in [s]$ ($\sum F_t^\dagger F_t \preceq I$) $\implies \le 3(\Lambda + 1)\frac{a_2}{r_A}$.
   - *$R_t$ term:* Drop $\mathbf{1}[i \in J_{A,2}] \le 1$, sum over $i \in [r_A]$ ($\Pi_U \preceq \frac{3}{2} P_t$), apply **Lemma A(4)** ($R_t^\dagger R_t \preceq \frac{(b_2 - 1)\|M_U\|_\infty}{\Lambda} I$) and **Lemma B(3)** ($\sum_t \operatorname{Tr}(\bar\omega^{(t)}_{M_{t-1}}\bar A_t) \le \kappa(b_2, d) < 25$) $\implies \le \frac{3(b_2 - 1)\|M_U\|_\infty\,\kappa(b_2, d)}{\Lambda}$.
   - Optimizing $\Lambda > 0$ and adding $\Pr[\mathcal{E}_U^c]\cdot a_2 b_2 \le 2 a_2 b_2 e^{-c'' d^2}$ plus $\frac{a_2 b_2}{d^2 - 1}$ gives
     $$
     \Sigma_{\mathrm{ps}, 2} \;\le\; \frac{3 a_2}{r_A} + 6\sqrt{\frac{a_2}{r_A}(b_2 - 1)\,\mathbb{E}_U\|M_U\|_\infty\,\kappa(b_2, d)} + \frac{a_2 b_2}{d^2 - 1} + 2 a_2 b_2 e^{-c'' d^2}.
     \tag{6.5}
     $$
   Here **$r_A$ cancels identically** inside the square root: when $a_2 \le \frac{\delta^2}{2 K_3} d$, $r_A \le d$ so `04` Prop. 5.1 gives $\mathbb{E}_U\|M_U\|_\infty \le 2 C \frac{r_A}{d^2}$ (**log-free**); otherwise `04` Lemma 2.4 gives $\mathbb{E}_U\|M_U\|_\infty \le 3 C_M \frac{r_A \ln(2d)}{d^2}$. Thus $\Sigma_{\mathrm{ps}, 2} \le \frac{3}{K_3}\delta^2 + O(\sqrt{c_{3c}}\,\delta^2)$.

Applying block-PSD Cauchy–Schwarz on Classes 2–5, as $c_{3c} \to 0^+$ with $K_3 = 1000$ the total loss divided by $\delta$ approaches $\frac{1}{3} + \frac{1}{64} + \sqrt{2}\big(\sqrt{10^{-4}} + \sqrt{3/1000}\big) = \mathbf{0.44056 < 1}$, so for small enough universal $c_{3c} > 0$, $\operatorname{err}(Q; d) > \frac{1}{2} - \delta = \varepsilon$, contradiction. $\square$

---

<a id="theorem-3d"></a>
### 6.4 Theorem 3d — Depth-3 Parallel Leading-Width Bound & Separation from Adaptive $L = 3$ (`PROVED`, uses Bisio et al.)

By [`06`](06-depth-parallel-and-dPBT-tightness.md#proposition-4-5) Proposition 4.5(3), an unflagged **adaptive $L = 3$** circuit (running $k$ SWAP tests on Choi pairs $J(A)$ to identify which oracle is unitary, then applying the 3-query circuit $C_{u3}$) solves the bimodal Haar family $\mathcal{D}_{\mathrm{bi}} := \frac{1}{2}\mathcal{D}_{(1, r)} + \frac{1}{2}\mathcal{D}_{(r, 1)}$ to average error $\le \varepsilon$ in **$O(\log(1/\varepsilon))$** queries whenever $(r - 1)d^2 = \Omega(\log(1/\varepsilon))$ (specifically $r d^2 \ge 1500\ln(2/\varepsilon)$, covering $r = \max(1, \lfloor c_2 \delta'^2 d^2 \rfloor)$ for every fixed $\varepsilon \in (0, \frac{1}{4})$ at large $d$; *caveat:* at fixed $(d, r)$ as $\varepsilon \to 0$, near-collisions of i.i.d. Haar unitaries yield a polynomial tail $k = \Omega(\varepsilon^{-2/((r-1)(d^2-1)+2)})$). Combining **Lemma C** with **prefix-$P_0$ Lemma A(5)** proves that **Depth-3 parallel** cannot match this unless Layer 1 already has width $\Omega(\delta' d)$!

**Theorem 3d (`ASB-33`: Depth-3 Parallel Leading-Width Lower Bound).** *There exists an absolute constant $c_0 > 0$ (log-free) such that for every $d \ge 2$, every $\varepsilon \in [0, \frac{1}{4})$ ($\delta' := \frac{1}{4} - \varepsilon$), and every Depth-3 parallel circuit $Q$ with layer widths $(a_1, b_1), (a_2, b_2), (a_3, b_3)$ ($q_A = a_1 + a_2 + a_3$, $q_B = b_1 + b_2 + b_3$) achieving average trace distance $\le \varepsilon$ on $|\Phi^+\rangle_{R_C C}|\Phi_d^+\rangle_{RT}$ over $\mathcal{D}_{\mathrm{bi}} = \frac{1}{2}\mathcal{D}_{(1, r)} + \frac{1}{2}\mathcal{D}_{(r, 1)}$ with **$r := \max(1, \lfloor c_2 \delta'^2 d^2 \rfloor)$** (in particular whenever $\operatorname{err}(Q; d) \le \varepsilon$; using Bisio et al. 2010):*
$$
\text{either}\qquad \max(a_1, b_1) \;\ge\; c_0\,\delta' d,
\qquad\text{or}\qquad
q_A + q_B \;\ge\; c_0\,\min\!\big\{\delta'^3 d^2,\; \delta'^{3/2} d^{3/2}\big\}.
\tag{6.6}
$$
*In particular, at fixed $\varepsilon \in (0, \frac{1}{4})$ (where $(r - 1)d^2 = \Theta(d^4) \gg \log(1/\varepsilon)$), thin-Layer-1 Depth-3 parallel requires $\Omega(d^{3/2})$ queries on the exact bimodal Haar family solved by adaptive $L = 3$ (and Depth-4 parallel) in $O(\log(1/\varepsilon))$ queries.*

*Proof.* Assume both inequalities in (6.6) fail for sufficiently small $c_0 > 0$ (if $d \le 3$ or $c_2 \delta'^2 d^2 < 2$, then choosing $c_0$ small gives $c_0 \delta' d < 1 \implies a_1 = b_1 = 0$, collapsing $Q$ to Depth 2 where Theorem 2 applies). Since $R_C$ is untouched by $Q$, the pure state entering Layer 1 is $|\Psi_0\rangle = \frac{1}{\sqrt{2}}|0\rangle_{R_C}|\psi^{(0)}\rangle + \frac{1}{\sqrt{2}}|1\rangle_{R_C}|\psi^{(1)}\rangle$, with normalized $|\psi^{(0)}\rangle, |\psi^{(1)}\rangle$ on $R A_1 B_1 M_0$. Set $H_{A_1} := \sum_{a=1}^{a_1}\Pi^{\Phi^+}_{R A_I(a)}$, $H_{B_1} := \sum_{b=1}^{b_1}\Pi^{\Phi^+}_{R B_I(b)}$, let $P_{A_1}^{\mathrm{in}}, P_{B_1}^{\mathrm{in}}$ be their orthogonal support projectors, and define deterministic weights
$$
x_0 \;:=\; \big\|P_{A_1}^{\mathrm{in}}|\psi^{(0)}\rangle\big\|_2^2 \;\in\; [0, 1],
\qquad
y_1 \;:=\; \big\|P_{B_1}^{\mathrm{in}}|\psi^{(1)}\rangle\big\|_2^2 \;\in\; [0, 1].
$$
Use witness $\Theta := S S^\dagger / \max(1, \|G_V\|_\infty)$ with $|s_j\rangle := \frac{1}{\sqrt{2}}(|00\rangle_{R_C C}|V_j U\rangle_{RF} + |11\rangle_{R_C C}|U V_j\rangle_{RF})$ on $\mathcal{D}_{(1, r)}$ (and symmetrically on $\mathcal{D}_{(r, 1)}$). Write $\rho_{ab} := \langle aa|_{R_C C}\rho|bb\rangle_{R_C C}$ ($\operatorname{Tr}\rho_{00}, \operatorname{Tr}\rho_{11} \le \frac{1}{2}$). Pick $c_2$ so $\mu_V \le 0.05\,\delta'$. On $\mathcal{D}_{(1, r)}$, partition $[r]$ on $\mathcal{G}_{\mathrm{mult}}$ into:
1. **Unused** ($n_j = 0$): $\le \frac{r}{2 d^2}$.
2. **Layer-1-only** ($n_j^{(1)} \ge 1, n_j^{(2)} = n_j^{(3)} = 0$): commuting $B_1$ before $A_1$, `06` Lemma 3.1 Eq. (3.3) on `00` gives $\Sigma_1 \le \frac{2 b_1}{d^2}$.
3. **Layer-3-only singleton** ($n_j^{(1)} = n_j^{(2)} = 0, n_j^{(3)} = 1$): commuting $A_3$ before $B_3$, **Theorem 1** on `11` gives $\Sigma_3 = O(\frac{q_A + b_3}{d^2})$.
4. **Multi-call hitting Layers 2–3** ($2 \le n_j \le \lfloor d/2\rfloor, n_j^{(2)} + n_j^{(3)} \ge 1$): two-sided `00`/`11` `04` Lemma 3.2 (Layer 1 precedes $A_1$, hence is $U$-independent) gives $O\big(\frac{q_B}{r}(1 + \frac{b_2 + b_3}{d}) + \frac{q_B^2}{r d^2}\big)$.
5. **Layer-2-only singleton** ($\mathrm{Sing}_2(B) := \{j : n_j^{(1)} = 0, n_j^{(2)} = 1, n_j^{(3)} = 0\}$): Set $\eta := 0.05\,\delta'$ and $\Lambda := 0.05\,\delta'$.
   - *`00`-sum (via **Lemma C**):* Decompose $|\psi^{(0)}\rangle = P_{A_1}^{\mathrm{in}}|\psi^{(0)}\rangle + P_{A_1}^\perp|\psi^{(0)}\rangle$. By $\|u + v\|^2 \le (1 + \eta)\|u\|^2 + (1 + \eta^{-1})\|v\|^2$ on the purified output,
     $$
     \mathbb{E}\sum_{j \in \mathrm{Sing}_2(B)} \langle V_j U|\rho_{00}|V_j U\rangle
     \;\le\; \frac{1}{2}(1 + \eta)(1 + \mu_V)\,x_0 + \frac{1}{2}(1 + \eta^{-1})\mathbb{E}\sum_{j \in \mathrm{Sing}_2(B)}\langle V_j U|\rho_{00}^{(\perp)}|V_j U\rangle.
     $$
     For each $j \in \mathrm{Sing}_2(B)$, `04` Lemma 2.1(1) gives $\mathbb{E}_{V_j}\langle V_j U|\rho_{00}^{(\perp)}|V_j U\rangle \le \frac{1}{d^2 - 1} + \langle U|\omega^{(b_j),(\perp)}_{R B_I(b_j)}(U)|U\rangle$. Since $\omega^{(b_j),(\perp)}$ has seen only **Layer 1** ($U^{\otimes a_1}$ on $P_{A_1}^\perp|\psi^{(0)}\rangle$), **Lemma C** gives $\mathbb{E}_U\langle U|\omega^{(b_j),(\perp)}|U\rangle \le \frac{a_1 + d - 1}{d(d(d-1) + a_1)} \le \frac{4}{d^2}$ ($a_1 \le d/2$). Thus the `00`-sum is $\le \frac{1}{2} A_1$, where $A_1 := (1 + \eta)(1 + \mu_V) x_0 + (1 + \eta^{-1})\frac{6 b_2}{d^2}$.
   - *`11`-sum (via **prefix-$P_0$ Lemma A(5)** + **Lemma B(3)**):* By `04` Lemma 2.1(2),
     $$
     \mathbb{E}_{V_j}\langle U V_j|\rho_{11}|U V_j\rangle
     \;\le\; \frac{1}{2(d^2 - 1)} + \frac{1}{2}\operatorname{Tr}\!\big((\Pi^{\Phi^+}_{R B_I(b_j)} \otimes A_{b_j}(U))\,\omega^{(b_j),(1)}\big),
     $$
     defined via the adjoint map $\overline{\mathcal{E}}_{b_j}^\dagger : \mathcal{L}(F) \to \mathcal{L}(B_O(b_j) M_1)$ (where $\overline{\mathcal{E}}_{b_j}$ includes projection onto $|1\rangle_C$):
     $$
     A_{b_j}(U) \;:=\; \operatorname{Tr}_{A'_O B_O(b_j)}\!\Big[\big(\Pi^{\Phi^+}_{A'_O B_O(b_j)} \otimes I_{M_1}\big)\,(\mathrm{id}_{A'_O} \otimes \overline{\mathcal{E}}_{b_j}^\dagger)\big(|U\rangle\langle U|_{A'_O F}\big)\Big],
     \qquad 0 \preceq A_{b_j}(U) \preceq I_{M_1}.
     $$
     Let $B_1^{\mathrm{sing}} \subseteq [b_1]$ and $B_2^{\mathrm{sing}} \subseteq [b_2]$ be the Layer-1 and Layer-2 slots calling global singletons of $B$. Coherently shelve $B_1^{\mathrm{sing}}$ into $S^{(1)}$ (injecting $|\Phi_d^+\rangle_{E_b B_O(b)}$) and run Layer 1 plus $G_{1 \to 2}$ to obtain $|\Upsilon^{(1)}\rangle$. Put $P_0 := P_{B_1^{\mathrm{sing}}}^{\mathrm{in}}$ (acting strictly on $R S^{(1)}$, so $\|P_0|\Upsilon^{(1)}\rangle\|_2^2 = \|P_0|\psi^{(1)}\rangle\|_2^2 =: y'_1$) and $P_t := \Pi^{\Phi^+}_{R B_I(b_t)}$ for $b_t \in B_2^{\mathrm{sing}}$ ($s \le b_2$). Since $b_1 \le d/2$, **Lemma B(1)** gives $P_0 \preceq \frac{d}{d + 1 - b_1} H_{B_1^{\mathrm{sing}}} \preceq 2 H_{B_1^{\mathrm{sing}}}$, so $P_t(P_0 + H_{t-1})P_t \preceq \frac{2 b_1 + b_2}{d^2} P_t$. Apply **Lemma A(5)** to $(P_0, P_1, \dots, P_s)$ with $\|u + v\|^2 \le (1 + \eta)\|u\|^2 + (1 + \eta^{-1})\|v\|^2$:
     - *$\tilde F_t$ sum:* Drop $A_{b_t}(U) \preceq I_{M_1}$ and apply (2.4) $\implies (1 + \eta)(\Lambda + 1)(1 - \frac{y'_1}{\Lambda + 1}) = (1 + \eta)(\Lambda + 1 - y'_1)$.
     - *$\tilde R_t$ sum:* Apply **Lemma A(4)** ($\tilde R_t^\dagger \tilde R_t \preceq \frac{2 b_1 + b_2}{4\Lambda d^2} I$) and **Lemma B(3)** ($\sum_{t=1}^s \operatorname{Tr}(\bar\omega_{M_1} A_{b_t}(U)) \le \kappa(b_2, d) < 25$) $\implies (1 + \eta^{-1})\frac{25(2 b_1 + b_2)}{4\Lambda d^2}$.

     To compare $y'_1$ to $y_1$: **Lemma B(1)** gives $P_{B_1}^{\mathrm{in}} \preceq \frac{d}{d + 1 - b_1}(H_{B_1^{\mathrm{sing}}} + H_{B_1^{\mathrm{non}}}) \preceq \alpha\, P_{B_1^{\mathrm{sing}}}^{\mathrm{in}} + 2 H_{B_1^{\mathrm{non}}}$, where $\alpha := \frac{d + b_1 - 1}{d + 1 - b_1} \ge 1$ ($b_1 \le d/2$). Dividing $y_1 \le \alpha y'_1 + 2 h$ by $\alpha$ (using $1 - \frac{1}{\alpha} = \frac{2(b_1 - 1)}{d + b_1 - 1} \le \frac{2 b_1}{d}$, $y_1 \le 1$, and $\frac{2}{\alpha} \le 2$) gives $y'_1 \ge y_1 - \frac{2 b_1}{d} - 2 h$. Taking $\mathbb{E}_{\mathbf{s}_B}$ with $\mathbb{E}[h] \le \frac{q_B - 1}{r}(1 + \frac{b_1 - 1}{d}) \le \frac{2 q_B}{r}$ yields $\mathbb{E}[y'_1] \ge y_1 - \frac{2 b_1}{d} - \frac{4 q_B}{r}$. Thus the `11`-sum is $\le \frac{1}{2} B_1$, where $B_1 := (1 + \eta)(\Lambda + 1 - y_1 + \frac{2 b_1}{d} + \frac{4 q_B}{r}) + (1 + \eta^{-1})\frac{25(2 b_1 + b_2)}{4\Lambda d^2} + \frac{b_2}{d^2 - 1}$.

By exact $A \leftrightarrow B$ symmetry on $|\Phi^+\rangle_{R_C C}$ (which swaps $|00\rangle \leftrightarrow |11\rangle$ between $x_0$ and $y_1$), on $\mathcal{D}_{(r, 1)}$ the Layer-2 singleton cross term is $\le \frac{1}{2}\sqrt{A_2 B_2}$ with $A_2 := (1 + \eta)(\Lambda + 1 - x_0 + \frac{2 a_1}{d} + \frac{4 q_A}{r}) + (1 + \eta^{-1})\frac{25(2 a_1 + a_2)}{4\Lambda d^2} + \frac{a_2}{d^2 - 1}$ and $B_2 := (1 + \eta)(1 + \mu_V) y_1 + (1 + \eta^{-1})\frac{6 a_2}{d^2}$. By **AM-GM**, $x_0$ and $y_1$ cancel linearly in the average over $\mathcal{D}_{\mathrm{bi}}$:
$$
\frac{1}{2}\!\left(\frac{1}{2}\sqrt{A_1 B_1} + \frac{1}{2}\sqrt{A_2 B_2}\right)
\;\le\; \frac{A_1 + B_1 + A_2 + B_2}{8}
\;\le\; \frac{1}{4} + 0.07\,\delta'
\;<\; \frac{1}{4} + 0.16\,\delta'
$$
(for small $c_0 > 0$: with $\eta = \mu_V = \Lambda = 0.05\,\delta'$, $\frac{2 a_1}{d} + \frac{4 q_A}{r}, \frac{2 b_1}{d} + \frac{4 q_B}{r} \le 0.05\,\delta'$, and additive remainders $\le 0.02\,\delta'$, the exact average is $\le \frac{1}{4} + 0.0605\,\delta' < \frac{1}{4} + 0.07\,\delta'$). Adding the diagonal $\frac{1}{2}(1 + \mu_V)$ and the negligible Classes 1–4 terms yields $\mathbb{E}_{\mathcal{D}_{\mathrm{bi}}}\operatorname{Tr}(\Theta\rho) < \frac{3}{4} + 0.5\,\delta' < 1 - \mu_V - (\frac{1}{4} - \delta')$, contradicting average trace distance $\le \varepsilon = \frac{1}{4} - \delta'$. $\square$

---

<a id="7-verification-summary-and-open-problems"></a>
## 7. Verification Summary and Open Problems

### 7.1 Executable Verification Cross-Reference

All exact operator identities, Casimir spectra, dual-RSK probabilities (through $M = 3, d = 2$), adaptive branching comb folding (including early halt), exact $SU(2)$ quadrature and Monte Carlo checks for Lemma C (including $m \ge d$), random adaptive circuit checks for Theorems 1, 4, and 5, 2-copy Werner cloner identities (through $d = 5$), bipartite Bell-PGM / Subspace-PBT bounds, binomial Chernoff tails for Proposition 3b, and all explicit constant budgets (including Theorem 2: $0.4054\,\delta$; corrected Theorem 2b: $0.39719\,\delta$; Theorem 3c: $0.44056\,\delta$; Theorem 3d true average: $\le 0.25 + 0.0605\,\delta'$; Theorem 4: $0.5641\,\delta$ symmetric, $0.4654\,\delta$ $q_A, q_B \le d$, $0.45298\,\delta$ unrestricted) are checked in [`checks/verify_milestone2.py`](../checks/verify_milestone2.py) with recorded output in [`evidence/validation_milestone2.json`](../evidence/validation_milestone2.json).

### 7.2 Open Problems

1. **Type `(1, 1)` crossing pairs in symmetric Depth-2 / Fixed $L = 2$ (`OPEN`):** Lift Theorems 2 and 2b from $\Omega(d^{3/2})$ (and $\Omega(d^{5/3})$ for thin leading block) to exact $\Omega(d^2)$ when $a_1 \sim b_1 \sim a_2 \sim b_2 \sim d^{3/2}$.
2. **Symmetric Depth-3 parallel / Fixed $L = 3$ past $\Omega(d)$ (`OPEN`):** By Proposition 3b, breaking $\Omega(d)$ requires moving beyond coin-history-conditioned independent Haar mixtures with $r_A r_B \le d^2$ (e.g., dense mixed-unitary rank $r_A r_B \gg d^2$, Kraus-coupled channels, or non-unitary channels).
3. **Removing the single $\ln(2d)$ in Theorem 5 for $2 \le q_A < \frac{c_2}{K}\delta^4 d$ (`OPEN`):** Reduces directly to the open random-matrix question of `04` Proposition 5.1: whether $\mathbb{E}_V\|M\|_\infty = O(r/d^2)$ (log-free) for $d < r \le c_1 d^2$.
4. **Lifting unrestricted `ASB-30` from $\Omega(\delta^2 d)$ to $\Omega(\delta d)$ (`OPEN`):** Decoupling $(S_k^\dagger S_k)^{-1/2}$ in the polar witness $W = W_0 W_1^\dagger$ across used vs. unused pairs.
5. **Joint $(d, 1/\varepsilon)$ product boost for Depth-2 (`OPEN`):** Combining Theorem 2 with multi-unitary identity dilution ([`08-zero-cutoff-joint-and-resolvent-bounds.md`](08-zero-cutoff-joint-and-resolvent-bounds.md)) to achieve $\Omega(d^{3/2}\varepsilon^{-c})$.
