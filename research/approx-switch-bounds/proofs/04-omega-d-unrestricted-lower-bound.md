# Unrestricted Adaptive $\Omega(d)$ Lower Bound, Asymmetric Tradeoffs, Sequential Random-Dilation Bounds, and Mixed-Unitary Barriers

> **Status & Disclaimer:** Exploratory analytical research note covering **ASB-10**, **ASB-11**, **ASB-12**, and **ASB-13** (see [`RESULTS.md`](../RESULTS.md)). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.** All proofs below are self-contained (with explicit notices wherever a theorem invokes the external unitary storage-and-retrieval optimality theorem of Bisio et al., *Phys. Rev. A* 81, 032324 (2010), [`arXiv:0903.0543`](https://arxiv.org/abs/0903.0543)) and incorporate all corrections from internal adversarial review.

---

## Contents

1. [Overview, Model, and Summary Tables](#1-overview-model-and-summary-tables)
2. [Core Mixed-Unitary Technical Lemmas](#2-core-mixed-unitary-technical-lemmas)
3. [Log-Free, Bisio-Free $\Omega((1/2-\varepsilon)^3 d)$ Lower Bound (**ASB-10**)](#3-log-free-bisio-free-unrestricted-lower-bound)
4. [One-Sided Birthday Breaking and Sharper Asymmetric Tradeoffs (**ASB-11**)](#4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs)
5. [Log-Free Pairwise Monogamy ($r \le d$) and Exact Separable Ceiling](#5-log-free-pairwise-monogamy-and-exact-separable-ceiling)
6. [Approximate Sequential Random-Dilation Lower Bound (**ASB-12**)](#6-approximate-sequential-random-dilation-lower-bound)
7. [Flagged and Unflagged Split-and-Relabel Mixed-Unitary Barriers (**ASB-13**)](#7-flagged-and-unflagged-split-and-relabel-mixed-unitary-barriers)

---

<a id="1-overview-model-and-summary-tables"></a>
## 1. Overview, Model, and Summary Tables

We study the worst-case query complexity $Q_\varepsilon(\mathcal{S}_d)$ (and per-slot budget curve $(q_A, q_B)$) of approximating one application of the two-channel $d$-dimensional quantum switch $\mathcal{S}_d[A, B]$ to half diamond distance at most $\varepsilon \in [0, \frac{1}{2})$:
$$
\operatorname{err}(Q; d) \;:=\; \sup_{A, B \in \mathrm{CPTP}(\mathbb{C}^d)} \frac{1}{2}\big\|Q[A, B] - \mathcal{S}_d[A, B]\big\|_\diamond \;\le\; \varepsilon,
\qquad \delta \;:=\; \frac{1}{2} - \varepsilon \in \left(0, \tfrac{1}{2}\right].
$$
An *ordinary adaptive simulator* $Q \in \mathrm{QC\text{-}CC}$ is a quantum circuit with classical control of causal order (Li [`arXiv:2611.16229`](https://arxiv.org/abs/2611.16229), Definition 4): finite-dimensional private quantum memory, arbitrary known CPTP gates and finite-outcome quantum instruments, classical feed-forward deciding which oracle ($A$ or $B$) is queried next, and a definite causal order on every run. Queries to $A$ and $B$ are charged; known gates and resource states are uncharged.

**Conventions.** Throughout this document:
- For any $W \in \mathbb{C}^{d\times d}$, $|W\rangle_{RF} := d^{-1/2}\sum_{a,b=1}^d W_{ba}\,|a\rangle_R |b\rangle_F$, so $(I_R \otimes W_F)|U\rangle_{RF} = |WU\rangle_{RF}$ and $(U_R^T \otimes I_F)|W\rangle_{RF} = |WU\rangle_{RF}$.
- $|\Phi_d^+\rangle := |I_d\rangle$ (written $|\Phi^+\rangle$ when $d$ is clear), $\Pi^{\Phi^+} := |\Phi^+\rangle\langle\Phi^+|$, $\mathrm{Ad}_U(\rho) := U\rho U^\dagger$, and $\Omega(\rho) := \operatorname{Tr}(\rho)\,I_d/d$.
- $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$ denotes half trace distance, $\|X\|_\infty$ operator norm, $\|X\|_F$ Frobenius norm, $\|X\|_1$ trace norm, and $d_{(k)} := d(d-1)\cdots(d-k+1)$ the falling factorial ($d_{(0)} := 1$).
- **Control-qubit convention (uniform throughout):** on $|0\rangle_C$, $\mathcal{S}_d[A, B]$ applies $B \circ A$ (sending $|\Phi^+\rangle_{RT} \mapsto |VU\rangle_{RF}$ for $A = \mathrm{Ad}_U, B = \mathrm{Ad}_V$); on $|1\rangle_C$, $\mathcal{S}_d[A, B]$ applies $A \circ B$ (sending $|\Phi^+\rangle_{RT} \mapsto |UV\rangle_{RF}$). Thus for Kraus representations $A(\rho) = \sum_i A_i \rho A_i^\dagger$ and $B(\rho) = \sum_j B_j \rho B_j^\dagger$, the switch Kraus operators are $W_{ij} = |0\rangle\langle 0|_C \otimes B_j A_i + |1\rangle\langle 1|_C \otimes A_i B_j$.
- Every $(k, k)$-moment over $\mathrm{Haar}(SU(d))$ equals the corresponding moment over $\mathrm{Haar}(U(d))$ because global phases cancel, and $\mathbb{E}_{V\sim\mathrm{Haar}(SU(d))}[V] = 0$ for every $d \ge 2$ (since $e^{2\pi i/d} I_d \in SU(d)$ with $e^{2\pi i/d} \neq 1$).

### Headline Results

| ID | Result | Regime / Channel Class | Bound | Bisio-free? | Section |
| --- | --- | --- | --- | --- | --- |
| **ASB-10** | **Theorem 3.4 & Cor. 3.5** | Unrestricted `QC-CC`, uniform Haar mixed-unitary $(A, B)$, fixed $\|+\rangle_C\|\Phi_d^+\rangle_{RT}$ | $Q_\varepsilon(\mathcal{S}_d) = \Omega\!\big((\frac{1}{2}-\varepsilon)^3 d\big)$ (log-free) | **Yes** | [§3](#3-log-free-bisio-free-unrestricted-lower-bound) |
| **ASB-10** | **Corollary 3.6** | Unrestricted `QC-CC`, per-slot budgets $q_A, q_B \ge 1$ | $q_A q_B\!\big(1 + \frac{\max(q_A,q_B)-1}{d}\big) = \Omega(\delta^6 d^2)$ (log-free) | **Yes** | [§3](#3-log-free-bisio-free-unrestricted-lower-bound) |
| **ASB-11** | **Theorem 4.2** | Adaptive $q_A = 1$, arbitrary $B^{q_1}\to A\to B^{q_2}$ | $q_B = \Omega(\delta^4 d^2)$ (log-free) | No (Lem. 2.5) | [§4](#4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs) |
| **ASB-11** | **Theorem 4.3** | Two-sided fresh, $q_A, q_B \ge 1$ | $q_A q_B = \Omega(\delta^2 d) \implies Q_\varepsilon(\mathcal{S}_d) = \Omega(\delta d^{1/2})$ | **Yes** | [§4](#4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs) |
| **ASB-11** | **Theorems 4.4–4.5** | One-sided fresh, $q_A, q_B \ge 1$ | $q_A^3 q_B = \Omega(\delta^5 d^2)$; $q_A^2 q_B = \Omega\!\big(d^2\min(\delta^5, \frac{\delta^{7/2}}{\sqrt{\ln(2d)}})\big)$ | No (Lem. 2.5) | [§4](#4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs) |
| **ASB-11** | **Theorem 4.6** | One-sided multi-call $P_\perp$ + shelving, $1 \le q_A \le q_B$ | $q_A^2 q_B = \Omega(\delta^6 d^2)$ (log-free); $q_A^{3/2} q_B = \Omega\!\big(d^2\min(\delta^6, \frac{\delta^4}{\sqrt{\ln(2d)}})\big)$ | No (Lem. 2.5) | [§4](#4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs) |
| **ASB-11** | **Propositions 5.1–5.2** | Random Haar unitary subspace $\Pi_V = \sum_{j=1}^r \|V_j\rangle\langle V_j|$ | $\mathbb{E}\|M\|_\infty = O\!\big(\frac{r}{d^2}(1+\frac{r}{d})\big)$; $\max_{\mathrm{SEP}}\operatorname{Tr}(\Pi_V\sigma) = \Theta\!\big(\frac{r}{d^2}+\frac{1}{d}\big)$ | **Yes** | [§5](#5-log-free-pairwise-monogamy-and-exact-separable-ceiling) |
| **ASB-12** | **Corollary 6.1** | Two sequential calls to shared random Stinespring isometry (2-slot comb norm $\le \varepsilon$) | $N = \Omega\!\big(\max\{\delta^4 d^2,\; d/\sqrt{\varepsilon},\; \min(1/\varepsilon, d^{10/7}\varepsilon^{-3/7})/\sqrt{\ln d}\}\big)$ | No ($\delta^4 d^2$) | [§6](#6-approximate-sequential-random-dilation-lower-bound) |
| **ASB-13** | **Proposition 7.1** | Post-call flagged rank-$r$ mixed-unitary $\tilde{A}$, arbitrary unflagged $B$ | $(2q, 1)$ circuit with $\frac{1}{2}\|\mathcal{Q}_{\mathrm{flag}}-\mathcal{S}_d\|_\diamond \le \sqrt{\frac{r-1}{8q}}$ ($O(d/\varepsilon^2)$ for $r_A r_B \le d^2$) | **Yes** | [§7](#7-flagged-and-unflagged-split-and-relabel-mixed-unitary-barriers) |
| **ASB-13** | **Theorem 7.2** | Unflagged split-and-relabel on orthonormal rank-$r$ $A$, $U(d^2)$-averaged post-processing | Exact polar simulator $\mu(2,2)=\frac{3+\sqrt{3}}{8}$; converse $\mu \le \frac{\sqrt{q}}{r}e^{q^2/r^2} \implies q = \Omega(r\sqrt{\ln r})$ | **Yes** | [§7](#7-flagged-and-unflagged-split-and-relabel-mixed-unitary-barriers) |

*Comparison with prior dimension bounds:* Corollary 3.5 improves the dimension exponent $4\times$ over Li ([`arXiv:2611.16229`](https://arxiv.org/abs/2611.16229), Theorem 2: $\Omega_\varepsilon(d^{1/4})$ on mixed-unitary channels), $3\times$ over Goldin ([`arXiv:2611.04573`](https://arxiv.org/abs/2611.04573), Corollary 7.2: $\Omega_\varepsilon(d^{1/3})$ on non-unitary channels), and $2\times$ over [`01-sqrt-d-lower-bound.md`](01-sqrt-d-lower-bound.md) (**ASB-03**: $\Omega((1-2\varepsilon)d^{1/2})$ on non-unitary channels), while matching [`02-optimized-pbt-upper-bound.md`](02-optimized-pbt-upper-bound.md)'s $O(d^2/\sqrt{\varepsilon})$ up to a factor of $d/\sqrt{\varepsilon}$ (see [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) for precision-regime bounds and [`06-depth-parallel-and-dPBT-tightness.md`](06-depth-parallel-and-dPBT-tightness.md) for bounded-depth/alternation $\Omega(d^{3/2})$ and $\Theta(d^2/\sqrt{\varepsilon})$ bounds).

### Comparison of Asymmetric Exponent Lower Bounds ($q_A = d^\alpha \implies q_B = \Omega(d^\beta)$)

| Regime | Thm 4.5 ($q_A^2 q_B = \tilde\Omega(d^2)$) | Thm 4.6(2) ($q_A^{3/2} q_B = \tilde\Omega(d^2)$) | Cor. 3.6 ($q_A q_B(1+\frac{q_B-1}{d})=\Omega(d^2)$) | Best Proved $\beta$ |
| --- | --- | --- | --- | --- |
| $\alpha = 0$ ($q_A = O(1)$) | $2.000$ | $2.000$ | $1.500$ | **$2.000$** (log-free via Thm 4.6(1) / Thm 4.2) |
| $\alpha = 0.25$ | $1.500$ | **$1.625$** | $1.375$ | **$1.625$** ($\tilde\Omega$) |
| $\alpha = 1/3 \approx 0.333$ | $1.333$ | **$1.500$** | $1.333$ | **$1.500$** ($\tilde\Omega$) |
| $\alpha = 0.50$ | $1.000$ | $1.250$ | **$1.250$** | **$1.250$** (log-free) |
| $\alpha = 2/3 \approx 0.667$ | $0.667$ | $1.000$ | **$1.167$** | **$1.167$** (log-free) |
| $\alpha = 0.75$ | $0.750^*$ | $0.875$ | **$1.125$** | **$1.125$** (log-free) |
| **symmetric ($q_A = q_B = d^\alpha$)** | $0.667$ | $0.800$ | **$1.000$** | **$1.000$** (log-free) |

*($^*$Imposing the ordering convention $q_B \ge q_A$.)*

---

<a id="2-core-mixed-unitary-technical-lemmas"></a>
## 2. Core Mixed-Unitary Technical Lemmas

We collect four self-contained mixed-unitary lemmas (Lemmas 2.1–2.4) together with the short linear Young-lattice unitary storage-and-retrieval bound (Lemma 2.5, used only in [§4](#4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs) and [§6](#6-approximate-sequential-random-dilation-lower-bound)).

<a id="lemma-2-1"></a>
**Lemma 2.1 (One-Copy Haar Twirl Bounds).** *Let $d \ge 2$, let $\omega_{R A_I M'} \succeq 0$ be any positive semidefinite operator ($\dim R = \dim A_I = d$, arbitrary finite $\dim M'$), let $\mathcal{E} : \mathcal{L}(A_O M') \to \mathcal{L}(F)$ be any trace-non-increasing CP map ($\dim A_O = \dim F = d$), and let $W \in U(d)$ be any fixed unitary (all independent of $U$). For $U \in SU(d)$, put*
$$
\sigma(U) \;:=\; (\mathrm{id}_R \otimes \mathcal{E})\!\Big((I_R \otimes U_{A_O \leftarrow A_I} \otimes I_{M'})\,\omega\,(I_R \otimes U^\dagger \otimes I_{M'})\Big).
$$
*Then for $U \sim \mathrm{Haar}(SU(d))$:*
1. *(Pre-called $W$, product $UW$):*
   $$
   \mathbb{E}_U \langle U W | \sigma(U) | U W \rangle \;\le\; \langle W | \omega_{R A_I} | W \rangle + \frac{\operatorname{Tr}\omega}{d^2 - 1}.
   $$
2. *(Post-called $W$, product $WU$):* *Setting $\nu_{M'} := \operatorname{Tr}_{R A_I}\!\big[(\Pi^{\Phi^+}_{R A_I} \otimes I_{M'})\,\omega_{R A_I M'}\big]$,*
   $$
   \mathbb{E}_U \langle W U | \sigma(U) | W U \rangle \;\le\; \langle W |_{A'_O F}\,(\mathrm{id}_{A'_O} \otimes \mathcal{E})\big(\Pi^{\Phi^+}_{A'_O A_O} \otimes \nu_{M'}\big)\,| W \rangle_{A'_O F} + \frac{\operatorname{Tr}\omega}{d^2 - 1}.
   $$

*Proof.* Consider first $W = I_d$. By linearity, assume $\omega = |\psi\rangle\langle\psi|_{R A_I M'}$ with $|\psi\rangle = \sum_{x,y=1}^d |x\rangle_R |y\rangle_{A_I} |\psi_{xy}\rangle_{M'}$. Write $\mathcal{E}(X) = \sum_\alpha K_\alpha X K_\alpha^\dagger$ with $\sum_\alpha K_\alpha^\dagger K_\alpha \preceq I_{A_O M'}$, and define vectors $|\phi_{\alpha; zw}\rangle_{M'}$ by $\langle z|_F K_\alpha |w\rangle_{A_O} = \langle \phi_{\alpha; zw}|_{M'}$. Then
$$
\langle U |_{RF} (I_R \otimes K_\alpha U) |\psi\rangle \;=\; \frac{1}{\sqrt{d}} \sum_{x,y,z,w} U^*_{zx} U_{wy} \langle \phi_{\alpha; zw} | \psi_{xy} \rangle \;=\; \langle u_U | M_\alpha \rangle,
$$
where $|u_U\rangle := d^{-1/2}\sum_{x,y,w,z} U_{zx} U^*_{wy}\,|x,y,w,z\rangle_{R A_I A_O F} = \sqrt{d}\,(U_F \otimes U^*_{A_O})(|\Phi^+\rangle_{RF} \otimes |\Phi^+\rangle_{A_I A_O})$ and $\langle x,y,w,z | M_\alpha \rangle := \langle \phi_{\alpha; zw} | \psi_{xy} \rangle$.

Since $U_F \otimes U^*_{A_O}$ fixes $|\Phi^+\rangle_{F A_O}$ and acts irreducibly on its $(d^2 - 1)$-dimensional orthogonal complement, while $\langle \Phi^+|_{F A_O}(|\Phi^+\rangle_{RF}|\Phi^+\rangle_{A_I A_O}) = d^{-1}|\Phi^+\rangle_{R A_I}$ and $\operatorname{Tr}_{F A_O}(\Pi^{\Phi^+}_{RF}\otimes \Pi^{\Phi^+}_{A_I A_O}) = d^{-2} I_{R A_I}$, Schur's lemma gives (checking $\operatorname{Tr}(\mathbb{E}_U|u_U\rangle\langle u_U|) = d^{-1}(1 + d^2 - 1) = d = \|u_U\|_2^2$)
$$
\mathbb{E}_U |u_U\rangle\langle u_U| \;=\; \frac{1}{d}\,\Pi^{\Phi^+}_{R A_I}\Pi^{\Phi^+}_{F A_O} + \frac{1}{d(d^2-1)}(I - \Pi^{\Phi^+}_{R A_I})(I - \Pi^{\Phi^+}_{F A_O}) \;\preceq\; \frac{1}{d}\,\Pi^{\Phi^+}_{R A_I}\Pi^{\Phi^+}_{F A_O} + \frac{1}{d(d^2-1)} I.
$$
For the second term, $\sum_\alpha K_\alpha^\dagger K_\alpha \preceq I_{A_O M'}$ implies $\sum_{\alpha, z} |\phi_{\alpha; zw}\rangle\langle\phi_{\alpha; zw}| \preceq I_{M'}$ for each $w \in [d]$; summing over $w$ gives $\sum_{\alpha, z, w} |\phi_{\alpha; zw}\rangle\langle\phi_{\alpha; zw}| \preceq d\, I_{M'}$, hence
$$
\frac{1}{d(d^2-1)} \sum_\alpha \|M_\alpha\|_2^2 \;\le\; \frac{1}{d(d^2-1)} \cdot d \sum_{x,y} \|\psi_{xy}\|_2^2 \;=\; \frac{\operatorname{Tr}\omega}{d^2 - 1}.
$$
For the first term, let $|\eta\rangle_{M'} := \langle \Phi^+|_{R A_I}|\psi\rangle = d^{-1/2}\sum_x |\psi_{xx}\rangle$ (so $|\eta\rangle\langle\eta| = \nu_{M'}$). Then
$$
\frac{1}{d} \sum_\alpha \big|\langle \Phi^+|_{R A_I}\langle \Phi^+|_{F A_O} | M_\alpha\rangle\big|^2
\;=\; \frac{1}{d} \sum_\alpha \left|\frac{1}{\sqrt{d}} \sum_z \langle \phi_{\alpha; zz} | \eta \rangle\right|^2
\;=\; \langle \Phi^+|_{A'_O F}\,(\mathrm{id}_{A'_O} \otimes \mathcal{E})\big(\Pi^{\Phi^+}_{A'_O A_O} \otimes \nu_{M'}\big)\,|\Phi^+\rangle_{A'_O F}.
\tag{2.1}
$$
Since $\mathcal{E}$ is trace-non-increasing, (2.1) is at most $\operatorname{Tr}(\Pi^{\Phi^+} \otimes \nu_{M'}) = \|\eta\|_2^2 = \langle \Phi^+ | \omega_{R A_I} | \Phi^+ \rangle$.

- For **(1)**, use $|UW\rangle_{RF} = (W_R^T \otimes I_F)|U\rangle_{RF}$ and substitute $\tilde{\omega} := (W_R^* \otimes I_{A_I M'})\,\omega\,(W_R^T \otimes I_{A_I M'})$, which preserves $\operatorname{Tr}\omega$ and satisfies $\langle \Phi^+|\tilde{\omega}_{R A_I}|\Phi^+\rangle = \langle W|\omega_{R A_I}|W\rangle$.
- For **(2)**, use $|WU\rangle_{RF} = (I_R \otimes W_F)|U\rangle_{RF}$ and substitute $\tilde{\mathcal{E}} := \mathrm{Ad}_{W^\dagger} \circ \mathcal{E}$ into (2.1). $\square$

---

<a id="lemma-2-2"></a>
**Lemma 2.2 (Unused-Pair Cross Expectation).** *For any fixed unitaries $U_0, V_0 \in U(d)$ and $U, V \sim \mathrm{Haar}(SU(d))$:*
$$
\mathbb{E}_V\big[|U_0 V\rangle\langle V U_0|\big] \;=\; \frac{1}{d^2}\,(U_0^* \otimes U_0),
\qquad
\mathbb{E}_U\big[|U V_0\rangle\langle V_0 U|\big] \;=\; \frac{1}{d^2}\,(V_0^T \otimes V_0^\dagger).
$$
*Consequently, for any block-PSD operator $\rho = \begin{pmatrix} \rho_{00} & \rho_{01} \\ \rho_{10} & \rho_{11} \end{pmatrix} \succeq 0$ independent of $V$ (resp. $U$),*
$$
\big|\mathbb{E}_V \langle V U_0 | \rho_{01} | U_0 V \rangle\big| \;\le\; \frac{\operatorname{Tr}\rho}{2 d^2},
\qquad
\big|\mathbb{E}_U \langle V_0 U | \rho_{01} | U V_0 \rangle\big| \;\le\; \frac{\operatorname{Tr}\rho}{2 d^2}.
$$

*Proof.* Entrywise, $(|U_0 V\rangle\langle V U_0|)_{(a,b),(c,e)} = d^{-1}\sum_{x,y} (U_0)_{bx} V_{xa} V^*_{ey} (U_0)^*_{yc}$. Applying $\mathbb{E}_V[V_{xa} V^*_{ey}] = d^{-1}\delta_{xe}\delta_{ay}$ gives $d^{-2}(U_0)^*_{ac}(U_0)_{be} = d^{-2}(U_0^* \otimes U_0)_{(a,b),(c,e)}$. Similarly, $\mathbb{E}_U[U_{bx} U^*_{yc}] = d^{-1}\delta_{by}\delta_{xc}$ gives $d^{-2}(V_0)_{ca}(V_0)^*_{eb} = d^{-2}(V_0^T \otimes V_0^\dagger)_{(a,b),(c,e)}$. Both matrices are unitary (operator norm $1$). Writing $\rho_{01} = \rho_{00}^{1/2} K \rho_{11}^{1/2}$ with $\|K\|_\infty \le 1$, Hölder's inequality gives $\|\rho_{01}\|_1 \le \sqrt{\operatorname{Tr}\rho_{00}\operatorname{Tr}\rho_{11}} \le \frac{1}{2}\operatorname{Tr}\rho$. $\square$

---

<a id="lemma-2-3"></a>
**Lemma 2.3 (Log-Free Asymmetric Gram Matrix Concentration).** *Let $d \ge 2$ and let $r_A, r_B \ge 1$ satisfy $r_A r_B \le d^2$. Sample $U_1, \dots, U_{r_A}, V_1, \dots, V_{r_B} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$. Let $S_0, S_1 \in \mathbb{C}^{d^2 \times r_A r_B}$ have columns $|V_j U_i\rangle$ and $|U_i V_j\rangle$, respectively, and let $S \in \mathbb{C}^{2d^2 \times r_A r_B}$ have columns $|s_{ij}\rangle := \frac{1}{\sqrt{2}}(|0\rangle|V_j U_i\rangle + |1\rangle|U_i V_j\rangle)$. Let $G_V \in \mathbb{C}^{r_B \times r_B}$ have entries $(G_V)_{jl} := \langle V_j | V_l \rangle = \frac{1}{d}\operatorname{Tr}(V_j^\dagger V_l)$ (and analogously $G_U \in \mathbb{C}^{r_A \times r_A}$). Then there exist absolute constants $C_{\mathrm{Gram}}, C', c' > 0$ such that:*
1. $\mathbb{E}\|G_V - I\|_\infty \le C_{\mathrm{Gram}}\!\left(\dfrac{\sqrt{r_B}}{d} + \dfrac{r_B}{d^2}\right)$, *and for all $u > 0$,*
   $$
   \Pr\!\left[\|G_V - I\|_\infty \ge C'\!\left(\frac{\sqrt{r_B}}{d} + \frac{r_B}{d^2}\right) + u\right] \;\le\; 2\exp\!\big(-c' d^2 \min(u, u^2)\big).
   $$
2. *For every $K \in \{S_0, S_1, S\}$,*
   $$
   \mathbb{E}\|K^\dagger K - I\|_\infty \;\le\; C_{\mathrm{Gram}}\!\left(\frac{\sqrt{r_A r_B}}{d} + \frac{r_A r_B}{d^2}\right).
   $$

*Proof.* Equip $SU(d)^m$ with the $L^2$ Hilbert–Schmidt metric $d_2(X, Y) := \big(\sum_{a=1}^m \|X_a - Y_a\|_F^2\big)^{1/2}$. Because the Killing form on $\mathfrak{su}(d)$ is $B(X, Y) = -2d\langle X, Y\rangle_{\mathrm{HS}}$, the bi-invariant Ricci curvature is $\mathrm{Ric} = -\frac{1}{4} B = \frac{d}{2} g_{\mathrm{HS}}$ for all $d \ge 2$. By Bakry–Émery, tensorization of the log-Sobolev inequality, and chordal $\le$ geodesic distance (Meckes, *The Random Matrix Theory of the Classical Compact Groups*, 2019, Thm. 5.17), every $L$-Lipschitz function $f : SU(d)^m \to \mathbb{R}$ satisfies
$$
\Pr\!\big[|f(X) - \mathbb{E}f(X)| \ge t\big] \;\le\; 2\exp\!\left(-\frac{c_M d\, t^2}{L^2}\right) \qquad \text{with } c_M = \frac{1}{4}.
\tag{2.2}
$$
*(Check: $\mathrm{Ent}(g^2) \le \frac{4}{d}\mathbb{E}|\nabla g|^2$ yields $\mathbb{E}[e^{\lambda(f-\mathbb{E}f)}] \le e^{\lambda^2 L^2/d}$ and tail $2e^{-dt^2/(4L^2)}$.)*

*Proof of (1).* For fixed unit $\beta \in \mathbb{C}^{r_B}$, set $f_\beta(V) := d^{-1/2}\big\|\sum_{j=1}^{r_B} \beta_j V_j\big\|_F = \sqrt{\beta^\dagger G_V \beta} \ge 0$. By triangle and Cauchy–Schwarz inequalities, $f_\beta$ is $d^{-1/2}$-Lipschitz on $SU(d)^{r_B}$, so $\Pr[|f_\beta - \mathbb{E}f_\beta| \ge t] \le 2 e^{-c_M d^2 t^2}$. Hence $\operatorname{Var}(f_\beta) = \int_0^\infty 2t \Pr[|f_\beta - \mathbb{E}f_\beta| \ge t]\,dt \le \frac{2}{c_M d^2} \le \frac{4}{c_M d^2}$. Since $\mathbb{E}[f_\beta^2] = 1$, Jensen gives $\mathbb{E}f_\beta \in [0, 1]$, and therefore (including for $d \in \{2, 3\}$, where $\frac{4}{c_M d^2} > 1$)
$$
|\mathbb{E}f_\beta - 1| \;=\; 1 - \mathbb{E}f_\beta \;\le\; 1 - (\mathbb{E}f_\beta)^2 \;=\; \operatorname{Var}(f_\beta) \;\le\; \frac{4}{c_M d^2}.
$$
Take a $1/4$-net $\mathcal{N} \subset S^{2r_B - 1}$ of size $|\mathcal{N}| \le (1 + 8)^{2r_B} = 9^{2r_B}$. Every Hermitian $H$ obeys $\|H\|_\infty \le 2\max_{\beta \in \mathcal{N}} |\beta^\dagger H \beta|$ (as $|u^\dagger H u - v^\dagger H v| = |\Re((u-v)^\dagger H(u+v))| \le \frac{1}{2}\|H\|_\infty$). Using $|f_\beta^2 - 1| \le 2|f_\beta - 1| + |f_\beta - 1|^2$ and a union bound over $\mathcal{N}$ yields both the tail bound and (by integrating the tail) the expectation bound in (1).

*Proof of (2).* First observe the exact distributional symmetry between $S_0^\dagger S_0$ and $S_1^\dagger S_1$: since $(U_i, V_j) \stackrel{d}{=} (U_i^\dagger, V_j^\dagger)$ and
$$
\langle U_i^\dagger V_j^\dagger | U_k^\dagger V_l^\dagger \rangle \;=\; \frac{1}{d}\operatorname{Tr}(V_l^\dagger V_j U_i U_k^\dagger) \;=\; \langle V_l U_k | V_j U_i \rangle \;=\; (S_0^\dagger S_0)^T_{(i,j),(k,l)},
$$
the Gram matrices $S_1^\dagger S_1$ and $S_0^\dagger S_0$ have the **exact same eigenvalue distribution** for every $(r_A, r_B)$. Moreover, swapping $(U, r_A) \leftrightarrow (V, r_B)$ maps $S_0$ to $S_1$ (and hence preserves the distribution of $\|S_0^\dagger S_0 - I\|_\infty = \|S_1^\dagger S_1 - I\|_\infty$ in law). We may therefore assume without loss of generality that $r_B \le r_A$; since $r_A r_B \le d^2$, this implies $r_B \le d$.

Define $K_V := \max_{\|\beta\|_2 = \|x\|_2 = \|y\|_2 = 1} \Re\langle x|\sum_{j=1}^{r_B} \beta_j V_j |y\rangle$. For fixed unit $\beta, x, y$, $g(V) := \Re\langle x|\sum_j \beta_j V_j|y\rangle$ has $\mathbb{E}[g] = 0$ and is $1$-Lipschitz on $SU(d)^{r_B}$. Taking $1/6$-nets on $S^{2r_B - 1}, S^{2d - 1}, S^{2d - 1}$ (total size $\le 13^{2r_B + 4d} \le 13^{6d}$), trilinearity gives $K_V \le 2\max_{\text{net}} g$. Choosing $C_0 > 0$ with $c_M (C_0/2)^2 \ge 6\ln 13 + 2$ yields $\Pr[K_V > C_0] \le 2 e^{-2d}$.

Condition on $\mathcal{G}_V := \{K_V \le C_0\}$. For any fixed $W = (w_{ij}) \in \mathbb{C}^{r_A \times r_B}$ with $\|W\|_F = 1$ (rows $w_i$), set $B_i := \sum_{j=1}^{r_B} w_{ij} V_j$ (satisfying $\|B_i\|_\infty \le C_0 \|w_i\|_2$) and $h_W(U) := d^{-1/2}\big\|\sum_{i=1}^{r_A} B_i U_i\big\|_F = \sqrt{\operatorname{vec}(W)^\dagger (S_0^\dagger S_0)\operatorname{vec}(W)}$. Then
$$
|h_W(U) - h_W(U')| \;\le\; \frac{1}{\sqrt{d}}\sum_{i=1}^{r_A} \|B_i\|_\infty \|U_i - U'_i\|_F \;\le\; \frac{C_0}{\sqrt{d}}\sum_{i=1}^{r_A} \|w_i\|_2 \|U_i - U'_i\|_F \;\le\; \frac{C_0}{\sqrt{d}}\,d_2(U, U').
$$
Moreover, $\mathbb{E}_U[h_W(U)^2] = \sum_{i=1}^{r_A} w_i^\dagger G_V w_i$ (so $|\mathbb{E}_U[h_W^2] - 1| \le \|G_V - I\|_\infty$ and $\mathbb{E}_U h_W \le \sqrt{\|G_V\|_\infty}$) and $\operatorname{Var}_U(h_W) \le \frac{4 C_0^2}{c_M d^2}$. Taking a $1/4$-net $\mathcal{N}_W \subset S^{2 r_A r_B - 1}$ of size $\le 9^{2 r_A r_B}$ and applying (2.2) on $SU(d)^{r_A}$ gives
$$
\Pr_U\!\left[\max_{W \in \mathcal{N}_W} |h_W(U) - \mathbb{E}_U h_W| \ge s \,\middle|\, V \in \mathcal{G}_V\right] \;\le\; 2\cdot 9^{2 r_A r_B}\exp\!\left(-\frac{c_M d^2 s^2}{C_0^2}\right).
$$
Using $|h_W^2 - 1| \le 2\sqrt{\|G_V\|_\infty}\,|h_W - \mathbb{E}_U h_W| + |h_W - \mathbb{E}_U h_W|^2 + \frac{4C_0^2}{c_M d^2} + \|G_V - I\|_\infty$, integrating over $s$, taking $\mathbb{E}_V$ (with $\mathbb{E}\sqrt{\|G_V\|_\infty} \le \sqrt{\mathbb{E}\|G_V\|_\infty} = O(1)$ by Part (1)), and adding $\Pr[V \notin \mathcal{G}_V]\cdot r_A r_B \le 2 d^2 e^{-2d} \le \frac{16 e^{-4}}{d} = O(\sqrt{r_A r_B}/d)$ proves (2) for $S_0$ and hence (by the symmetry above) for $S_1$. Finally, $S^\dagger S = \frac{1}{2}(S_0^\dagger S_0 + S_1^\dagger S_1)$, so the triangle inequality proves (2) for $S$. $\square$

---

<a id="lemma-2-4"></a>
**Lemma 2.4 (Pairwise Monogamy for Random Unitary Subspaces).** *Let $d \ge 2$, $1 \le r \le d^2$, and $V_1, \dots, V_r \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$. Put $\Pi_V := \sum_{j=1}^r |V_j\rangle\langle V_j|$ on $\mathbb{C}^d \otimes \mathbb{C}^d$. For any integer $k \ge 1$, consider $\sum_{a=1}^k (\Pi_V)_{R A_a}$ on $R \otimes A_1 \otimes \cdots \otimes A_k$ ($\dim R = \dim A_a = d$). Fix an absolute constant $c_1 \in (0, 1]$ small enough that $C'(\sqrt{c_1} + c_1) \le \frac{1}{4}$ in Lemma 2.3(1), and put $c'' := c'/16 > 0$. Then for every $1 \le r \le c_1 d^2$, $\Pr[\|G_V - I_r\|_\infty > \frac{1}{2}] \le 2 e^{-c'' d^2}$, and there exists an absolute constant $C_{\mathrm{mon}} > 0$ such that*
$$
\Phi(k, r, d) \;:=\; \mathbb{E}_V \left\|\sum_{a=1}^k (\Pi_V)_{R A_a}\right\|_\infty \;\le\; \frac{3}{2} + C_{\mathrm{mon}}\,(k - 1)\,\frac{\sqrt{r \ln(2 r d)}}{d} + 2 k r\, e^{-c'' d^2}.
$$

*Proof.* First note that for **any** $k \ge 1$ orthogonal projectors $P_1, \dots, P_k$ on a Hilbert space, letting $|\Psi\rangle$ be a unit eigenvector of $H = \sum_{a=1}^k P_a$ with eigenvalue $\lambda = \|H\|_\infty$ (trivial if $\lambda = 0$),
$$
\lambda^2 \;=\; \|H|\Psi\rangle\|_2^2 \;=\; \sum_{a=1}^k \|P_a|\Psi\rangle\|_2^2 + \sum_{a \ne b} \langle P_a\Psi | P_a P_b | P_b\Psi\rangle \;\le\; \lambda + \max_{a \ne b}\|P_a P_b\|_\infty \sum_{a \ne b} \|P_a\Psi\|_2\|P_b\Psi\|_2.
$$
By Cauchy–Schwarz, $\sum_{a \ne b} x_a x_b = (\sum_a x_a)^2 - \sum_a x_a^2 \le (k - 1)\sum_a x_a^2 = (k - 1)\lambda$. Dividing by $\lambda$ yields the general pairwise projector inequality
$$
\left\|\sum_{a=1}^k P_a\right\|_\infty \;\le\; 1 + (k - 1)\max_{a \ne b}\|P_a P_b\|_\infty.
\tag{2.3}
$$

Now let $P_V$ be the orthogonal projector onto $\operatorname{span}\{|V_1\rangle, \dots, |V_r\rangle\}$, and set $\mathcal{E} := \{\|G_V - I_r\|_\infty \le \frac{1}{2}\}$. Setting $u = \frac{1}{4}$ in Lemma 2.3(1) gives $\Pr[\mathcal{E}^c] \le 2 e^{-c' d^2 / 16} = 2 e^{-c'' d^2}$ whenever $r \le c_1 d^2$. On $\mathcal{E}^c$, trivially $\|\sum_{a=1}^k (\Pi_V)_{R A_a}\|_\infty \le k r$.

On $\mathcal{E}$, $\frac{1}{2} P_V \preceq \Pi_V \preceq \frac{3}{2} P_V$. Define $T : \mathbb{C}^r \otimes \mathbb{C}^d \to R \otimes A_1 \otimes A_2$ by $T(|j\rangle \otimes |\alpha_j\rangle) := |V_j\rangle_{R A_1} |\alpha_j\rangle_{A_2}$, so $T^\dagger T = G_V \otimes I_{A_2}$. Every unit vector $|u\rangle \in \operatorname{im}((P_V)_{R A_1})$ can be written $|u\rangle = T|\alpha\rangle$ with $\|\alpha\|_2^2 \le \lambda_{\min}(G_V)^{-1} \le 2$. A direct contraction gives $\langle V_l|_{R A_2}(|V_j\rangle_{R A_1}|\alpha_j\rangle_{A_2}) = \frac{1}{d}(V_j V_l^\dagger |\alpha_j\rangle)_{A_1}$, so
$$
M \;:=\; T^\dagger (\Pi_V)_{R A_2} T \;=\; \frac{1}{d^2}\sum_{j,k,l=1}^r |k\rangle\langle j| \otimes (V_l V_k^\dagger V_j V_l^\dagger),
$$
and on $\mathcal{E}$, $\langle u|(P_V)_{R A_2}|u\rangle \le 2\langle\alpha|M|\alpha\rangle \le 4\|M\|_\infty$, giving $\|(P_V)_{R A_1}(P_V)_{R A_2}\|_\infty \le 2\sqrt{\|M\|_\infty}$. By (2.3) and $\Pi_V \preceq \frac{3}{2} P_V$,
$$
\mathbf{1}_{\mathcal{E}}\left\|\sum_{a=1}^k (\Pi_V)_{R A_a}\right\|_\infty \;\le\; \frac{3}{2} + 3(k - 1)\sqrt{\|M\|_\infty}.
$$

We bound $\mathbb{E}_V \|M\|_\infty$ unconditionally (then apply Jensen $\mathbb{E}\sqrt{\|M\|_\infty} \le \sqrt{\mathbb{E}\|M\|_\infty}$). Split $M$ into four sums:
- $j = k$: $\frac{r}{d^2} I_{rd}$, norm $\frac{r}{d^2}$.
- $j \ne k, l = k$: $N_1 := \frac{1}{d^2}\sum_{j \ne k} |k\rangle\langle j| \otimes V_j V_k^\dagger$. Since every block is unitary, $|\langle\beta|N_1|\alpha\rangle| \le \frac{1}{d^2}\sum_{j \ne k}\|\beta_k\|_2\|\alpha_j\|_2 \le \frac{r-1}{d^2}\|\beta\|_2\|\alpha\|_2$, so $\|N_1\|_\infty \le \frac{r-1}{d^2}$.
- $j \ne k, l = j$: identical matrix $N_1$, norm $\le \frac{r-1}{d^2}$.
- Pairwise distinct $(j, k, l)$: $M_{\mathrm{dist}} := \frac{1}{d^2}\sum_{\text{distinct } j,k,l} |k\rangle\langle j| \otimes V_l V_k^\dagger V_j V_l^\dagger$.

Decouple $l$ from $(j, k)$ via a uniform random partition $[r] = S_1 \sqcup S_2$ (each element placed independently with probability $1/2$). Every distinct triple satisfies $\Pr[j, k \in S_1,\, l \in S_2] = 1/8$, so by Jensen's inequality,
$$
\mathbb{E}_V \|M_{\mathrm{dist}}\|_\infty \;\le\; \frac{8}{d^2}\,\mathbb{E}_{S_1, S_2}\,\mathbb{E}_{V_{S_1}}\,\mathbb{E}_{V_{S_2}}\!\left\|\sum_{l \in S_2} W_l\right\|_\infty,
$$
where for fixed $(S_1, S_2)$ and $V_{S_1}$ (assuming $|S_1| \ge 2, |S_2| \ge 1$; else the sum is $0$),
$$
A \;:=\; \sum_{\substack{j,k \in S_1 \\ j \ne k}} |k\rangle\langle j| \otimes V_k^\dagger V_j \;=\; K^\dagger K - I_{|S_1|d},
\qquad
W_l \;:=\; (I_{S_1} \otimes V_l)\,A\,(I_{S_1} \otimes V_l^\dagger),
$$
with $K = [V_j]_{j \in S_1} : \mathbb{C}^{|S_1|d} \to \mathbb{C}^d$. Observe that $K K^\dagger = |S_1| I_d \implies (K^\dagger K)^2 = |S_1| K^\dagger K \implies A^2 = (|S_1| - 2) K^\dagger K + I_{|S_1|d}$. Thus $A$ is Hermitian with eigenvalues $\{|S_1| - 1, -1\}$, so $\|W_l\|_\infty = \|A\|_\infty \le r$. Taking $\mathbb{E}_{V_l \sim \mathrm{Haar}(SU(d))}$ (using $\mathbb{E}[V_l X V_l^\dagger] = \frac{\operatorname{Tr} X}{d} I_d$):
- **Mean:** $\mathbb{E}_{V_l}[W_l] = (G_{V, S_1} - I_{S_1}) \otimes I_d$, so $\big\|\sum_{l \in S_2}\mathbb{E}_{V_l}[W_l]\big\|_\infty \le r\|G_V - I_r\|_\infty$.
- **Centered summands:** $\tilde{W}_l := W_l - \mathbb{E}_{V_l}[W_l]$ satisfies $\|\tilde{W}_l\|_\infty \le 2(|S_1| - 1) \le 2r$ and
  $$
  \mathbb{E}_{V_l}[\tilde{W}_l^2] \;\preceq\; \mathbb{E}_{V_l}[W_l^2] \;=\; (|S_1| - 2)(G_{V, S_1} \otimes I_d) + I_{|S_1|d}
  \;\implies\;
  \left\|\sum_{l \in S_2}\mathbb{E}_{V_l}[\tilde{W}_l^2]\right\|_\infty \;\le\; r\big(r\|G_V\|_\infty + 1\big).
  $$

Separating the mean via the triangle inequality, $\big\|\sum_{l \in S_2} W_l\big\|_\infty \le r\|G_V - I_r\|_\infty + \big\|\sum_{l \in S_2} \tilde{W}_l\big\|_\infty$, and applying Tropp's Matrix Bernstein expectation bound (2015, Thm. 6.1.1) to the Hermitian sum in dimension $D' = |S_1|d \le rd$:
$$
\mathbb{E}_{V_{S_2}}\!\left\|\sum_{l \in S_2} \tilde{W}_l\right\|_\infty \;\le\; \sqrt{2 r\big(r\|G_V\|_\infty + 1\big)\ln(2 r d)} + \frac{2r}{3}\ln(2 r d).
$$
Multiplying by $8/d^2$ and taking $\mathbb{E}_{V_{S_1}}$ (using Lemma 2.3(1) and $r \le c_1 d^2 \le d^2$: $\frac{8r}{d^2}\mathbb{E}\|G_V - I_r\|_\infty = O(r/d^2)$ and $\mathbb{E}\|G_V\|_\infty \le 1 + C_{\mathrm{Gram}}(\sqrt{c_1} + c_1) = O(1)$) gives $\mathbb{E}_V \|M\|_\infty = O\!\big(\frac{r\ln(2rd)}{d^2}\big)$. $\square$

---

<a id="lemma-2-5"></a>
**Lemma 2.5 (Linear Young-Lattice Unitary dSAR Bound).** *For $d \ge 2$ and $n \ge 0$, let $F_{\mathrm{dSAR}}(n) := \sup_{\mathcal{P}} \mathbb{E}_{V \sim \mathrm{Haar}(SU(d))}\langle V | (\mathrm{id} \otimes \mathcal{P}_V)(\Pi^{\Phi^+}) | V \rangle$ be the optimal average entanglement fidelity of an adaptive deterministic $n \to 1$ unitary storage-and-retrieval comb. Then (using Bisio et al. [`arXiv:0903.0543`](https://arxiv.org/abs/0903.0543); see [`06-depth-parallel-and-dPBT-tightness.md`](06-depth-parallel-and-dPBT-tightness.md#2-non-asymptotic-converses-for-unitary-dsar-and-dpbt) for the full derivation including the self-contained adaptive-to-parallel twirl proof and 1-bit $|\mathrm{abort}\rangle$-flag completion for subnormalized combs):*
$$
F_{\mathrm{dSAR}}(n) \;\le\; \min\!\left(1,\; \frac{n + 1}{d^2}\right),
$$
*with equality for $n + 1 \le d$ (Yoshida et al. [`arXiv:2408.11902`](https://arxiv.org/abs/2408.11902)). The same upper bound applies to every trace-non-increasing adaptive $n \to 1$ unitary SAR comb.*

*Proof sketch (self-contained combinatorics).* By Bisio et al. (2010) and Yang–Renner–Chiribella ([`arXiv:2007.10363`](https://arxiv.org/abs/2007.10363), App. B, Eqs. (B5)–(B14)), $F_{\mathrm{dSAR}}(n) = \frac{1}{d^2}\|P_{\le d} U_n P_{\le d}\|_\infty^2$, where $U_k : \mathbb{C}[\mathcal{P}_k] \to \mathbb{C}[\mathcal{P}_{k+1}]$ is the Young-lattice up-operator $U_k|\lambda\rangle = \sum_{\mu = \lambda + \square}|\mu\rangle$, $D_{k+1} = U_k^\dagger$, and $P_{\le d}$ projects onto partitions with at most $d$ rows. Stanley's commutation relation $D_{k+1} U_k - U_{k-1} D_k = I_{\mathcal{P}_k}$ gives $\|U_k\|_\infty^2 = \|D_{k+1} U_k\|_\infty = \|U_{k-1} D_k\|_\infty + 1 = \|U_{k-1}\|_\infty^2 + 1$, hence $\|U_n\|_\infty^2 = n + 1$ by induction from $\|U_0\|_\infty^2 = 1$, and $\|P_{\le d} U_n P_{\le d}\|_\infty^2 \le n + 1$. For any subnormalized adaptive comb, attach a 1-bit orthogonal flag $\{|\mathrm{ok}\rangle, |\mathrm{abort}\rangle\}$ routing every step's trace defect to $|\mathrm{abort}\rangle$ (which feeds dummy $|0\rangle$ to remaining oracle calls and outputs $I_F/d$ on retrieval), increasing $\langle V|J(\mathcal{P}_V)|V\rangle$ pointwise. $\square$

---

<a id="3-log-free-bisio-free-unrestricted-lower-bound"></a>
## 3. Log-Free, Bisio-Free $\Omega((1/2-\varepsilon)^3 d)$ Lower Bound (**ASB-10**)

The one-sided birthday-breaking bounds ([§4](#4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs)) sample $\mathbf{s}_A$ without replacement, incurring the one-sided birthday cost $q_A(q_A - 1)/(2r_A)$ and restricting the symmetric exponent to $2/3$. Below we sample **both** $\mathbf{s}_A$ and $\mathbf{s}_B$ **with replacement** and jump directly to **log-free, Bisio-free $\Omega(d)$** using four elementary ingredients:
1. **Multi-call $P_\perp$ right-factor Haar twirl (Lemma 3.1):** inserting $P_{\perp, c} = I - \Pi^{\Phi^+}_{R A_I(c)}$ before all $m$ calls to $U \sim \mathrm{Haar}(SU(d))$ pushes fidelity with any $|WU\rangle_{RF}$ down to $\frac{m^3 2^m m!}{d^2}\|\Psi_0\|_2^2$ ($2 \le m \le \lfloor d/2\rfloor$).
2. **Simultaneous BBBV hybrid (Lemma 3.2):** left-to-right telescoping removes all $P_{\perp, c}$ simultaneously across any finite family $\{V_j\}_{j\in J}$ paying $\|G_{V, J}\|_\infty$ rather than $|J|$.
3. **Singleton-shelving self-bounding bootstrap (Lemma 3.3):** causal independence of multiplicities plus shelving only singleton slots bounds $X_A = \mathbb{E}\sum_{a=1}^{q_A} \alpha_a$ using pure Bell-projector monogamy $1 + (q_A - 1)/d$ (no random unitaries, no Lemma 2.4).
4. **Exact Poisson–factorial cancellation (Theorem 3.4):** the $m!$ from Lemma 3.1 cancels $\frac{1}{m!}$ in $\mathbb{E}[\#\{i : m_i = m\}] \le r_A \frac{(q_A/r_A)^m}{m!}$ identically.

---

<a id="lemma-3-1"></a>
### 3.1 Lemma 3.1 (Multi-Call $P_\perp$ Right-Factor Haar Twirl)

**Lemma 3.1.** *Let $d \ge 4$ and let $2 \le m \le \lfloor d/2 \rfloor$ be an integer. Let $\mathcal{H}_R, \mathcal{H}_F, \mathcal{H}_{A_I(c)}, \mathcal{H}_{A_O(c)} \cong \mathbb{C}^d$ ($c = 1, \dots, m$), and let $\mathcal{H}_{M_0}, \dots, \mathcal{H}_{M_m}$ be arbitrary finite-dimensional Hilbert spaces. Let $|\Psi_0\rangle \in \mathcal{H}_R \otimes \mathcal{H}_{A_I(1)} \otimes \mathcal{H}_{M_0}$ be any vector, and let*
$$
G_c : \mathcal{H}_{A_O(c)} \otimes \mathcal{H}_{M_{c-1}} \to \mathcal{H}_{A_I(c+1)} \otimes \mathcal{H}_{M_c} \quad (1 \le c \le m - 1),
\qquad
G_m : \mathcal{H}_{A_O(m)} \otimes \mathcal{H}_{M_{m-1}} \to \mathcal{H}_F \otimes \mathcal{H}_{M_m}
$$
*be arbitrary contractions ($\|G_c\|_\infty \le 1$). Set $P_c := \Pi^{\Phi^+}_{R A_I(c)} \otimes I_{M_{c-1}}$ and $P_{\perp, c} := I - P_c$. For $U \in U(d)$, define*
$$
|\Psi_{\mathrm{never}}(U)\rangle \;:=\; (I_R \otimes G_m)(I_R \otimes U_m \otimes I_{M_{m-1}}) P_{\perp, m} \cdots (I_R \otimes G_1)(I_R \otimes U_1 \otimes I_{M_0}) P_{\perp, 1} |\Psi_0\rangle,
$$
*where $U_c : A_I(c) \to A_O(c)$ acts as $U$. Then for every fixed unitary $W \in U(d)$ (independent of $U$),*
$$
\mathbb{E}_{U \sim \mathrm{Haar}(SU(d))}\Big\|\langle W U |_{RF}\, |\Psi_{\mathrm{never}}(U)\rangle\Big\|_2^2 \;\le\; \frac{C(m)}{d^2}\,\|\Psi_0\|_2^2,
\qquad C(m) := m^3\, 2^m\, m!.
\tag{3.1}
$$
*(More sharply, for all $1 \le m < d$, the LHS is at most $\left[\frac{m!\, d^{m-1}}{(d - \frac{m}{d-m+1}) d_{(m)}} + \frac{1}{1 - (m-1)/d}\frac{m!\, d^{m-3}}{d_{(m-1)}}\sum_{c=1}^{m-1}(m-c)^2\right]\|\Psi_0\|_2^2$. Note the range $2 \le m \le \lfloor d/2 \rfloor$ is empty for $d \in \{2, 3\}$.)*

*Proof.* **Step 1 (Reduction to $U(d)$ and $W = I_d$).** Under a global phase $U \mapsto e^{i\theta} U$, $\langle W U|_{RF}|\Psi_{\mathrm{never}}(U)\rangle$ acquires $e^{i(m-1)\theta}$, leaving its squared norm invariant; hence $\mathbb{E}_{SU(d)} = \mathbb{E}_{U(d)}$. Since $|WU\rangle_{RF} = (I_R \otimes W_F)|U\rangle_{RF}$, replacing $G_m$ by the contraction $(W_F^\dagger \otimes I_{M_m}) G_m$ reduces to $W = I_d$.

**Step 2 (Operator-trace representation and Frobenius bound).** Set $V := \mathbb{C}^d$, $\mathcal{W} := V^{\otimes m} \otimes V^*$, and $\pi(U) := U^{\otimes m} \otimes U^* \in U(\mathcal{W})$, with matrix entries $\pi(U)_{(\mathbf{a}, f), (\mathbf{i}, r)} = U_{a_1 i_1}\cdots U_{a_m i_m} U^*_{f r}$. For each $s \in \{1, \dots, m - 1\}$ and $a_s, i_{s+1} \in [d]$, define
$$
K_s(a_s) : M_{s-1} \to A_I(s+1) M_s,\quad K_s(a_s)|v\rangle := G_s(|a_s\rangle \otimes |v\rangle),
$$
$$
L_s(a_s, i_{s+1}) := \langle i_{s+1}|_{A_I(s+1)} K_s(a_s) : M_{s-1} \to M_s,
\qquad
Q_s(a_s, i_{s+1}) := (I_R \otimes \langle i_{s+1}|) P_{\perp, s+1} (I_R \otimes K_s(a_s)),
$$
and $K_m(a_m) : M_{m-1} \to F M_m$ by $K_m(a_m)|v\rangle := G_m(|a_m\rangle \otimes |v\rangle)$. Because $\|G_s\|_\infty \le 1$ and $P_{\perp, s+1} \preceq I$, for every fixed $a_s \in [d]$:
$$
K_s(a_s)^\dagger K_s(a_s) \preceq I_{M_{s-1}},
\qquad
\sum_{i_{s+1}=1}^d L_s(a_s, i_{s+1})^\dagger L_s(a_s, i_{s+1}) \preceq I_{M_{s-1}},
\qquad
\sum_{i_{s+1}=1}^d Q_s(a_s, i_{s+1})^\dagger Q_s(a_s, i_{s+1}) \preceq I_{R M_{s-1}}.
\tag{3.2}
$$
For each orthonormal basis vector $|m_m\rangle$ of $\mathcal{H}_{M_m}$, define the fixed operator $T_{m_m} \in \mathcal{L}(\mathcal{W})$ with matrix entries
$$
(T_{m_m})_{(\mathbf{i}, r), (\mathbf{a}, f)} \;:=\; \langle r|_R \langle f, m_m|_{F M_m}\,(I_R \otimes K_m(a_m))\, Q_{m-1}(a_{m-1}, i_m)\cdots Q_1(a_1, i_2)\,(I_R \otimes \langle i_1|_{A_I(1)}) P_{\perp, 1} |\Psi_0\rangle.
$$
Since $\langle U|_{RF} = d^{-1/2}\sum_{r,f} U^*_{fr} \langle r, f|$, expanding every $U_c$ gives
$$
\langle m_m|\langle U|_{RF}|\Psi_{\mathrm{never}}(U)\rangle \;=\; \frac{1}{\sqrt{d}}\,\operatorname{Tr}\!\big(\pi(U)\, T_{m_m}\big).
$$
Recursively summing squared norms from $s = m$ down to $s = 1$ using (3.2) (each sum over $a_s \in [d]$ gives a factor $d$; each sum over $i_s \in [d]$ is contractive) yields
$$
\sum_{m_m} \|T_{m_m}\|_F^2 \;\le\; d^m \|P_{\perp, 1}|\Psi_0\rangle\|_2^2 \;\le\; d^m \|\Psi_0\|_2^2.
\tag{3.3}
$$

**Step 3 (Schur–Weyl / dual Pieri decomposition and Schur orthogonality).** Since $1 \le m < d$, Schur–Weyl duality gives $V^{\otimes m} \cong \bigoplus_{\lambda \vdash m} V_\lambda \otimes S^\lambda$ (every $\lambda \vdash m$ satisfies $\ell(\lambda) \le m < d$, with $\dim S^\lambda = f^\lambda$). By the dual Pieri rule, tensoring $V_\lambda$ (highest weight $(\lambda_1, \dots, \lambda_{d-1}, 0)$) with $V^* = V_{(0,\dots,0,-1)}$ decomposes multiplicity-free into:
- **Contracted irreps** $V_\mu$ for $\mu = \lambda - \square \vdash m - 1$ (last entry $0$), and
- One **traceless irrep** $V_{(\lambda; -1)}$ of highest weight $(\lambda_1, \dots, \lambda_{d-1}, -1)$ (last entry $-1$).

All these $U(d)$ irreps are pairwise non-isomorphic. Writing $\mathcal{W} = \bigoplus_\alpha V_\alpha \otimes \mathbb{C}^{n_\alpha}$, the multiplicities are $n_{(\lambda; -1)} = f^\lambda$ ($\lambda \vdash m$) and $n_\mu = \sum_{\lambda = \mu + \square} f^\lambda = \dim(\operatorname{Ind}_{S_{m-1}}^{S_m} S^\mu) = m f^\mu$ ($\mu \vdash m - 1$).

Let $\Pi_\alpha \in \mathcal{L}(\mathcal{W})$ denote the orthogonal projector onto $V_\alpha \otimes \mathbb{C}^{n_\alpha}$. For any (possibly non-Hermitian) $X \in \mathcal{L}(\mathcal{W})$, writing $\Pi_\alpha X \Pi_\alpha = \sum_{k,l=1}^{n_\alpha} X_\alpha^{(k,l)} \otimes |k\rangle\langle l|$, Peter–Weyl orthogonality $\mathbb{E}_U[\pi_\alpha(U)_{pq}\overline{\pi_\beta(U)_{rs}}] = \frac{\delta_{\alpha\beta}}{\dim V_\alpha}\delta_{pr}\delta_{qs}$ and Cauchy–Schwarz over $k \in [n_\alpha]$ give
$$
\mathbb{E}_U\big|\operatorname{Tr}(\pi(U) X)\big|^2
\;=\; \sum_\alpha \frac{1}{\dim V_\alpha}\left\|\sum_{k=1}^{n_\alpha} X_\alpha^{(k,k)}\right\|_F^2
\;\le\; \sum_\alpha \frac{n_\alpha}{\dim V_\alpha}\sum_{k=1}^{n_\alpha}\|X_\alpha^{(k,k)}\|_F^2
\;\le\; \sum_\alpha \frac{n_\alpha}{\dim V_\alpha}\,\|\Pi_\alpha X\|_F^2.
\tag{3.4}
$$
By the hook-content formula $\dim V_\nu = \frac{f^\nu}{|\nu|!}\prod_{(i,j)\in\nu}(d + j - i)$, ordering the $|\nu|$ boxes of $\nu$ as a standard Young tableau places the $t$-th box in row $i_t \le t$ and column $j_t \ge 1$, so $d + j_t - i_t \ge d - t + 1$ and hence $\dim V_\nu \ge \frac{f^\nu}{|\nu|!}\,d_{(|\nu|)}$. The factors $f^\nu$ cancel:
- For $\mu \vdash m - 1$: $\dfrac{n_\mu}{\dim V_\mu} = \dfrac{m f^\mu}{\dim V_\mu} \le \dfrac{m!}{d_{(m-1)}}$.
- For $\lambda \vdash m$: each $\mu = \lambda - (i_0, j_0)$ obeys $\frac{\dim V_\mu}{\dim V_\lambda} = \frac{m f^\mu}{f^\lambda(d + j_0 - i_0)} \le \frac{m f^\mu}{f^\lambda(d - m + 1)}$; summing via $\sum_\mu f^\mu = f^\lambda$ gives $\dim V_{(\lambda;-1)} = d\dim V_\lambda - \sum_\mu \dim V_\mu \ge \big(d - \frac{m}{d-m+1}\big)\dim V_\lambda$ (note $d - \frac{m}{d-m+1} \ge \frac{d+1}{2} > 0$), so
  $$
  \frac{n_{(\lambda;-1)}}{\dim V_{(\lambda;-1)}} \;\le\; \frac{m!}{\big(d - \frac{m}{d-m+1}\big)\,d_{(m)}}.
  $$

Set $\Pi_{\mathrm{contr}} := \sum_{\mu \vdash m-1}\Pi_\mu$. For each $c \in [m]$, the Bell projector $E_c := \Pi^{\Phi^+}_{A_c, R} \otimes I_{A_{\setminus c}}$ on $\mathcal{W}$ commutes with $\pi(U)$ (as $(U \otimes U^*)|\Phi^+\rangle = |\Phi^+\rangle$) and satisfies $\operatorname{im}(E_c) \cong V^{\otimes(m-1)} \subseteq \operatorname{im}(\Pi_{\mathrm{contr}})$. For $c \ne c'$, direct contraction gives $\langle\Phi^+|_{A_{c'}, R}(|\Phi^+\rangle_{A_c, R}|\alpha\rangle_{A_{c'}}) = \frac{1}{d}|\alpha\rangle_{A_c}$, so $\|E_c E_{c'}\|_\infty = \frac{1}{d}$. Thus for any $u_c \in \operatorname{im}(E_c)$ and $w := \sum_{c=1}^m u_c$:
$$
\|w\|_2^2 \;=\; \sum_{c=1}^m \|u_c\|_2^2 + \sum_{c \ne c'}\langle u_c | E_c E_{c'} | u_{c'}\rangle \;\ge\; \left(1 - \frac{m - 1}{d}\right)\sum_{c=1}^m \|u_c\|_2^2.
$$
By Cauchy–Schwarz, $\|w\|_2^2 = \sum_c \langle w | E_c u_c\rangle \le \sqrt{\langle w|\sum_c E_c|w\rangle}\sqrt{\sum_c \|u_c\|_2^2}$, so $\langle w|\sum_c E_c|w\rangle \ge \big(1 - \frac{m-1}{d}\big)\|w\|_2^2 > 0$ on $\mathcal{H}_{\mathrm{contr}} := \sum_{c=1}^m \operatorname{im}(E_c)$. Hence $\operatorname{im}(E_c)$ are linearly independent and $\dim\mathcal{H}_{\mathrm{contr}} = m d^{m-1} = \sum_{\mu\vdash m-1} m f^\mu \dim V_\mu = \dim\operatorname{im}(\Pi_{\mathrm{contr}})$, giving $\operatorname{im}(\Pi_{\mathrm{contr}}) = \mathcal{H}_{\mathrm{contr}}$ and
$$
\Pi_{\mathrm{contr}} \;\preceq\; \frac{1}{1 - (m - 1)/d}\sum_{c=1}^m E_c.
\tag{3.5}
$$
Combining (3.3), (3.4), and (3.5) with the $1/d$ factor from squaring $d^{-1/2}\operatorname{Tr}(\pi(U) T_{m_m})$:
$$
\mathbb{E}_U\big\|\langle U|_{RF}|\Psi_{\mathrm{never}}(U)\rangle\big\|_2^2
\;\le\; \frac{m!\, d^{m-1}}{\big(d - \frac{m}{d-m+1}\big)\,d_{(m)}}\|\Psi_0\|_2^2
\;+\; \frac{m!}{\big(1 - \frac{m-1}{d}\big)\,d\,d_{(m-1)}}\sum_{c=1}^m \sum_{m_m}\|E_c T_{m_m}\|_F^2.
\tag{3.6}
$$

**Step 4 (Exact telescoping bound on $\|E_c T_{m_m}\|_F^2$).** Fix $c \in [m]$. For $c = m$, $P_{\perp, m}$ acts immediately before $U_m$ and $K_m(a_m)$ does not touch $R$, so $E_m T_{m_m} = 0$ identically. For $1 \le c \le m - 1$, write $Q_s(a_s, i_{s+1}) = \tilde{L}_s(a_s, i_{s+1}) - R_s(a_s, i_{s+1})$, where $\tilde{L}_s := I_R \otimes L_s(a_s, i_{s+1})$ and
$$
R_s(a_s, i_{s+1}) \;:=\; (I_R \otimes \langle i_{s+1}|)\Pi^{\Phi^+}_{R A_I(s+1)}(I_R \otimes K_s(a_s))
\;=\; \frac{1}{\sqrt{d}}\,|i_{s+1}\rangle_R \otimes \Big(\langle \Phi^+|_{R A_I(s+1)}(I_R \otimes K_s(a_s))\Big).
$$
By finite telescoping (induction on $m - c$),
$$
Q_{m-1}\cdots Q_c \;=\; \tilde{L}_{m-1}\cdots \tilde{L}_c \;-\; \sum_{s=c}^{m-1} \tilde{L}_{m-1}\cdots \tilde{L}_{s+1}\, R_s\, Q_{s-1}\cdots Q_c.
$$
Set $|u_{a_{<c}; i_{<c}}\rangle := (I_R \otimes K_{c-1}(a_{c-1}))\,Q_{c-2}\cdots Q_1\,(I_R \otimes \langle i_1|_{A_I(1)}) P_{\perp, 1}|\Psi_0\rangle$ (with $|u\rangle := |\Psi_0\rangle$ for $c = 1$; by (3.2), $\sum_{a_{<c}, i_{<c}}\|u_{a_{<c}; i_{<c}}\|_2^2 \le d^{c-1}\|\Psi_0\|_2^2$). Since $\|E_c T_{m_m}\|_F^2 = \|\langle\Phi^+|_{A_c, R} T_{m_m}\|_F^2$, contract $i_c = r$ and divide by $\sqrt{d}$:
- In the leading term $\tilde{L}_{m-1}\cdots \tilde{L}_c$, no operator acts on $R$, so $\frac{1}{\sqrt{d}}\sum_r \langle r|_R (I_R \otimes \langle r|_{A_I(c)}) = \langle\Phi^+|_{R A_I(c)}$ moves past $K_m L_{m-1}\cdots L_c$ and annihilates $P_{\perp, c}|u\rangle$.
- In the $s$-th term ($c \le s \le m - 1$), $\langle r|_R (\tilde{L}_{m-1}\cdots \tilde{L}_{s+1}) R_s$ carries $\frac{1}{\sqrt{d}}\delta_{r, i_{s+1}}$, pinning $r = i_{s+1}$ (note $c + 1 \le s + 1 \le m$, so every index in $\mathbf{i}_{\setminus c}$ appears in exactly one factor) and yielding
  $$
  W_s(m_m, f; \mathbf{a}; \mathbf{i}_{\setminus c}) \;=\; \frac{1}{d}\,\langle f, m_m| K_m(a_m) L_{m-1}(a_{m-1}, i_m)\cdots L_{s+1}(a_{s+1}, i_{s+2})\,|\phi_s\rangle_{M_s},
  $$
  where $|\phi_s\rangle_{M_s} := \langle\Phi^+|_{R A_I(s+1)}(I_R \otimes K_s(a_s))\,Q_{s-1}\cdots Q_c\,(I_R \otimes \langle i_{s+1}|_{A_I(c)}) P_{\perp, c}|u_{a_{<c}; i_{<c}}\rangle$. Summing $|W_s|^2$ over $(m_m, f, a_m, i_m, \dots, i_{s+2}, a_{s+1})$ via (3.2) gives $\le d^{-2}\cdot d^{m-s}\sum\|\phi_s\|_2^2$. Dropping the contraction $\langle\Phi^+|_{R A_I(s+1)}$, summing over $a_s$ (factor $d$), over $(i_s, a_{s-1}, \dots, i_{c+1}, a_c)$ via (3.2) (factor $d^{s-c}$), over $i_{s+1} \in [d]$ ($\sum_{i_{s+1}}\|(I_R \otimes \langle i_{s+1}|)P_{\perp,c}|u\rangle\|_2^2 \le \|u\|_2^2$), and over $(a_{<c}, i_{<c})$ (factor $d^{c-1}$):
  $$
  \|W_s\|_F^2 \;\le\; \frac{d^{m-s}}{d^2}\cdot d \cdot d^{s-c} \cdot d^{c-1}\,\|\Psi_0\|_2^2 \;=\; d^{m-2}\,\|\Psi_0\|_2^2.
  $$
By Cauchy–Schwarz over the $m - c$ values of $s \in \{c, \dots, m - 1\}$,
$$
\sum_{m_m}\|E_c T_{m_m}\|_F^2 \;=\; \left\|\sum_{s=c}^{m-1} W_s\right\|_F^2 \;\le\; (m - c)^2\,d^{m-2}\,\|\Psi_0\|_2^2.
\tag{3.7}
$$
Plugging (3.7) into (3.6) gives the parenthetical sharp bound for all $1 \le m < d$ (reducing to $\frac{1}{d^2-1}$ at $m = 1$).

**Step 5 (Clean numerical bound for $2 \le m \le \lfloor d/2 \rfloor$, $d \ge 4$).** Here $\frac{m}{d-m+1} < 1$, so $d - \frac{m}{d-m+1} > d - 1 \ge \frac{3}{4}d$; also $1 - \frac{m-1}{d} > \frac{1}{2}$, $\frac{d^k}{d_{(k)}} = \prod_{j=0}^{k-1}(1 - j/d)^{-1} \le 2^k$ for all $k \le m$, and $\sum_{c=1}^{m-1}(m-c)^2 = \frac{(m-1)m(2m-1)}{6} \le \frac{m^3}{3}$. Thus
$$
\mathbb{E}_U\big\|\langle U|_{RF}|\Psi_{\mathrm{never}}(U)\rangle\big\|_2^2
\;\le\; \left(\frac{4}{3} + 2\cdot\frac{m^3}{3}\cdot\frac{1}{2}\right)\frac{2^m m!}{d^2}\|\Psi_0\|_2^2
\;\le\; \frac{m^3 2^m m!}{d^2}\|\Psi_0\|_2^2,
$$
using $\frac{4}{3} \le \frac{2}{3} m^3$ for all $m \ge 2$. $\square$

*Sharpness remark:* At $m = 2$, the `Bell+SWAP` circuit ($|\Psi_0\rangle = |\Phi^+\rangle_{R M_0}|0\rangle_{A_1}$, $G_1 = G_2 = \mathrm{SWAP}$) has $\phi_1(a_1; i_2) = \delta_{i_2, 0}(1 - d^{-2})|a_1\rangle$, achieving exact $\|W_1\|_F^2 = (1 - 1/d^2)^2 \to 1$ (e.g., $64/81 \approx 0.790123$ at $d = 3$ and $225/256 \approx 0.878906$ at $d = 4$), showing that the $d^{m-2}$ scaling in (3.7) is sharp.

---

<a id="lemma-3-2"></a>
### 3.2 Lemma 3.2 (Simultaneous BBBV Hybrid Multi-Call Family Bound)

**Lemma 3.2.** *Let $d \ge 4$ and $2 \le m \le \lfloor d/2 \rfloor$. Let $\mathcal{A}_U$ be any adaptive quantum circuit (with finite-dimensional quantum memories and finitely many outcomes per classical instrument, leaving reference register $R \cong \mathbb{C}^d$ untouched) that starts from a normalized state $\rho_{\mathrm{init}}$ on $R \otimes T$, makes **exactly** $m$ forward queries to $U \in SU(d)$ on every run, and outputs a subnormalized PSD block $\sigma(U)_{RF} \succeq 0$ ($\operatorname{Tr}\sigma(U) \le 1$). Let $\omega^{(c)}_{R A_I(c)}(U)$ be the normalized reduced state on $R \otimes A_I(c)$ entering the $c$-th call to $U$ ($c = 1, \dots, m$). Then for any finite family of fixed unitaries $\{V_j\}_{j \in J} \subset U(d)$ (independent of $U$) with Gram matrix $(G_{V, J})_{j, l} := \langle V_j | V_l \rangle$,*
$$
\mathbb{E}_{U \sim \mathrm{Haar}(SU(d))}\sum_{j \in J}\langle V_j U | \sigma(U) | V_j U \rangle
\;\le\; 2\,\|G_{V, J}\|_\infty\, m \sum_{c=1}^m \mathbb{E}_U\!\big[\langle \Phi^+ | \omega^{(c)}_{R A_I(c)}(U) | \Phi^+ \rangle\big]
\;+\; 2\,|J|\,\frac{m^3 2^m m!}{d^2}.
\tag{3.8}
$$

*Proof.* Because the circuit has finite-dimensional memories and finitely many outcomes per instrument and every run reaches all $m$ queries with probability $1$, we encode the classical history $h$ into a finite-dimensional diagonal memory register $M'_{c-1} = \bigoplus_h |h\rangle\langle h| \otimes \mathcal{H}_{M', h}$:
- Before query $1$, all $U$-independent adaptive gates and instruments compose into a CPTP map $\mathcal{F}_0 : T \to A_I(1) M'_0$; purify $(\mathrm{id}_R \otimes \mathcal{F}_0)(\rho_{\mathrm{init}})$ to a unit vector $|\Psi_0\rangle_{R A_I(1) M_0}$ with $M_0 := M'_0 \otimes E_0$.
- Between **query $c$ and query $c + 1$** ($1 \le c \le m - 1$), all branch-dependent adaptive operations compose into a single $U$-independent CPTP map $\mathcal{F}_c : A_O(c) M'_{c-1} \to A_I(c+1) M'_c$. Take a Stinespring isometry $V_c : A_O(c) M'_{c-1} \to A_I(c+1) M'_c E_c$, set $M_c := M'_c \otimes E_0 \otimes \cdots \otimes E_c$, and define the isometry $G_c := V_c \otimes I_{E_0 \cdots E_{c-1}} : A_O(c) M_{c-1} \to A_I(c+1) M_c$ (retaining all past environments untouched).
- After query $m$, purify the trace-non-increasing CP map producing $\sigma(U)_{RF}$ to a contraction $G_m : A_O(m) M_{m-1} \to F M_m$ ($\|G_m\|_\infty \le 1$).

Setting $A_c := (I_R \otimes G_c)(I_R \otimes U_c \otimes I_{M_{c-1}})$, $|\Psi^{(c-1)}(U)\rangle := A_{c-1}\cdots A_1|\Psi_0\rangle$, and $|\Psi_{\mathrm{out}}(U)\rangle := A_m\cdots A_1|\Psi_0\rangle$, we have identically
$$
\operatorname{Tr}_{M_m}\!\big(|\Psi_{\mathrm{out}}(U)\rangle\langle\Psi_{\mathrm{out}}(U)|\big) = \sigma(U)_{RF},
\qquad
\operatorname{Tr}_{M_{c-1}}\!\big(|\Psi^{(c-1)}(U)\rangle\langle\Psi^{(c-1)}(U)|\big) = \omega^{(c)}_{R A_I(c)}(U).
$$
Put $|\Psi_{\mathrm{never}}(U)\rangle := A_m P_{\perp, m}\cdots A_1 P_{\perp, 1}|\Psi_0\rangle$ with $P_c := \Pi^{\Phi^+}_{R A_I(c)} \otimes I_{M_{c-1}}$ and $P_{\perp, c} := I - P_c$. By left-to-right telescoping (induction on $m$ using $A_m|\Psi^{(m-1)}\rangle - A_m P_{\perp, m}|\Psi^{(m-1)}_{\mathrm{never}}\rangle = A_m P_m|\Psi^{(m-1)}\rangle + A_m P_{\perp, m}(|\Psi^{(m-1)}\rangle - |\Psi^{(m-1)}_{\mathrm{never}}\rangle)$),
$$
|\Delta(U)\rangle \;:=\; |\Psi_{\mathrm{out}}(U)\rangle - |\Psi_{\mathrm{never}}(U)\rangle
\;=\; \sum_{c=1}^m \big(A_m P_{\perp, m}\cdots A_{c+1} P_{\perp, c+1}\big)\, A_c\, P_c\, |\Psi^{(c-1)}(U)\rangle.
$$
Since every $A_b$ and $P_{\perp, b}$ is a contraction, triangle inequality and Cauchy–Schwarz give
$$
\|\Delta(U)\|_2^2 \;\le\; \left(\sum_{c=1}^m \|P_c|\Psi^{(c-1)}(U)\rangle\|_2\right)^2 \;\le\; m \sum_{c=1}^m \langle\Phi^+|\omega^{(c)}_{R A_I(c)}(U)|\Phi^+\rangle.
$$
Set $\Pi_J(U) := \sum_{j \in J} |V_j U\rangle\langle V_j U|_{RF} \otimes I_{M_m}$. Because $|V_j U\rangle_{RF} = (U_R^T \otimes I_F)|V_j\rangle_{RF}$ and $U_R^T$ is unitary, $\Pi_J(U)$ is unitarily equivalent to $\big(\sum_{j \in J}|V_j\rangle\langle V_j|\big)\otimes I_{M_m}$, whose operator norm equals $\|G_{V, J}\|_\infty$. Applying $\|u + v\|_2^2 \le 2\|u\|_2^2 + 2\|v\|_2^2$ to $\Pi_J(U)^{1/2}(|\Delta(U)\rangle + |\Psi_{\mathrm{never}}(U)\rangle)$:
$$
\sum_{j \in J}\langle V_j U | \sigma(U) | V_j U \rangle
\;\le\; 2\,\|G_{V, J}\|_\infty\,\|\Delta(U)\|_2^2
\;+\; 2\sum_{j \in J}\big\|\langle V_j U|_{RF}|\Psi_{\mathrm{never}}(U)\rangle\big\|_2^2.
$$
Taking $\mathbb{E}_U$ and applying Lemma 3.1 to each $j \in J$ (with $W = V_j$) yields (3.8). $\square$

---

<a id="lemma-3-3"></a>
### 3.3 Lemma 3.3 (Singleton-Shelving Self-Bounding Bootstrap)

**Lemma 3.3.** *Let $d \ge 2$, $q_A, q_B \ge 1$, and $r_A, r_B \ge 1$ with $q_A - 1 < r_A$. Let $Q$ be any padded adaptive `QC-CC` circuit making **exactly** $q_A$ calls to $A$ and **exactly** $q_B$ calls to $B$ on every run, fed any fixed normalized state on $C \otimes R \otimes T$ ($R \cong \mathbb{C}^d$ untouched). Sample $U_1, \dots, U_{r_A}, V_1, \dots, V_{r_B} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$ and $\mathbf{s}_A = (i_1, \dots, i_{q_A}) \sim \mathrm{Unif}([r_A]^{q_A})$, $\mathbf{s}_B = (j_1, \dots, j_{q_B}) \sim \mathrm{Unif}([r_B]^{q_B})$ independently. Put $m_i(\mathbf{s}_A) := \#\{a \in [q_A] : i_a = i\}$, let $\omega^{(a)}_{R A_I(a)}(\mathbf{s}_A, \mathbf{s}_B, U, V)$ be the normalized reduced state entering the $a$-th call to $A$, and let $\alpha_a := \langle \Phi^+ | \omega^{(a)}_{R A_I(a)} | \Phi^+ \rangle \in [0, 1]$. Then:*
$$
X_A \;:=\; \mathbb{E}\!\left[\sum_{a=1}^{q_A} \alpha_a\right] \;\le\; \frac{1 + (q_A - 1)/d}{1 - (q_A - 1)/r_A},
\qquad
\mathbb{E}\!\left[\sum_{a=1}^{q_A} m_{i_a}(\mathbf{s}_A)\,\mathbf{1}[m_{i_a}(\mathbf{s}_A) \ge 2]\,\alpha_a\right] \;\le\; \frac{2(q_A - 1)}{r_A}\, X_A.
\tag{3.9}
$$
*Symmetrically, if $q_B - 1 < r_B$, the analogous bounds hold for $B$ ($X_B, \beta_b, n_{j_b}$).*

*Proof.* **Step 1 (Causal independence of multiplicities).** For each $a \in [q_A]$, the $a$-th call to $A$ depends only on earlier calls $1, \dots, a - 1$ to $A$ and calls to $B$, so $\alpha_a$ is a function solely of $(\mathbf{s}_{A, <a}, \mathbf{s}_B, U, V)$, completely independent of $(i_a, i_{a+1}, \dots, i_{q_A})$. (Notice this holds even if $Q$ is handed the classical flag $i_c$ immediately *after* each call $c < a$.) Conditioned on any fixed prefix $\mathbf{s}_{A, <a} = (i_1, \dots, i_{a-1}) \in [r_A]^{a-1}$ (even with arbitrary collisions):
- For each $c < a$, $\Pr[i_c = i_a \mid \mathbf{s}_{A, <a}] = 1/r_A$ (since $i_a \sim \mathrm{Unif}([r_A])$).
- For each $c > a$, $\Pr[i_c = i_a \mid \mathbf{s}_{A, <a}] = 1/r_A$ (since $i_c \sim \mathrm{Unif}([r_A])$ is independent of $i_a$).

By linearity of expectation, $\mathbb{E}[m_{i_a}(\mathbf{s}_A) - 1 \mid \mathbf{s}_{A, <a}, \mathbf{s}_B, U, V] = \frac{(a - 1) + (q_A - a)}{r_A} = \frac{q_A - 1}{r_A}$ identically. For every integer $m \ge 1$, both $\mathbf{1}[m \ge 2] \le m - 1$ and $m\,\mathbf{1}[m \ge 2] \le 2(m - 1)$ hold pointwise. Multiplying by $\alpha_a \ge 0$, taking expectations, and summing over $a \in [q_A]$ gives
$$
\mathbb{E}\!\left[\sum_{a=1}^{q_A} \mathbf{1}[m_{i_a} \ge 2]\,\alpha_a\right] \;\le\; \frac{q_A - 1}{r_A}\,X_A,
\qquad
\mathbb{E}\!\left[\sum_{a=1}^{q_A} m_{i_a}\,\mathbf{1}[m_{i_a} \ge 2]\,\alpha_a\right] \;\le\; \frac{2(q_A - 1)}{r_A}\,X_A.
\tag{3.10}
$$

**Step 2 (Singleton shelving conditioned on repeated unitaries).** Fix any $(\mathbf{s}_A, \mathbf{s}_B, V)$ and fix all repeated unitaries $U_{\mathrm{mult}} := \{U_i : m_i(\mathbf{s}_A) \ge 2\}$. Put $\mathrm{Sing}_A := \{a \in [q_A] : m_{i_a}(\mathbf{s}_A) = 1\}$. The indices $\{i_a : a \in \mathrm{Sing}_A\}$ are pairwise distinct and disjoint from the repeated indices, so $U_{\mathrm{Sing}_A} := \{U_{i_a} : a \in \mathrm{Sing}_A\}$ are i.i.d. $\mathrm{Haar}(SU(d))$ independent of $(U_{\mathrm{mult}}, V)$. Execute $Q$ answering:
- each call $b \in [q_B]$ to $B$ with the fixed unitary $\mathrm{Ad}_{V_{j_b}}$,
- each call $c \notin \mathrm{Sing}_A$ to $A$ with the fixed unitary $\mathrm{Ad}_{U_{i_c}}$,
- each call $a \in \mathrm{Sing}_A$ to $A$ with the CPTP **shelving map** $\tilde{\Omega}_a(\tau_{A_I(a)}) := \tau_{A_a} \otimes \frac{I_{A_O(a)}}{d}$ onto a fresh untouched shelf register $A_a \cong \mathbb{C}^d$.

Since every run executes all $q_A$ calls to $A$, tracing out everything except $R$ and $\{A_a\}_{a \in \mathrm{Sing}_A}$ produces a single normalized state $\Upsilon_{R, A_{\mathrm{Sing}_A}}$. For any $a \in \mathrm{Sing}_A$, tracing out all $A_{a'}$ ($a' \ne a$) eliminates all CPTP operations after call $a$ (by trace preservation) and replaces every earlier singleton call $a' < a$ by $\operatorname{Tr}_{A_{a'}} \circ \tilde{\Omega}_{a'} = \Omega = \mathbb{E}_{U_{i_{a'}}}[\mathrm{Ad}_{U_{i_{a'}}}]$. By separate linearity of adaptive circuit trees in their numbered oracle slots, $\Upsilon_{R A_a} = \mathbb{E}_{U_{\mathrm{Sing}_A}}[\omega^{(a)}_{R A_I(a)}]$ identically. Applying (2.3) to the orthogonal projectors $P_a = \Pi^{\Phi^+}_{R A_a}$ (which satisfy $\|P_a P_b\|_\infty = 1/d$ for $a \ne b$):
$$
\sum_{a \in \mathrm{Sing}_A} \mathbb{E}_{U_{\mathrm{Sing}_A}}[\alpha_a]
\;=\; \operatorname{Tr}\!\left(\Upsilon_{R, A_{\mathrm{Sing}_A}} \sum_{a \in \mathrm{Sing}_A} \Pi^{\Phi^+}_{R A_a}\right)
\;\le\; \left\|\sum_{a \in \mathrm{Sing}_A} \Pi^{\Phi^+}_{R A_a}\right\|_\infty
\;\le\; 1 + \frac{q_A - 1}{d}
$$
(trivially if $\mathrm{Sing}_A = \emptyset$). Taking $\mathbb{E}$ over $(\mathbf{s}_A, \mathbf{s}_B, V, U_{\mathrm{mult}})$ and combining with (3.10) gives $X_A \le 1 + \frac{q_A - 1}{d} + \frac{q_A - 1}{r_A} X_A$. Solving for $X_A$ (using $X_A \le q_A < \infty$ and $1 - (q_A - 1)/r_A > 0$) yields (3.9). $\square$

---

<a id="theorem-3-4"></a>
### 3.4 Theorem 3.4 (Two-Sided Birthday-Free Master Inequality)

**Theorem 3.4 (Master Two-Sided Inequality — Log-Free & Bisio-Free).** *Let $d \ge 4$, $q_A, q_B \ge 1$, and $r_A, r_B \ge 1$ satisfy $r_A r_B \le c_1 d^2$ (where $c_1 \in (0, 1]$ and $c'' := c'/16 > 0$ are the absolute constants defined in Lemma 2.4 from Lemma 2.3(1), ensuring $\Pr[\|G_U - I\|_\infty > \frac{1}{2}], \Pr[\|G_V - I\|_\infty > \frac{1}{2}] \le 2 e^{-c'' d^2}$), $q_A \le r_A / 4$ whenever $q_A \ge 2$, and $q_B \le r_B / 4$ whenever $q_B \ge 2$. Sample $U_1, \dots, U_{r_A}, V_1, \dots, V_{r_B} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$ and put $A := \frac{1}{r_A}\sum_{i=1}^{r_A}\mathrm{Ad}_{U_i}$, $B := \frac{1}{r_B}\sum_{j=1}^{r_B}\mathrm{Ad}_{V_j}$. Let $\mu_S := \mathbb{E}\|S_0^\dagger S_0 - I\|_\infty \le C_{\mathrm{Gram}}\big(\frac{\sqrt{r_A r_B}}{d} + \frac{r_A r_B}{d^2}\big)$ (Lemma 2.3(2)), $k_* := \lfloor d/2 \rfloor + 1$, and*
$$
\eta_{\mathrm{high}} \;:=\; \mathbf{1}[q_A \ge k_*]\,\frac{r_A (q_A / r_A)^{k_*}}{k_*!} \;+\; \mathbf{1}[q_B \ge k_*]\,\frac{r_B (q_B / r_B)^{k_*}}{k_*!}.
$$
*Then for every adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ making at most $q_A$ calls to $A$ and at most $q_B$ calls to $B$ on every run (tested on $|+\rangle_C |\Phi_d^+\rangle_{RT}$),*
$$
\mathbb{E}_{U, V}\,\mathrm{TD}\!\big(Q[A, B](|+\rangle\langle +| \otimes \Pi^{\Phi^+}),\; \mathcal{S}_d[A, B](|+\rangle\langle +| \otimes \Pi^{\Phi^+})\big)
\;\ge\; \frac{1}{2} - 2\mu_S - \frac{r_A r_B}{2 d^2} - \eta_{\mathrm{high}} - \sqrt{1 + \mu_S}\!\left(\sqrt{\frac{28\, q_A q_B}{3 d^2}} + \sqrt{\Delta_A} + \sqrt{\Delta_B}\right),
\tag{3.11}
$$
*where $\Delta_A := 0$ if $q_A = 1$, $\Delta_B := 0$ if $q_B = 1$, and otherwise*
$$
\Delta_A \;:=\; \frac{8(q_A - 1)}{r_A}\!\left(1 + \frac{q_A - 1}{d}\right) + \frac{816\, q_A^2 q_B}{r_A d^2} + 2 r_A r_B e^{-c'' d^2},
\qquad
\Delta_B \;:=\; \frac{8(q_B - 1)}{r_B}\!\left(1 + \frac{q_B - 1}{d}\right) + \frac{816\, q_A q_B^2}{r_B d^2} + 2 r_A r_B e^{-c'' d^2}.
$$

*Proof.* Pad every run of $Q$ (feeding dummy $|0\rangle$ and discarding outputs) to make **exactly** $q_A$ calls to $A$ and **exactly** $q_B$ calls to $B$. Expand $\rho_{\mathrm{act}} := Q[A, B](|+\rangle\langle +| \otimes \Pi^{\Phi^+}) = \mathbb{E}_{\mathbf{s}_A, \mathbf{s}_B}[\rho^{(\mathbf{s}_A, \mathbf{s}_B)}]$ with **both** $\mathbf{s}_A \sim \mathrm{Unif}([r_A]^{q_A})$ and $\mathbf{s}_B \sim \mathrm{Unif}([r_B]^{q_B})$ sampled i.i.d. **with replacement**.

Recall $S, S_0, S_1$ from Lemma 2.3 and Li's test effect $\Theta := S S^\dagger / L$ with $L := \max(1, \|S^\dagger S\|_\infty)$, so $0 \preceq \Theta \preceq I$ and $\Theta \preceq S S^\dagger$. On $\rho_{\mathrm{sw}} := \mathcal{S}_d[A, B](|+\rangle\langle +| \otimes \Pi^{\Phi^+}) = S S^\dagger / (r_A r_B)$, writing $G := S^\dagger S$ ($\operatorname{Tr} G = r_A r_B$), Cauchy–Schwarz on eigenvalues of $G$ gives
$$
\operatorname{Tr}(\Theta \rho_{\mathrm{sw}}) \;=\; \frac{\operatorname{Tr}(G^2)}{r_A r_B L} \;\ge\; \frac{1}{1 + \|G - I\|_\infty} \;\ge\; 1 - \|G - I\|_\infty
\;\implies\; \mathbb{E}\operatorname{Tr}(\Theta \rho_{\mathrm{sw}}) \;\ge\; 1 - \mu_S.
$$

Define the good multiplicity event
$$
\mathcal{G}_{\mathrm{mult}} \;:=\; \big\{\forall i \in [r_A],\; m_i(\mathbf{s}_A) \le \lfloor d/2 \rfloor\big\} \;\cap\; \big\{\forall j \in [r_B],\; n_j(\mathbf{s}_B) \le \lfloor d/2 \rfloor\big\}.
$$
By a union bound, $\Pr[\exists i : m_i \ge k_*] \le \mathbf{1}[q_A \ge k_*]\,r_A \binom{q_A}{k_*} r_A^{-k_*} \le \mathbf{1}[q_A \ge k_*]\,r_A (q_A/r_A)^{k_*}/k_*!$, and similarly for $B$, so $\Pr[\mathcal{G}_{\mathrm{mult}}^c] \le \eta_{\mathrm{high}}$. On $\mathcal{G}_{\mathrm{mult}}^c$, $\operatorname{Tr}(\Theta \rho^{(\mathbf{s}_A, \mathbf{s}_B)}) \le 1$. On $\mathcal{G}_{\mathrm{mult}}$, $\Theta \preceq S S^\dagger$ yields
$$
\operatorname{Tr}\!\big(S S^\dagger \rho^{(\mathbf{s}_A, \mathbf{s}_B)}\big)
\;=\; \frac{1}{2}\operatorname{Tr}\!\big(S_0 S_0^\dagger \rho_{00}^{(\mathbf{s}_A, \mathbf{s}_B)}\big)
+ \frac{1}{2}\operatorname{Tr}\!\big(S_1 S_1^\dagger \rho_{11}^{(\mathbf{s}_A, \mathbf{s}_B)}\big)
+ \Re\sum_{i=1}^{r_A}\sum_{j=1}^{r_B} \langle V_j U_i | \rho_{01}^{(\mathbf{s}_A, \mathbf{s}_B)} | U_i V_j \rangle.
$$
- **Diagonal part:** Dropping $\mathbf{1}_{\mathcal{G}_{\mathrm{mult}}} \le 1$ and using $\operatorname{Tr}\rho_{00} + \operatorname{Tr}\rho_{11} = 1$, the diagonal sum is at most $\frac{1}{2}\big(1 + \max_{k \in \{0,1\}}\|S_k^\dagger S_k - I\|_\infty\big) \le \frac{1}{2}\big(1 + \|S_0^\dagger S_0 - I\|_\infty + \|S_1^\dagger S_1 - I\|_\infty\big)$, whose expectation is at most $\frac{1}{2} + \mu_S$ (since $S_1^\dagger S_1 \stackrel{d}{=} S_0^\dagger S_0$).
- **Cross part:** For each $(\mathbf{s}_A, \mathbf{s}_B) \in \mathcal{G}_{\mathrm{mult}}$, partition $[r_A] \times [r_B]$ into **four pairwise disjoint, exhaustive sets**:

  1. **Unused ($\mathcal{I}_1 := \{(i, j) : m_i = 0 \text{ or } n_j = 0\}$):** Since $\mathbf{1}_{\mathcal{G}_{\mathrm{mult}}}$ depends only on $(\mathbf{s}_A, \mathbf{s}_B)$, averaging over whichever of $U_i, V_j$ is uncalled via Lemma 2.2 gives $|\mathbb{E}[\langle V_j U_i|\rho_{01}|U_i V_j\rangle]| \le \frac{1}{2d^2}$ per pair, at most $\dfrac{r_A r_B}{2 d^2}$ total.

  2. **Both-singleton ($\mathcal{I}_2 := \{(i, j) : m_i = 1 \text{ and } n_j = 1\}$):** For each $(i, j) \in \mathcal{I}_2$ (unique calls $a$ to $U_i$ and $b$ to $V_j$), split $\rho^{(\mathbf{s}_A, \mathbf{s}_B)} = \rho^{(a \prec b)} + \rho^{(b \prec a)}$ into PSD subnormalized blocks according to whether call $a$ precedes call $b$ or vice versa (decided classically by the stopping time $T_a$ recording how many calls to $B$ occur strictly before call $a$).
     - On $a \prec b$ ($T_a < b$): $V_j$ occurs strictly after $U_i$, so the subnormalized pre-call state $\omega^{(a, a\prec b)}$ is independent of both $U_i$ and $V_j$. Applying Lemma 2.1(1) to $U_i$ ($W = V_j$) and then averaging over $V_j$ gives $\mathbb{E}_{U_i, V_j}\langle U_i V_j | \rho^{(a\prec b)}_{11} | U_i V_j \rangle \le \big(\frac{1}{d^2} + \frac{1}{d^2-1}\big)\mathbb{E}\operatorname{Tr}\rho^{(a\prec b)} \le \frac{7}{3 d^2}$ (for all $d \ge 2$).
     - On $b \prec a$: symmetrically swap $(A, U_i, \rho_{11}) \leftrightarrow (B, V_j, \rho_{00})$ in Lemma 2.1(1) (**zero reliance on Bisio et al.**), giving $\mathbb{E}_{U_i, V_j}\langle V_j U_i | \rho^{(b\prec a)}_{00} | V_j U_i \rangle \le \frac{7}{3 d^2}$.

     Since $|\mathcal{I}_2| \le q_A q_B$, all pairs $(i, j) \in \mathcal{I}_2$ are distinct, and $0 \preceq \rho^{(a\prec b)}_{00} \preceq \rho_{00}$ (so $\sum_{(i,j)\in\mathcal{I}_2}\langle V_j U_i|\rho^{(a\prec b)}_{00}|V_j U_i\rangle \le \|S_0^\dagger S_0\|_\infty$, and symmetrically for $\rho^{(b\prec a)}_{11}$), block-PSD Cauchy–Schwarz on each half bounds the total magnitude by
     $$
     2\sqrt{(1 + \mu_S)\,\frac{7\,q_A q_B}{3 d^2}} \;=\; \sqrt{(1 + \mu_S)\,\frac{28\,q_A q_B}{3 d^2}}.
     $$

  3. **Multi-call $A$ ($\mathcal{I}_3 := \{(i, j) : 2 \le m_i \le \lfloor d/2 \rfloor,\; n_j \ge 1\}$):** Empty if $q_A = 1$ ($\Delta_A = 0$). By block-PSD Cauchy–Schwarz over $(U, V, \mathbf{s}_A, \mathbf{s}_B, (i, j) \in \mathcal{I}_3)$ (using distinctness of $(i, j)$ to bound $\sum_{(i,j)\in\mathcal{I}_3}\langle U_i V_j|\rho_{11}|U_i V_j\rangle \le \|S_1^\dagger S_1\|_\infty$), the cross sum over $\mathcal{I}_3$ has magnitude at most $\sqrt{1 + \mu_S}\sqrt{\Sigma_A}$, where
     $$
     \Sigma_A \;:=\; \mathbb{E}\!\left[\mathbf{1}_{\mathcal{G}_{\mathrm{mult}}}\sum_{i : 2 \le m_i \le \lfloor d/2\rfloor}\sum_{j : n_j \ge 1} \langle V_j U_i | \rho_{00}^{(\mathbf{s}_A, \mathbf{s}_B)} | V_j U_i \rangle\right].
     $$
     Split on $\mathcal{E}_V := \{\|G_V - I_{r_B}\|_\infty \le \frac{1}{2}\}$. On $\mathcal{E}_V^c$, the inner sum is at most $r_A r_B \operatorname{Tr}\rho_{00} \le r_A r_B$, contributing $\le 2 r_A r_B e^{-c'' d^2}$. On $\mathcal{E}_V$, fix $(\mathbf{s}_A, \mathbf{s}_B, V)$, an index $i$ with $2 \le m_i \le \lfloor d/2\rfloor$ (slots $A(i) = \{a_1 < \dots < a_{m_i}\}$), and all $U_{\setminus i}$, and apply **Lemma 3.2** to $U_i$ with $J := \{j \in [r_B] : n_j(\mathbf{s}_B) \ge 1\}$ ($|J| \le q_B$, $\|G_{V, J}\|_\infty \le \|G_V\|_\infty \le \frac{3}{2}$):
     $$
     \mathbf{1}_{\mathcal{E}_V}\,\mathbb{E}_{U_i}\sum_{j \in J}\langle V_j U_i | \rho_{00} | V_j U_i \rangle
     \;\le\; 3 m_i \sum_{a \in A(i)} \mathbb{E}_{U_i}[\alpha_a] \;+\; 2 q_B\,\frac{m_i^3 2^{m_i} m_i!}{d^2}.
     $$
     Summing over $i$ with $2 \le m_i \le \lfloor d/2\rfloor$ (visiting each slot $a$ with $2 \le m_{i_a} \le \lfloor d/2\rfloor$ once with weight $3 m_{i_a}$), dropping $\mathbf{1}_{\mathcal{G}_{\mathrm{mult}}}\mathbf{1}_{\mathcal{E}_V} \le 1$, and taking $\mathbb{E}$:
     - *Bell-overlap term (Lemma 3.3):* Since $q_A \le r_A/4$, $1 - (q_A - 1)/r_A > \frac{3}{4}$, so
       $$
       3\,\mathbb{E}\!\left[\sum_{a=1}^{q_A} m_{i_a}\mathbf{1}[m_{i_a}\ge 2]\,\alpha_a\right]
       \;\le\; 3\cdot\frac{2(q_A - 1)}{r_A}\cdot\frac{4}{3}\!\left(1 + \frac{q_A - 1}{d}\right)
       \;=\; \frac{8(q_A - 1)}{r_A}\!\left(1 + \frac{q_A - 1}{d}\right).
       $$
     - *Never-hit term (exact Poisson–factorial cancellation):* For each $m \ge 2$, $\mathbb{E}[\#\{i \in [r_A] : m_i = m\}] = r_A\binom{q_A}{m} r_A^{-m}(1 - r_A^{-1})^{q_A - m} \le r_A \frac{(q_A/r_A)^m}{m!}$. With $x := q_A/r_A \le 1/4$ and $y := 2x \le 1/2$, the factorials cancel identically:
       $$
       \frac{2 q_B}{d^2}\sum_{m=2}^{\lfloor d/2\rfloor} m^3 2^m m!\cdot r_A\,\frac{x^m}{m!}
       \;\le\; \frac{2 q_B r_A}{d^2}\sum_{m=2}^\infty m^3 y^m
       \;=\; \frac{2 q_B r_A}{d^2}\!\left(\frac{y(1 + 4y + y^2)}{(1 - y)^4} - y\right)
       \;\le\; \frac{816\,q_A^2 q_B}{r_A d^2},
       $$
       since for $y \in [0, 1/2]$, $y^{-2}\sum_{m=2}^\infty m^3 y^m = \sum_{j=0}^\infty (j + 2)^3 y^j \le \sum_{j=0}^\infty (j + 2)^3 2^{-j} = 102$ (so $\sum_{m=2}^\infty m^3 (2x)^m \le 408 x^2$, tight at $x = 1/4$: $25.5 = 408/16$).

     Hence $\Sigma_A \le \Delta_A$.

  4. **Singleton $A$, multi-call $B$ ($\mathcal{I}_4 := \{(i, j) : m_i = 1,\; 2 \le n_j \le \lfloor d/2\rfloor\}$):** Empty if $q_B = 1$ ($\Delta_B = 0$). Completely symmetric to Case 3 with $(A, U, \rho_{00}) \leftrightarrow (B, V, \rho_{11})$: apply Lemma 3.2 to $V_j$ on $\langle U_i V_j|\rho_{11}|U_i V_j\rangle$ (since $|U_i V_j\rangle_{RF} = (I_R \otimes U_i)|V_j\rangle_{RF}$ places $V_j$ on the right) conditioned on $\mathcal{E}_U := \{\|G_U - I_{r_A}\|_\infty \le \frac{1}{2}\}$, obtaining magnitude $\le \sqrt{(1 + \mu_S)\Delta_B}$.

Combining $\mathbb{E}[\mathrm{TD}(\rho_{\mathrm{sw}}, \rho_{\mathrm{act}})] \ge \mathbb{E}[\operatorname{Tr}(\Theta(\rho_{\mathrm{sw}} - \rho_{\mathrm{act}}))]$ yields (3.11). $\square$

---

<a id="corollary-3-5"></a>
### 3.5 Corollaries 3.5 and 3.6: Symmetric $\Omega(d)$ and Asymmetric Curves

**Corollary 3.5 (Headline Symmetric Lower Bound — Log-Free & Bisio-Free; ASB-10).** *There exists an absolute constant $c_0 > 0$ such that for every $d \ge 2$, every $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), and every adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ with total query budget $q$ (even if $q_A, q_B$ vary adaptively from run to run subject to $q_A + q_B \le q$) satisfying $\operatorname{err}(Q; d) \le \varepsilon$ (already on uniform mixtures of $SU(d)$ unitaries, fixed probe $|+\rangle_C |\Phi_d^+\rangle_{RT}$, and average-case trace distance),*
$$
Q_\varepsilon(\mathcal{S}_d) \;\ge\; c_0\,\left(\frac{1}{2} - \varepsilon\right)^3 d.
$$

*Proof.* First note $q \ge 1$: for a $0$-query circuit outputting a fixed state $\rho$ on $|+\rangle_C |\Phi_d^+\rangle_{RT}$, taking $A = \mathrm{id}$ and $B = \mathrm{Ad}_V$ ($V \sim \mathrm{Haar}(SU(d))$) gives $\mathbb{E}_V \langle +, V|\rho|+, V\rangle \le d^{-2}$, hence $\operatorname{err} \ge 1 - d^{-2} \ge \frac{3}{4} > \frac{1}{2}$.

Pick $c_2 \in (0, \min(c_1, 1/16)]$ small enough that $2 C_{\mathrm{Gram}}(\sqrt{c_2} + c_2/2) \le \frac{1}{3}$ (hence $2\mu_S \le \frac{\delta}{3}$ and $1 + \mu_S \le \frac{13}{12} < 2$ whenever $r_A r_B \le c_2 \delta^2 d^2$). Choose $c_0 > 0$ small enough that $c_0 \le \frac{\sqrt{c_2}}{10^4}$ (note $c_0 \le 2.5 \times 10^{-5}$) and $d_0 := \lfloor 8/c_0 \rfloor \ge 320{,}000$ satisfies $2 c_2 d^2 e^{-c'' d^2} \le 10^{-4}$ for all $d \ge d_0$. If $c_0 \delta^3 d \le 1$ (which includes $d \in \{2, 3\}$), then $q \ge 1 \ge c_0 \delta^3 d$ trivially. Otherwise $d > 1/(c_0\delta^3) \ge 8/c_0 \ge d_0 \ge 4$ and $\sqrt{c_2}\,\delta d > 10^4 c_0 \delta d > 4 \times 10^4$.

Suppose for contradiction $q < c_0 \delta^3 d$. Pad every run of $Q$ (using classical counters, feeding dummy $|0\rangle$ and discarding outputs) to make exactly $q_A = q_B = q$ calls, and apply Theorem 3.4 with $r_A = r_B = r := \lfloor \sqrt{c_2}\,\delta d \rfloor \ge \frac{1}{2}\sqrt{c_2}\,\delta d$:
- $r^2 \le c_2 \delta^2 d^2 \le c_1 d^2$, $2\mu_S \le \frac{\delta}{3}$, $\frac{r^2}{2d^2} \le \frac{c_2 \delta^2}{2} \le \frac{\delta}{64}$.
- $\frac{q}{r} < \frac{2 c_0}{\sqrt{c_2}}\delta^2 \le 2 \times 10^{-4}\delta^2 \le \frac{1}{4}$, and $q \le \frac{r}{4} \le \frac{\sqrt{c_2}\,\delta d}{4} \le \frac{d}{32} < \lfloor d/2\rfloor + 1 = k_*$, so $\eta_{\mathrm{high}} = 0$ identically; also $1 + \frac{q-1}{d} \le 2$.
- $\frac{28 q^2}{3 d^2} < \frac{28}{3} c_0^2 \delta^6 \le 10^{-4}\delta^2$.
- $\Delta_A = \Delta_B \le 16\frac{q}{r} + 816\frac{q}{r}\frac{q^2}{d^2} + 2 c_2 \delta^2 d^2 e^{-c'' d^2} < (0.0032 + 0.0001 + 0.0001)\delta^2 = 0.0034\,\delta^2$.

Thus $\sqrt{1 + \mu_S}\big(\sqrt{\frac{28 q^2}{3 d^2}} + \sqrt{\Delta_A} + \sqrt{\Delta_B}\big) < \sqrt{2}\,(0.01 + 2\sqrt{0.0034})\,\delta < 0.18\,\delta$, yielding $\operatorname{err}(Q; d) > \frac{1}{2} - (\frac{1}{3} + \frac{1}{64} + 0.18)\delta > \frac{1}{2} - 0.53\,\delta > \varepsilon$, a contradiction. $\square$

---

<a id="corollary-3-6"></a>
**Corollary 3.6 (Full Asymmetric Tradeoff — Log-Free & Bisio-Free; ASB-10).** *There exists an absolute constant $c_1' > 0$ such that for every $d \ge 2$, every $\varepsilon \in [0, \frac{1}{2})$, and every adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ with per-slot budgets $q_A, q_B \ge 1$ and $\operatorname{err}(Q; d) \le \varepsilon$,*
$$
q_A q_B\!\left(1 + \frac{\max(q_A, q_B) - 1}{d}\right) \;\ge\; c_1'\,\left(\frac{1}{2} - \varepsilon\right)^6 d^2.
$$
*In particular, whenever $q_A, q_B \le d$, $q_A q_B \ge \frac{c_1'}{2}\delta^6 d^2$.*

*Proof.* By symmetry assume $1 \le q_A \le q_B$. Let $c_2$ be as in Corollary 3.5, set $K := 4000$, and choose $c_1' \in (0, \min(\frac{c_2}{4000 K}, 10^{-5})]$ small enough that every $d \ge 8/\sqrt{c_1'}$ satisfies $d \ge 4$ and $2 c_2 d^2 e^{-c'' d^2} \le 10^{-4}$. If $c_1' \delta^6 d^2 \le 1$, the claim holds trivially since $q_A q_B \ge 1$. Otherwise $c_1'\delta^6 d^2 > 1$, so $\delta d > (c_1')^{-1/2}\delta^{-2} \ge 4(c_1')^{-1/2}$ and $d > 8/\sqrt{c_1'}$.

Suppose for contradiction $q_A q_B\big(1 + \frac{q_B - 1}{d}\big) < c_1'\delta^6 d^2$. Then $q_A \le \sqrt{c_1'}\,\delta^3 d < d/16 < k_*$. Set $r_A := 1$ if $q_A = 1$, and $r_A := \lceil K q_A / \delta^2 \rceil$ if $q_A \ge 2$. In both cases $r_A \le \frac{c_2}{2}\delta^2 d^2$ (for $q_A \ge 2$, $r_A \le \frac{2K q_A}{\delta^2} \le 2K\sqrt{c_1'}\,\delta d < \frac{K c_1'}{c_2}\cdot\frac{c_2}{2}\delta^2 d^2 < \frac{c_2}{2}\delta^2 d^2$; for $q_A = 1$, $c_2 \delta^2 d^2 > \frac{c_2}{c_1'\delta^4} \gg 2$). Set $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor \ge \frac{c_2 \delta^2 d^2}{2 r_A} \ge \frac{c_2 \delta^4 d^2}{4K q_A}$. Then:
- No $A$-term enters $\eta_{\mathrm{high}}$ ($q_A < k_*$). If $q_B \ge k_* = \lfloor d/2\rfloor + 1$, then (using $q_B/r_B < 0.001\delta^2 \le 1/4$ verified below and $\delta^2 \le \frac{1}{2}\delta$) $\frac{r_B (q_B/r_B)^{k_*}}{k_*!} \le \frac{c_2}{2}\delta d^2 \frac{4^{-k_*}}{k_*!} < 0.01\,\delta$ for all $d \ge 4$.
- For $q_A \ge 2$: $\frac{q_A}{r_A} \le \frac{\delta^2}{K} \le \frac{1}{4}$ and $1 + \frac{q_A - 1}{d} \le 2$, so $\Delta_A \le \big(\frac{16}{K} + 816\cdot\frac{c_1'}{K} + 10^{-4}\big)\delta^2 < 0.005\,\delta^2$ (and $\Delta_A = 0$ if $q_A = 1$).
- For $q_B \ge 2$: $\frac{q_B}{r_B}\big(1 + \frac{q_B - 1}{d}\big) \le \frac{4K q_A q_B(1+(q_B-1)/d)}{c_2 \delta^4 d^2} < \frac{4K c_1'}{c_2}\delta^2 \le 0.001\,\delta^2$ (so $q_B/r_B < 1/4$ as well), and $\frac{816 q_A q_B^2}{r_B d^2} = 816\frac{q_B}{r_B}\frac{q_A q_B}{d^2} < 816(0.001\delta^2)(c_1'\delta^6) < 10^{-4}\delta^2$, giving $\Delta_B < (0.008 + 0.0001 + 0.0001)\delta^2 < 0.009\,\delta^2$ (and $\Delta_B = 0$ if $q_B = 1$).
- $\frac{28 q_A q_B}{3 d^2} < \frac{28}{3} c_1'\delta^6 < 10^{-4}\delta^2$.

Substituting into (3.11) yields $\operatorname{err}(Q; d) > \frac{1}{2} - \big(\frac{1}{3} + \frac{1}{64} + 0.01 + \sqrt{2}(0.01 + \sqrt{0.005} + \sqrt{0.009})\big)\delta > \frac{1}{2} - 0.61\,\delta > \varepsilon$, contradiction. $\square$

---

<a id="4-one-sided-birthday-breaking-and-sharper-asymmetric-tradeoffs"></a>
## 4. One-Sided Birthday Breaking and Sharper Asymmetric Tradeoffs (**ASB-11**)

When $q_A \ll \sqrt{d}$ and $q_B \gg d$, the factor $1 + (q_B - 1)/d$ in Corollary 3.6 weakens the bound on $q_B$ from $d^2$ to $d^{3/2}/q_A^{1/2}$. We first establish the one-sided birthday-breaking master inequality (which immediately gives dimension-optimal $q_B = \Omega(\delta^4 d^2)$ at $q_A = 1$, plus Theorems 4.3–4.5), and then hybridize its singleton-$A$ analysis with Lemma 3.2 to obtain the strictly sharper highly-asymmetric curve of Theorem 4.6.

---

<a id="theorem-4-1"></a>
### 4.1 Master Inequality (One-Sided Birthday Breaking)

**Theorem 4.1 (One-Sided Master Inequality).** *Let $d \ge 2$, $q_A, q_B \ge 1$, and $r_A, r_B \ge 1$ with $r_A r_B \le d^2$ and $q_A \le r_A$. Sample $U_1, \dots, U_{r_A}, V_1, \dots, V_{r_B} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$ and put $A := \frac{1}{r_A}\sum_{i=1}^{r_A}\mathrm{Ad}_{U_i}$, $B := \frac{1}{r_B}\sum_{j=1}^{r_B}\mathrm{Ad}_{V_j}$. Let $\mu_S := \mathbb{E}\|S_0^\dagger S_0 - I\|_\infty \le C_{\mathrm{Gram}}\big(\frac{\sqrt{r_A r_B}}{d} + \frac{r_A r_B}{d^2}\big)$ and $\Phi(q_A, r_B, d) := \mathbb{E}_V\big\|\sum_{a=1}^{q_A} (\Pi_V)_{R A_a}\big\|_\infty$. Then for every adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ making at most $q_A$ calls to $A$ and at most $q_B$ calls to $B$ on every run (using Lemma 2.5 / Bisio et al. 2010 in the `pre-only` term),*
$$
\operatorname{err}(Q; d) \;\ge\; \frac{1}{2} - 2\mu_S - \frac{q_A(q_A - 1)}{2 r_A} - \frac{r_A r_B}{2 d^2}
- \sqrt{1 + \mu_S}\!\left(\sqrt{\frac{10\, q_A q_B}{3 d^2}} + \sqrt{\frac{7\, q_A q_B}{3 d^2}} + \sqrt{\frac{q_B}{r_B}\,\Phi(q_A, r_B, d) + \frac{q_A q_B^2}{r_B(d^2 - 1)}}\right).
\tag{4.1}
$$
*(Note: $r_A r_B \le c_1 d^2$ is only needed later when substituting Lemma 2.4 for $\Phi(q_A, r_B, d)$.)*

*Proof.* Pad every run of $Q$ to make **exactly** $q_A$ calls to $A$ and **exactly** $q_B$ calls to $B$, and feed $|+\rangle_C |\Phi_d^+\rangle_{RT}$.

**Step 1 (Test effect $\Theta$).** Exactly as in Theorem 3.4, $\Theta := S S^\dagger / \max(1, \|S^\dagger S\|_\infty)$ satisfies $0 \preceq \Theta \preceq I$, $\Theta \preceq S S^\dagger$, and $\mathbb{E}\operatorname{Tr}(\Theta \rho_{\mathrm{sw}}) \ge 1 - \mu_S$.

**Step 2 (One-sided sampling without replacement on $A$ only).** Write $\rho_{\mathrm{act}} = \mathbb{E}_{\mathbf{s}_A, \mathbf{s}_B}[\rho^{(\mathbf{s}_A, \mathbf{s}_B)}]$ with $\mathbf{s}_A \sim \mathrm{Unif}([r_A]^{q_A})$ and $\mathbf{s}_B \sim \mathrm{Unif}([r_B]^{q_B})$. Define $\rho_{\mathrm{fresh}\text{-}A}$ by replacing $\mathbf{s}_A$ with a uniform tuple of $q_A$ **distinct** indices $(i_1, \dots, i_{q_A})$ in $[r_A]$, while keeping $\mathbf{s}_B = (j_1, \dots, j_{q_B}) \sim \mathrm{Unif}([r_B]^{q_B})$ i.i.d. **with replacement**. Conditioning on any fixed $(U, V, \mathbf{s}_B)$, the total variation distance between sampling with and without replacement is $1 - \prod_{k=0}^{q_A - 1}(1 - k/r_A) \le \frac{q_A(q_A - 1)}{2 r_A}$ (Li [`arXiv:2611.16229`](https://arxiv.org/abs/2611.16229), Claim 13); convexity of trace distance yields $\mathrm{TD}(\rho_{\mathrm{act}}, \rho_{\mathrm{fresh}\text{-}A}) \le \frac{q_A(q_A - 1)}{2 r_A}$.

**Step 3 (Diagonal part).** For $\rho := \rho_{\mathrm{fresh}\text{-}A}$, $\operatorname{Tr}(\Theta \rho) \le \frac{1}{2}\operatorname{Tr}(S_0 S_0^\dagger \rho_{00}) + \frac{1}{2}\operatorname{Tr}(S_1 S_1^\dagger \rho_{11}) + \Re\sum_{i=1}^{r_A}\sum_{j=1}^{r_B} \langle V_j U_i|\rho_{01}|U_i V_j\rangle$, and the expectation of the diagonal part is at most $\frac{1}{2} + \mu_S$.

**Step 4 (Four-way partition of the cross part).** Fix a distinct tuple $\mathbf{s}_A = (i_1, \dots, i_{q_A})$ and an i.i.d. tuple $\mathbf{s}_B = (j_1, \dots, j_{q_B})$.
- For every $i \notin \{i_1, \dots, i_{q_A}\}$ and $j \in [r_B]$, $U_i$ is never called, so Lemma 2.2 gives $|\mathbb{E}_{U_i}\langle V_j U_i|\rho^{(\mathbf{s}_A, \mathbf{s}_B)}_{01}|U_i V_j\rangle| \le \frac{1}{2d^2}$.
- For each $a \in [q_A]$, decompose $\rho^{(\mathbf{s}_A, \mathbf{s}_B)} = \sum_{t=0}^{q_B} \rho^{(a, t)}$ ($\rho^{(a, t)} \succeq 0$) according to the classical stopping time $T_a \in \{0, \dots, q_B\}$ equal to the number of calls to $B$ made strictly **before** the $a$-th call to $A$. Recording classical instrument history inside $M'$, each $\rho^{(a, t)}$ applies $U_{i_a}$ to a subnormalized pre-call state $\omega^{(a, t)}_{R A_I(a) M'}$ ($p_{a, t} := \operatorname{Tr}\omega^{(a, t)}$, $\sum_{t=0}^{q_B} p_{a, t} = 1$) followed by a CPTP post-call map $\mathcal{D}^{(a, t)} : A_O(a) M' \to CF$ with trace-non-increasing control-diagonal CP blocks $\mathcal{E}_0^{(a, t)}, \mathcal{E}_1^{(a, t)}$. Because $i_1, \dots, i_{q_A}$ are distinct:
  - $\omega^{(a, t)}$ depends only on $(U_{i_{<a}}, V, \mathbf{s}_{A, <a}, \mathbf{s}_{B, \le t})$ — **independent of $(U_{i_a}, U_{i_{>a}}, \mathbf{s}_{B, >t})$**.
  - $\mathcal{D}^{(a, t)}$ depends only on $(U_{i_{>a}}, V, \mathbf{s}_{A, >a}, \mathbf{s}_{B, >t})$ — **independent of $U_{i_a}$**.

  Put $J_{\mathrm{pre}}(t) := \{j_1, \dots, j_t\}$ and $J_{\mathrm{post}}(t) := \{j_{t+1}, \dots, j_{q_B}\}$ (sets of distinct indices in $[r_B]$), partitioning $[r_B]$ into four disjoint sets:
  1. $J_{\mathrm{unused}} := [r_B] \setminus (J_{\mathrm{pre}}(t) \cup J_{\mathrm{post}}(t))$,
  2. $J_{\mathrm{pre\text{-}only}}(t) := J_{\mathrm{pre}}(t) \setminus J_{\mathrm{post}}(t)$,
  3. $J_{\mathrm{post\text{-}only}}(t) := J_{\mathrm{post}}(t) \setminus J_{\mathrm{pre}}(t)$,
  4. $J_{\mathrm{both}}(t) := J_{\mathrm{pre}}(t) \cap J_{\mathrm{post}}(t)$.

We bound the four contributions:
- **Unused pairs** ($i \notin \mathbf{s}_A$ or $j \in J_{\mathrm{unused}}$): By Lemma 2.2 (with $\sum_t p_{a, t} = 1$), each pair contributes at most $\frac{1}{2d^2}$, giving total magnitude at most $\dfrac{r_A r_B}{2 d^2}$.
- **Joint Cauchy–Schwarz helper:** For any family $J(a, t) \subseteq [r_B]$, since $\rho^{(a, t)} \succeq 0$ gives $|\langle V_j U_{i_a}|\rho^{(a,t)}_{01}|U_{i_a} V_j\rangle| \le \sqrt{\langle V_j U_{i_a}|\rho^{(a,t)}_{00}|V_j U_{i_a}\rangle}\sqrt{\langle U_{i_a} V_j|\rho^{(a,t)}_{11}|U_{i_a} V_j\rangle}$, Cauchy–Schwarz over $(\mathbf{s}_A, \mathbf{s}_B, U, V, a, t, j)$ pairs the $00$-sum with the $11$-sum. Dropping $j \in J(a, t)$, summing over $t$ ($\sum_t \rho^{(a,t)} = \rho^{(\mathbf{s}_A, \mathbf{s}_B)}$), and using distinctness of $i_1, \dots, i_{q_A}$ bounds the full $00$-sum by $\mathbb{E}\|S_0^\dagger S_0\|_\infty \le 1 + \mu_S$, and symmetrically the full $11$-sum by $1 + \mu_S$.
- **`Pre-only` ($J_{\mathrm{pre\text{-}only}}(t)$):** Fix $a, \mathbf{s}_A, \mathbf{s}_B, U_{\setminus i_a}, j \in \{j_1, \dots, j_{q_B}\}, V_{\setminus j}$, and set $m_j(\mathbf{s}_B) := \#\{b \in [q_B] : j_b = j\} \ge 1$. For each $t$ with $j \in J_{\mathrm{pre\text{-}only}}(t)$ (equivalently $t \ge b_{\max}(j) := \max\{b : j_b = j\}$, known classically from $\mathbf{s}_B$ at stopping time $T_a = t$), Lemma 2.1(2) gives
  $$
  \mathbb{E}_{U_{i_a}}\langle V_j U_{i_a}|\rho^{(a,t)}_{00}|V_j U_{i_a}\rangle
  \;\le\; \langle V_j|(\mathrm{id} \otimes \mathcal{E}_0^{(a,t)})(\Pi^{\Phi^+} \otimes \nu^{(a,t)}_{M'})|V_j\rangle + \frac{p_{a,t}}{d^2 - 1}.
  $$
  Define a single subnormalized adaptive $m_j(\mathbf{s}_B) \to 1$ unitary SAR protocol $\mathcal{P}_{V_j}$ for $V_j$ (treating $U_{\setminus i_a}, V_{\setminus j}$ as known gates): run $Q$ up to the random time $T_a = t$; if $t < b_{\max}(j)$, set an orthogonal 1-bit flag to $|\mathrm{abort}\rangle$ (padding all remaining calls to $V_j$ with dummy $|0\rangle$); otherwise measure $R A_I(a)$ with $\{\Pi^{\Phi^+}, I - \Pi^{\Phi^+}\}$, routing failure to $|\mathrm{abort}\rangle$ and keeping $(t, M')$ on success (all $m_j(\mathbf{s}_B)$ calls to $V_j$ have already occurred). On retrieval, inject the online input into $A_O(a)$ and run $\mathcal{E}_0^{(a, t)}$ (zero calls to $V_j$), outputting $I_F/d$ on $|\mathrm{abort}\rangle$ or trace defect. Summing over $t \ge b_{\max}(j)$, taking $\mathbb{E}_{V_j}$, and applying **Lemma 2.5**:
  $$
  \sum_{t : j \in J_{\mathrm{pre\text{-}only}}(t)} \mathbb{E}_{U_{i_a}, V_j}\langle V_j U_{i_a}|\rho^{(a,t)}_{00}|V_j U_{i_a}\rangle
  \;\le\; F_{\mathrm{dSAR}}(m_j(\mathbf{s}_B)) + \sum_{t : j \in J_{\mathrm{pre\text{-}only}}(t)}\frac{\mathbb{E}_{V_j} p_{a,t}}{d^2 - 1}
  \;\le\; \frac{m_j(\mathbf{s}_B) + 1}{d^2} + \sum_{t : j \in J_{\mathrm{pre\text{-}only}}(t)}\frac{\mathbb{E}_{V_j} p_{a,t}}{d^2 - 1}.
  $$
  Take $\mathbb{E}_{U_{\setminus i_a}, V_{\setminus j}}$ (so $\mathbb{E}_{U, V}[p_{a, t}]$ is independent of $j$), then swap sums over $j$ and $t$ using $\sum_{m_j \ge 1}(m_j + 1) \le 2 q_B$, $|J_{\mathrm{pre\text{-}only}}(t)| \le t \le q_B$, $\sum_t p_{a,t} = 1$, and $\frac{1}{d^2 - 1} \le \frac{4}{3 d^2}$ ($d \ge 2$). Summing over $a \in [q_A]$ and taking $\mathbb{E}_{\mathbf{s}_A, \mathbf{s}_B}$ yields
  $$
  \mathbb{E}\sum_{a, t}\sum_{j \in J_{\mathrm{pre\text{-}only}}(t)} \langle V_j U_{i_a}|\rho^{(a,t)}_{00}|V_j U_{i_a}\rangle
  \;\le\; q_A\!\left(\frac{2 q_B}{d^2} + \frac{q_B}{d^2 - 1}\right) \;\le\; \frac{10\,q_A q_B}{3 d^2}.
  $$
- **`Post-only` ($J_{\mathrm{post\text{-}only}}(t)$):** For fixed $(a, t, \mathbf{s}_A, \mathbf{s}_B, U_{\setminus i_a}, V)$, Lemma 2.1(1) gives $\mathbb{E}_{U_{i_a}}\langle U_{i_a} V_j|\rho^{(a,t)}_{11}|U_{i_a} V_j\rangle \le \langle V_j|\omega^{(a,t)}_{R A_I(a)}|V_j\rangle + \frac{p_{a,t}}{d^2-1}$. For $j \in J_{\mathrm{post\text{-}only}}(t)$, $j \notin J_{\mathrm{pre}}(t)$, so $\omega^{(a,t)}$ is independent of $V_j$ and $\mathbb{E}_{V_j}\langle V_j|\omega^{(a,t)}_{R A_I(a)}|V_j\rangle = \frac{1}{d^2}\mathbb{E}_{V_j} p_{a,t}$. Summing over $j$ ($\le q_B - t \le q_B$), $t$, and $a$ gives $\le q_A q_B\big(\frac{1}{d^2} + \frac{1}{d^2-1}\big) \le \frac{7\,q_A q_B}{3 d^2}$.
- **`Both` ($J_{\mathrm{both}}(t)$) — $A$-input shelving:** Fix the **full** tuple $\mathbf{s}_B$ together with $(a, t, \mathbf{s}_A, U_{\setminus i_a}, V)$ (since $\rho^{(a,t)}_{11}$ and $J_{\mathrm{both}}(t)$ depend on $\mathbf{s}_{B, >t}$), and apply Lemma 2.1(1) to each $j \in J_{\mathrm{both}}(t)$:
  $$
  \sum_{j \in J_{\mathrm{both}}(t)} \mathbb{E}_{U_{i_a}}\langle U_{i_a} V_j|\rho^{(a,t)}_{11}|U_{i_a} V_j\rangle
  \;\le\; \sum_{j \in J_{\mathrm{pre}}(t)} \mathbf{1}[j \in \mathbf{s}_{B, >t}]\left(\langle V_j|\omega^{(a,t)}_{R A_I(a)}|V_j\rangle + \frac{p_{a,t}}{d^2 - 1}\right).
  $$
  Now take $\mathbb{E}_{\mathbf{s}_{B, >t}}$ conditioned on $\mathbf{s}_{B, \le t}$: since $\omega^{(a,t)}$ and $p_{a,t}$ are independent of $\mathbf{s}_{B, >t}$ and $\Pr[j \in \mathbf{s}_{B, >t}] = 1 - (1 - r_B^{-1})^{q_B - t} \le q_B/r_B$, while $\sum_{j \in J_{\mathrm{pre}}(t)} |V_j\rangle\langle V_j| \preceq \Pi_V$ and $|J_{\mathrm{pre}}(t)| \le q_B$, summing over $t \in \{0, \dots, q_B\}$ ($\sum_t \omega^{(a,t)} = \omega^{(a)}$, $\sum_t p_{a,t} = 1$) and taking $\mathbb{E}_{U_{i_{<a}}}$ gives
  $$
  \mathbb{E}\sum_{a,t}\sum_{j \in J_{\mathrm{both}}(t)}\langle U_{i_a} V_j|\rho^{(a,t)}_{11}|U_{i_a} V_j\rangle
  \;\le\; \frac{q_B}{r_B}\,\mathbb{E}_{\mathbf{s}_B, V}\!\left[\sum_{a=1}^{q_A}\operatorname{Tr}\!\Big((\Pi_V)_{R A_I(a)}\,\mathbb{E}_{U_{i_{<a}}}[\omega^{(a)}_{R A_I(a)}]\Big)\right] + \frac{q_A q_B^2}{r_B(d^2 - 1)}.
  $$
  For fixed $(\mathbf{s}_B, V)$, run $Q$ with $V_{j_b}$ for each call $b$ to $B$ and the CPTP shelving map $\tilde{\Omega}_a(\tau_{A_I(a)}) := \tau_{A_a} \otimes \frac{I_{A_O(a)}}{d}$ for each call $a \in [q_A]$ to $A$, producing a normalized state $\Upsilon_{R A_1 \cdots A_{q_A}}(\mathbf{s}_B, V)$. Since $\operatorname{Tr}_{A_c} \circ \tilde{\Omega}_c = \Omega = \mathbb{E}_{U_{i_c}}[\mathrm{Ad}_{U_{i_c}}]$ for $c < a$ and all post-$a$ operations are TP, $\Upsilon_{R A_a}(\mathbf{s}_B, V) = \mathbb{E}_{U_{i_{<a}}}[\omega^{(a)}_{R A_I(a)}]$ identically for every $a \in [q_A]$. Hence
  $$
  \sum_{a=1}^{q_A}\operatorname{Tr}\!\big((\Pi_V)_{R A_a}\Upsilon_{R A_a}(\mathbf{s}_B, V)\big)
  \;=\; \operatorname{Tr}\!\left(\Upsilon_{R A_1 \cdots A_{q_A}}\sum_{a=1}^{q_A}(\Pi_V)_{R A_a}\right)
  \;\le\; \left\|\sum_{a=1}^{q_A}(\Pi_V)_{R A_a}\right\|_\infty.
  $$
  Taking $\mathbb{E}_{\mathbf{s}_B, V}$ and combining with the Cauchy–Schwarz helper proves (4.1). $\square$

---

<a id="theorems-4-2-to-4-5"></a>
### 4.2 Direct Specializations: Theorems 4.2, 4.3, 4.4, and 4.5

**Theorem 4.2 (Adaptive $q_A = 1$: Dimension-Optimal $q_B = \Omega(\delta^4 d^2)$, Log-Free; ASB-11).** *For every $d \ge 2$ and every $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), any adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ making at most $q_A = 1$ call to $A$ and at most $q_B$ calls to $B$ (with arbitrary adaptive splitting before and after $A$) and satisfying $\operatorname{err}(Q; d) \le \varepsilon$ must obey*
$$
q_B \;=\; \Omega\!\left(\left(\tfrac{1}{2} - \varepsilon\right)^4 d^2\right),
$$
*with no logarithmic factors, already when $A$ is a single Haar unitary and $B$ is a uniform mixture of $\Theta(\delta^2 d^2)$ Haar unitaries.* *(Uses Lemma 2.5 / Bisio et al. 2010.)*

*Proof.* First, $q_B \ge 1$ whenever $\varepsilon < \frac{1}{2}$ (if $q_B = 0$, testing $A = \mathrm{id}$ and $B \in \{\mathrm{id}, \mathrm{Ad}_Z\}$ on $|0\rangle_C |+\rangle_T$ yields orthogonal switch outputs, forcing $\operatorname{err} \ge \frac{1}{2}$). Pick $c_2 \in (0, \min(c_1, 1/3)]$ small enough that $2 C_{\mathrm{Gram}}(\sqrt{c_2} + c_2/2) \le \frac{1}{3}$ (so $2\mu_S \le \frac{\delta}{3}$, $\frac{r_B}{2d^2} \le \frac{c_2 \delta^2}{2} \le \frac{\delta}{6}$, and $1 + \mu_S \le \frac{3}{2}$). If $c_2 \delta^2 d^2 < 1$, then $q_B \ge 1 > c_2 \delta^2 d^2 \ge 4 c_2 \delta^4 d^2$ holds trivially. Otherwise set $r_A := 1$ and $r_B := \lfloor c_2 \delta^2 d^2 \rfloor \ge \frac{1}{2} c_2 \delta^2 d^2$ (note $r_A r_B \le c_1 d^2 \le d^2$). In (4.1), $q_A(q_A - 1)/(2r_A) = 0$ and $\Phi(1, r_B, d) = \mathbb{E}_V\|G_V\|_\infty \le 1 + \mu_S \le \frac{3}{2}$. Thus $\operatorname{err}(Q; d) \le \frac{1}{2} - \delta$ forces
$$
\frac{\delta}{2} \;\le\; \sqrt{\frac{3}{2}}\!\left(\sqrt{\frac{10\,q_B}{3 d^2}} + \sqrt{\frac{7\,q_B}{3 d^2}} + \sqrt{\frac{q_B}{r_B}\!\left(\frac{3}{2} + \frac{q_B}{d^2 - 1}\right)}\right).
$$
Since $r_B \le c_2 \delta^2 d^2 \le d^2$, this forces $q_B / r_B = \Omega(\delta^2)$, i.e., $q_B = \Omega(\delta^4 d^2)$. $\square$

---

**Theorem 4.3 (Two-Sided Fresh Bound — Log-Free & Bisio-Free; ASB-11).** *For every $d \ge 2$, $\varepsilon \in [0, \frac{1}{2})$, and any adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ making at most $q_A$ calls to $A$ and $q_B$ calls to $B$ with $\operatorname{err}(Q; d) \le \varepsilon$,*
$$
q_A q_B \;=\; \Omega\!\left(\left(\tfrac{1}{2} - \varepsilon\right)^2 d\right),
\qquad\text{hence}\qquad
Q_\varepsilon(\mathcal{S}_d) \;=\; \Omega\!\left(\left(\tfrac{1}{2} - \varepsilon\right) d^{1/2}\right).
$$
*(Completely Bisio-free; strengthens Li [`arXiv:2611.16229`](https://arxiv.org/abs/2611.16229) Thm. 2 from $d^{1/4}$ to $d^{1/2}$ on mixed-unitary channels, and achieves a sharper $\delta$-exponent than Cor. 3.5 when $\delta \ll d^{-1/4}$.)*

*Proof.* By symmetry assume $1 \le q_A \le q_B$ (as $q_A, q_B \ge 1$ when $\varepsilon < \frac{1}{2}$). Let $c_2 \in (0, \min(1, 1/3)]$ satisfy $2 C_{\mathrm{Gram}}(\sqrt{c_2} + c_2/2) \le \frac{1}{3}$ (so $2\mu_S + \frac{r_A r_B}{2d^2} \le \frac{\delta}{2}$ and $1 + \mu_S \le \frac{3}{2}$ whenever $r_A r_B \le c_2 \delta^2 d^2$). If $q_B > \frac{\sqrt{c_2}}{2}\delta d$, then $q_A q_B \ge q_B > \frac{\sqrt{c_2}}{2}\delta d \ge \sqrt{c_2}\,\delta^2 d$ holds immediately.

Otherwise $q_B \le \frac{\sqrt{c_2}}{2}\delta d$, so $\sqrt{c_2}\,\delta d\,\frac{q_A}{q_B} \ge 2 q_A \ge 2$ and $\sqrt{c_2}\,\delta d\,\frac{q_B}{q_A} \ge 2 q_B \ge 2$. Set explicit integer floors
$$
r_A \;:=\; \left\lfloor \sqrt{c_2}\,\delta d\,\frac{q_A}{q_B} \right\rfloor \;\ge\; \frac{\sqrt{c_2}}{2}\,\delta d\,\frac{q_A}{q_B} \;\ge\; q_A,
\qquad
r_B \;:=\; \left\lfloor \sqrt{c_2}\,\delta d\,\frac{q_B}{q_A} \right\rfloor \;\ge\; \frac{\sqrt{c_2}}{2}\,\delta d\,\frac{q_B}{q_A} \;\ge\; q_B,
$$
which satisfy $r_A r_B \le c_2 \delta^2 d^2 \le d^2$. Follow Steps 1–3 of Theorem 4.1, sampling **both** $\mathbf{s}_A$ and $\mathbf{s}_B$ **without replacement** (total variation cost $\le \frac{q_A(q_A - 1)}{2 r_A} + \frac{q_B(q_B - 1)}{2 r_B}$). In the fresh process every used $U_{i_a}$ and $V_{j_b}$ is called **exactly once**. Unused pairs contribute $\le \frac{r_A r_B}{2d^2}$ by Lemma 2.2. For each of the $q_A q_B$ used pairs $(i_a, j_b)$, split $\rho^{(\mathbf{s}_A, \mathbf{s}_B)} = \rho^{(a \prec b)} + \rho^{(b \prec a)}$ into PSD subnormalized blocks:
- On $a \prec b$: decompose by the stopping time $T_a < b$ of call $A_a$ and apply **Lemma 2.1(1)** to $U = U_{i_a}$ with $W = V_{j_b}$ (independent of $\omega^{(a, T_a)}$), yielding $\mathbb{E}_{U_{i_a}, V_{j_b}}\langle U_{i_a} V_{j_b}|\rho^{(a\prec b)}_{11}|U_{i_a} V_{j_b}\rangle \le \big(\frac{1}{d^2} + \frac{1}{d^2 - 1}\big)\mathbb{E}\operatorname{Tr}\rho^{(a\prec b)} \le \frac{7}{3 d^2}$.
- On $b \prec a$: **swap $(A, B)$** — decompose by the stopping time of call $B_b$ (with $s < a$ calls to $A$ strictly before $B_b$) and apply **Lemma 2.1(1)** directly to $U = V_{j_b}$ with $W = U_{i_a}$ (independent of $\tilde\omega^{(b, s)}$). This requires **zero** appeal to Bisio et al. or $F_{\mathrm{dSAR}}(1)$ and yields the exact symmetric constant $\mathbb{E}_{U_{i_a}, V_{j_b}}\langle V_{j_b} U_{i_a}|\rho^{(b\prec a)}_{00}|V_{j_b} U_{i_a}\rangle \le \frac{7}{3 d^2}$.

Applying block-PSD Cauchy–Schwarz to each half gives
$$
\operatorname{err}(Q; d) \;\ge\; \frac{1}{2} - 2\mu_S - \frac{r_A r_B}{2 d^2} - 2\sqrt{(1 + \mu_S)\,\frac{7\,q_A q_B}{3 d^2}} - \frac{q_A(q_A - 1)}{2 r_A} - \frac{q_B(q_B - 1)}{2 r_B}.
$$
Hence $\frac{\delta}{2} \le 2\sqrt{\frac{7 q_A q_B}{2 d^2}} + \frac{2 q_A q_B}{\sqrt{c_2}\,\delta d}$. Since $\frac{q_A q_B}{d^2} \le \frac{q_A q_B}{2 d}$, this forces $q_A q_B = \Omega(\delta^2 d)$. Padding any variable-split budget $q_A + q_B \le q$ to $(q, q)$ yields $Q_\varepsilon(\mathcal{S}_d) = \Omega(\delta d^{1/2})$. $\square$

---

**Theorem 4.4 (Log-Free One-Sided Fresh Bound; ASB-11).** *There exists an absolute constant $c_3 > 0$ such that for every $d \ge 2$, $\varepsilon \in [0, \frac{1}{2})$, and any adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ with per-slot budgets $q_A, q_B \ge 1$ and $\operatorname{err}(Q; d) \le \varepsilon$,*
$$
q_A^3 q_B \;\ge\; c_3\,\left(\frac{1}{2} - \varepsilon\right)^5 d^2.
$$
*(Uses Lemma 2.5 / Bisio et al. 2010; improved to $q_A^2 q_B = \Omega(\delta^6 d^2)$ in Theorem 4.6(1) below.)*

*Proof.* The case $q_A = 1$ follows from Theorem 4.2 ($\delta^4 > \delta^5$). Assume $q_A \ge 2$ and suppose for contradiction $q_A^3 q_B < c_3 \delta^5 d^2$. Take $c_2 \in (0, \min(1, 1/3)]$ with $C_{\mathrm{Gram}}(\sqrt{c_2} + c_2/2) \le \frac{1}{6}$, and set $r_A := \lceil 4 q_A^2/\delta \rceil$ and $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor$. Since $q_A^2/\delta \ge 8$, $\frac{4 q_A^2}{\delta} \le r_A \le \frac{5 q_A^2}{\delta} \le \frac{5 q_A^3 q_B}{\delta} < 5 c_3 \delta^4 d^2 \le \frac{c_2}{2}\delta^2 d^2$ for $c_3 \le c_2/10$, ensuring $r_B \ge 2$, $r_B \ge \frac{c_2 \delta^3 d^2}{10 q_A^2}$, and $r_A r_B \le c_2 \delta^2 d^2$. Insert the trivial bound $\Phi(q_A, r_B, d) \le q_A \mathbb{E}\|G_V\|_\infty \le \frac{3}{2} q_A$ into (4.1):
- $2\mu_S + \frac{q_A(q_A - 1)}{2 r_A} + \frac{r_A r_B}{2 d^2} \le \frac{\delta}{3} + \frac{\delta}{8} + \frac{\delta}{12} = \frac{13}{24}\delta$, leaving $\frac{11}{24}\delta$.
- $\frac{q_A q_B}{d^2} < c_3 \delta^5$, $\frac{q_B}{r_B}\cdot\frac{3}{2} q_A \le \frac{15 q_A^3 q_B}{c_2 \delta^3 d^2} < \frac{15 c_3}{c_2}\delta^2$, and $\frac{q_A q_B^2}{r_B(d^2 - 1)} \le \frac{40 c_3^2}{3 c_2}\delta^7$.

Choosing $c_3$ sufficiently small makes the square-root sum strictly less than $\frac{11}{24}\delta$, contradicting $\operatorname{err}(Q; d) \le \frac{1}{2} - \delta$. $\square$

---

**Theorem 4.5 (One-Sided Fresh + Pairwise Monogamy; ASB-11).** *There exists an absolute constant $c_4 > 0$ such that for every $d \ge 2$, $\varepsilon \in [0, \frac{1}{2})$, and any adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ with per-slot budgets $q_A, q_B \ge 1$ and $\operatorname{err}(Q; d) \le \varepsilon$,*
$$
q_A^2 q_B \;\ge\; c_4\, d^2 \min\!\left(\delta^5,\; \frac{\delta^{7/2}}{\sqrt{\ln(2d)}}\right).
$$
*(Note: the proof does not require $q_A \le q_B$. Setting $q_A = q_B = q$ recovers $Q_\varepsilon(\mathcal{S}_d) = \Omega(\delta^{5/3} d^{2/3} / (\ln(2d))^{1/6})$, which removes its log factor via Proposition 5.1 below and is superseded in dimension scaling by Corollary 3.5's $\Omega(\delta^3 d)$.)*

*Proof.* The case $q_A = 1$ is Theorem 4.2. Assume $q_A \ge 2$ and suppose for contradiction $q_A^2 q_B < c_4 d^2 \min(\delta^5, \delta^{7/2}/\sqrt{\ln(2d)})$. Pick $c_2 \in (0, \min(c_1, 1/3)]$ with $C_{\mathrm{Gram}}(\sqrt{c_2} + c_2/2) \le \frac{1}{6}$, and set $r_A := \lceil 4 q_A^2/\delta \rceil$ and $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor$. As above, for $c_4 \le c_2/10$, $\frac{4 q_A^2}{\delta} \le r_A \le \frac{5 q_A^2}{\delta} < 5 c_4 \delta^4 d^2 \le \frac{c_2}{2}\delta^2 d^2$, giving $r_B \ge 2$, $r_B \ge \frac{c_2 \delta^3 d^2}{10 q_A^2}$, and $r_A r_B \le c_2 \delta^2 d^2 \le c_1 d^2$. Substituting Lemma 2.4 (with $\ln(2 r_B d) \le \ln(2 d^3) \le 3\ln(2d)$ for $d \ge 2$) into (4.1):
1. $2\mu_S + \frac{q_A(q_A - 1)}{2 r_A} + \frac{r_A r_B}{2 d^2} \le \frac{13}{24}\delta$ and $1 + \mu_S \le \frac{13}{12} < 2$.
2. $\frac{10 q_A q_B}{3 d^2} < \frac{10}{3} c_4 \delta^5$ and $\frac{7 q_A q_B}{3 d^2} < \frac{7}{3} c_4 \delta^5$.
3. In the `both` term:
   - $\dfrac{3 q_B}{2 r_B} \le \dfrac{15 q_A^2 q_B}{c_2 \delta^3 d^2} < \dfrac{15 c_4}{c_2}\delta^2$;
   - $C_{\mathrm{mon}}\dfrac{q_A q_B \sqrt{\ln(2 r_B d)}}{d\sqrt{r_B}} \le C_{\mathrm{mon}}\dfrac{\sqrt{30}\,q_A^2 q_B\sqrt{\ln(2d)}}{\sqrt{c_2}\,\delta^{3/2} d^2} < C_{\mathrm{mon}}\dfrac{\sqrt{30}\,c_4}{\sqrt{c_2}}\delta^2$;
   - $\dfrac{q_B}{r_B}\cdot 2 q_A r_B e^{-c'' d^2} = 2 q_A q_B e^{-c'' d^2} < 2 c_4 \delta^5 d^2 e^{-c'' d^2} \le C_{\mathrm{tail}} c_4 \delta^2$ (since $\sup_{d\ge 2} d^2 e^{-c'' d^2} < \infty$);
   - $\dfrac{q_A q_B^2}{r_B(d^2 - 1)} = \dfrac{q_B}{r_B}\cdot\dfrac{q_A q_B}{d^2 - 1} < \dfrac{40 c_4^2}{3 c_2}\delta^7$.

Choosing $c_4 > 0$ sufficiently small makes each of the three $\sqrt{2}\sqrt{\cdot}$ terms at most $\frac{\delta}{7}$; since $\frac{3}{7} < \frac{11}{24}$, $\operatorname{err}(Q; d) > \frac{1}{2} - \delta = \varepsilon$, contradiction. $\square$

---

<a id="theorem-4-6"></a>
### 4.3 Theorem 4.6 (Sharper Highly-Asymmetric Curve for $1 \le q_A \le q_B$)

Replacing Case 4 ($\mathcal{I}_4$: $m_i = 1, n_j \ge 2$) of Theorem 3.4 with Theorem 4.1's three-way split (`pre-only`, `post-only`, `both`) on singleton-$A$ slots conditioned on $U_{\mathrm{mult}}$ eliminates the birthday penalty on $A$ completely, taking $r_A = \lceil K q_A / \delta^2 \rceil$ instead of $\Theta(q_A^2/\delta)$ and sharpening Theorem 4.5 across all $1 \le q_A \le q_B$.

**Theorem 4.6 (One-Sided Multi-Call $P_\perp$ + Singleton Shelving; ASB-11).** *There exist absolute constants $c_2', c_2'' > 0$ such that for every $d \ge 2$, every $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), and every adaptive circuit $Q \in \mathrm{QC\text{-}CC}$ with per-slot budgets $1 \le q_A \le q_B$ and $\operatorname{err}(Q; d) \le \varepsilon$ (already on uniform mixtures of $SU(d)$ unitaries):*
1. *(Log-free, without Lemma 2.4):*
   $$
   q_A^2 q_B \;\ge\; c_2'\,\delta^6\,d^2.
   $$
2. *(With pairwise monogamy, Lemma 2.4):*
   $$
   q_A^{3/2} q_B \;\ge\; c_2''\, d^2 \min\!\left(\delta^6,\; \frac{\delta^4}{\sqrt{\ln(2d)}}\right).
   $$
*(Uses Lemma 2.5 / Bisio et al. 2010 inside the `pre-only` bound. Note that when $q_A = 1$, Theorem 4.2 already gives the stronger log-free $q_B = \Omega(\delta^4 d^2)$.)*

*Proof.* For $q_A = 1$, Theorem 4.2 applies directly (as $\delta^4 \ge \delta^6$ and $\delta^4 \ge \delta^4/\sqrt{\ln(2d)}$). Assume $2 \le q_A \le q_B$. Keep Cases 1 (`unused`: $\le \frac{r_A r_B}{2 d^2}$) and 3 (`multi-call A`, $2 \le m_i \le \lfloor d/2\rfloor, n_j \ge 1$: $\le \sqrt{(1+\mu_S)\Delta_A}$) of Theorem 3.4 unchanged, conditioning only on $\mathcal{G}_{\mathrm{mult}, A} := \{\forall i \in [r_A],\; m_i(\mathbf{s}_A) \le \lfloor d/2\rfloor\}$ (note Case 3 never constrains $n_j$). Merge Cases 2 and 4 into $\mathcal{I}_{\mathrm{sing}\text{-}A} := \{(i, j) : m_i = 1,\; n_j \ge 1\}$. For every fixed $(\mathbf{s}_A, \mathbf{s}_B)$ and every $a \in \mathrm{Sing}_A(\mathbf{s}_A)$, $U_{i_a}$ is called **once** and is independent of all other unitaries $U_{\setminus i_a}$ (including $U_{\mathrm{mult}}$) and all $V$. Repeating Step 4 of Theorem 4.1 on $\mathrm{Sing}_A$ (conditioning on $U_{\mathrm{mult}}$ as fixed gates in the shelving step, exactly as in Lemma 3.3 Step 2):
- `pre-only`: $\le \frac{10 q_A q_B}{3 d^2}$ (via Lemma 2.1(2) and Lemma 2.5),
- `post-only`: $\le \frac{7 q_A q_B}{3 d^2}$ (via Lemma 2.1(1)),
- `both`: $\le \frac{q_B}{r_B}\,\Phi(q_A, r_B, d) + \frac{q_A q_B^2}{r_B(d^2 - 1)}$, using $\sum_{a\in\mathrm{Sing}_A}\operatorname{Tr}((\Pi_V)_{R A_a}\Upsilon_{R A_a}) \le \big\|\sum_{a\in\mathrm{Sing}_A}(\Pi_V)_{R A_a}\big\|_\infty \le \big\|\sum_{a=1}^{q_A}(\Pi_V)_{R A_a}\big\|_\infty$.

Choose $c_2 \in (0, \min(c_1, 1/16)]$ as in Corollary 3.5 ($2\mu_S \le \frac{\delta}{3}$, $1 + \mu_S \le \frac{13}{12} < 2$), set $K := 4000$, and suppose for contradiction either $q_A^2 q_B < c_2'\delta^6 d^2$ (Part 1) or $q_A^{3/2} q_B < c_2'' d^2 \min(\delta^6, \delta^4/\sqrt{\ln(2d)})$ (Part 2). Taking $c_2', c_2''$ small enough forces $d \ge 4$ large enough that $2 c_2 d^2 e^{-c'' d^2} \le 10^{-4}$ and $q_A \le (c d^2)^{2/5} < \lfloor d/2\rfloor + 1 = k_*$ (so $\eta_{\mathrm{high}, A} = 0$ identically). Set $r_A := \lceil K q_A / \delta^2 \rceil \le \frac{2K q_A}{\delta^2}$. Under Part 1, $q_A^3 < c_2'\delta^6 d^2$ gives $\delta^6 d^2 > 8/c_2'$ and $\frac{2K q_A / \delta^2}{(c_2/2)\delta^2 d^2} < \frac{4K(c_2')^{1/3}}{c_2}\delta^2(\delta^6 d^2)^{-2/3} < \frac{K c_2'}{4 c_2} \le 1$; under Part 2, $q_A^{5/2} < c_2''\delta^6 d^2$ gives $\delta^6 d^2 > 1/c_2''$ and $\frac{2K q_A/\delta^2}{(c_2/2)\delta^2 d^2} < \frac{4K(c_2'')^{2/5}}{c_2}\delta^2(\delta^6 d^2)^{-3/5} < \frac{K c_2''}{c_2} \le 1$. Thus $r_A \le \frac{c_2}{2}\delta^2 d^2$, so $r_B := \lfloor c_2 \delta^2 d^2 / r_A \rfloor \ge \frac{c_2 \delta^4 d^2}{4K q_A}$, $r_A r_B \le c_2 \delta^2 d^2 \le c_1 d^2$, and $\Delta_A < 0.005\,\delta^2$.
- For **(1)**, using $\Phi(q_A, r_B, d) \le q_A \mathbb{E}\|G_V\|_\infty \le \frac{3}{2} q_A$: $\frac{q_B}{r_B}\cdot\frac{3}{2} q_A \le \frac{6K q_A^2 q_B}{c_2 \delta^4 d^2} < \frac{6K c_2'}{c_2}\delta^2$.
- For **(2)**, using Lemma 2.4 and $\ln(2 r_B d) \le \ln(2 d^3) \le 3\ln(2d)$:
  $$
  \frac{q_B}{r_B}\Phi(q_A, r_B, d)
  \;\le\; \frac{6K q_A q_B}{c_2 \delta^4 d^2}
  + C_{\mathrm{mon}}\frac{2\sqrt{3K}\,q_A^{3/2} q_B \sqrt{\ln(2d)}}{\sqrt{c_2}\,\delta^2 d^2}
  + 2 q_A q_B e^{-c'' d^2}
  \;=\; O(c_2''\,\delta^2).
  $$
In both cases $\frac{q_A q_B^2}{r_B(d^2 - 1)} = \frac{q_B}{r_B}\frac{q_A q_B}{d^2 - 1} = O(c^2 \delta^8)$ and $\frac{q_A q_B}{d^2} < c\delta^6$. Choosing $c_2', c_2'' > 0$ sufficiently small yields $\operatorname{err}(Q; d) > \frac{1}{2} - \delta = \varepsilon$, a contradiction. $\square$

---

<a id="5-log-free-pairwise-monogamy-and-exact-separable-ceiling"></a>
## 5. Log-Free Pairwise Monogamy ($r \le d$) and Exact Separable Ceiling

While Theorem 3.4 completely bypasses Lemma 2.4, we also record two standalone random-matrix properties of the random unitary subspace operator $\Pi_V := \sum_{j=1}^r |V_j\rangle\langle V_j|$ clarifying the logarithmic factor and large-$k$ asymptotics of $\Phi(k, r, d)$.

<a id="proposition-5-1"></a>
**Proposition 5.1 (Log-Free Pairwise Monogamy for $r \le d$).** *Let $d \ge 2$, $1 \le r \le d^2$, $V_1, \dots, V_r \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$, and $M := T^\dagger(\Pi_V)_{R A_2} T = \frac{1}{d^2}\sum_{j,k,l=1}^r |k\rangle\langle j| \otimes V_l V_k^\dagger V_j V_l^\dagger$ as in Lemma 2.4. There exists an absolute constant $C > 0$ such that*
$$
\mathbb{E}_V\|M\|_\infty \;\le\; C\,\frac{r}{d^2}\!\left(1 + \frac{r}{d}\right).
\tag{5.1}
$$
*In particular, for all $1 \le r \le d$, $\mathbb{E}_V\|M\|_\infty \le 2C\,r/d^2$ (log-free), and for $r \le \min(d, c_1 d^2)$,*
$$
\Phi(k, r, d) \;\le\; \frac{3}{2} + C'_{\mathrm{mon}}\,(k - 1)\,\frac{\sqrt{r}}{d} + 2 k r\, e^{-c'' d^2}.
$$

*(Remark: Substituting Proposition 5.1 into Theorem 4.5 directly removes $(\ln(2d))^{1/6}$ from the symmetric $d^{2/3}$ bound, since $q \ge \Omega(\delta\sqrt{d})$ (Theorem 4.3) gives $r_A = \lceil 4q^2/\delta\rceil = \Omega(\delta d)$ and hence $r_B = \lfloor c_2 \delta^2 d^2 / r_A \rfloor \le d$. Whether $\mathbb{E}\|M\|_\infty = O(r/d^2)$ remains log-free for $d < r \le c_1 d^2$ is open.)*

*Proof.* Split $M$ as in Lemma 2.4: the $j = k$, $l = k$, and $l = j$ sums have total norm $\le \frac{3r}{d^2}$. Decoupling $M_{\mathrm{dist}}$ via a uniform partition $[r] = S_1 \sqcup S_2$ and removing $-|S_2| I_{|S_1| d}$ (norm $\le r$) reduces to bounding $\mathbb{E}_{V_{S_1}}\mathbb{E}_{V_{S_2}}\|\mathcal{K}\|_\infty^2$, where $\mathcal{K} : \mathbb{C}^{|S_1| d} \to \mathbb{C}^{|S_2| d}$ stacks $K_l := [V_j V_l^\dagger]_{j \in S_1}$ ($l \in S_2$).

1. **Uniform column-frame bound on $V_{S_1}$:** Define $K_{\mathrm{fr}}(V_{S_1}) := \max_{\|x\|_2 = \|y\|_2 = 1} g_{xy}(V_{S_1})$, where $g_{xy}(V_{S_1}) := \big(\sum_{j \in S_1} |\langle y | V_j^\dagger | x \rangle|^2\big)^{1/2}$. By Minkowski's inequality, $g_{xy}$ is $1$-Lipschitz on $(SU(d)^{|S_1|}, d_2)$ with $\mathbb{E} g_{xy} \le \sqrt{\mathbb{E} g_{xy}^2} = \sqrt{|S_1|/d} \le \sqrt{r/d}$. By (2.2) ($c_M = 1/4$), $\Pr[g_{xy} \ge \sqrt{r/d} + t] \le 2 e^{-d t^2 / 4}$. Taking $1/6$-nets $\mathcal{N}_x, \mathcal{N}_y \subset S^{2d - 1}$ ($|\mathcal{N}_x||\mathcal{N}_y| \le 13^{4d}$), subadditivity in $x$ and $y$ gives $K_{\mathrm{fr}} \le \frac{1}{1 - 1/3}\max_{\mathcal{N}_x \times \mathcal{N}_y} g_{xy} = \frac{3}{2}\max_{\mathcal{N}_x \times \mathcal{N}_y} g_{xy}$. Setting $t_0 := \sqrt{4(4\ln 13 + 3)} \approx 7.283$, the event $\mathcal{G}_1 := \{K_{\mathrm{fr}} \le \frac{3}{2}(\sqrt{r/d} + t_0)\}$ satisfies $\Pr[\mathcal{G}_1^c] \le 2 e^{-3d}$. On $\mathcal{G}_1^c$, $\|\mathcal{K}\|_\infty^2 \le |S_1||S_2| \le r^2 \le d^4$, contributing $\le 2 d^4 e^{-3d} < 0.08$ for all $d \ge 2$.

2. **Lipschitz constant and net on $V_{S_2}$:** Condition on $V_{S_1} \in \mathcal{G}_1$. For any unit $|\alpha\rangle = \sum_{j \in S_1}|j\rangle|\alpha_j\rangle \in \mathbb{C}^{|S_1| d}$, put $M_\alpha := \sum_{j \in S_1}|\alpha_j\rangle\langle j|$ ($\|M_\alpha\|_F = 1$) and $f_\alpha(V_{S_2}) := \|\mathcal{K}|\alpha\rangle\|_2 = \big(\sum_{l \in S_2}\|\sum_{j \in S_1} V_j V_l^\dagger |\alpha_j\rangle\|_2^2\big)^{1/2}$. For any $X \in \mathbb{C}^{d \times d}$ and unit $|x\rangle \in \mathbb{C}^d$, setting $W_x := [V_j^\dagger |x\rangle]_{j \in S_1}$ (note $\|W_x\|_\infty^2 = \max_{\|y\|_2 = 1}\sum_{j \in S_1}|\langle y|V_j^\dagger|x\rangle|^2 \le K_{\mathrm{fr}}^2$),
   $$
   \left|\langle x|\sum_{j \in S_1} V_j X |\alpha_j\rangle\right|
   \;=\; \big|\operatorname{Tr}(X M_\alpha W_x^\dagger)\big|
   \;\le\; \|X\|_F \|M_\alpha\|_F \|W_x\|_\infty
   \;\le\; K_{\mathrm{fr}}\,\|X\|_F.
   $$
   By Minkowski's inequality over $l \in S_2$, $f_\alpha$ is $K_{\mathrm{fr}}$-Lipschitz on $(SU(d)^{|S_2|}, d_2)$ with $\mathbb{E}_{V_{S_2}} f_\alpha \le \sqrt{|S_2|\langle\alpha|G_{V, S_1} \otimes I_d|\alpha\rangle} \le \sqrt{r\|G_V\|_\infty}$. Taking a $1/4$-net $\mathcal{N}_\alpha \subset S^{2|S_1|d - 1}$ ($|\mathcal{N}_\alpha| \le 9^{2rd}$, so $\|\mathcal{K}\|_\infty \le \frac{4}{3}\max_{\alpha \in \mathcal{N}_\alpha} f_\alpha$),
   $$
   \Pr_{V_{S_2}}\!\left[\max_{\alpha \in \mathcal{N}_\alpha} f_\alpha \ge \sqrt{r\|G_V\|_\infty} + K_{\mathrm{fr}}\, s \,\middle|\, V_{S_1} \in \mathcal{G}_1\right]
   \;\le\; 2\cdot 9^{2rd}\,e^{-d s^2 / 4}.
   $$
   Integrating the tail above $s_0 := \sqrt{8 r \ln 9}$ gives $\mathbb{E}_{V_{S_2}}[\|\mathcal{K}\|_\infty^2 \mid V_{S_1} \in \mathcal{G}_1] = O\!\big(r\|G_V\|_\infty + K_{\mathrm{fr}}^2 r\big) = O\!\big(r\|G_V\|_\infty + r(1 + r/d)\big)$. Taking $\mathbb{E}_{V_{S_1}}$ (using $\mathbb{E}\|G_V\|_\infty \le 1 + 2 C_{\mathrm{Gram}} = O(1)$ from Lemma 2.3(1)) and dividing by $d^2$ gives (5.1). $\square$

---

<a id="proposition-5-2"></a>
**Proposition 5.2 (Exact Separable Ceiling of $\Phi(k, r, d)$).** *For $V_1, \dots, V_r \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$ ($1 \le r \le d^2$), with probability at least $1 - 2 e^{-3d}$,*
$$
\frac{1}{2}\!\left(\frac{r}{d^2} + \frac{1}{d}\right)
\;\le\; \max_{\sigma \in \mathrm{SEP}(d, d)} \operatorname{Tr}(\Pi_V \sigma)
\;=\; \frac{K_{\mathrm{fr}}(V)^2}{d}
\;\le\; \frac{9}{4 d}\!\left(\sqrt{\frac{r}{d}} + t_0\right)^2
\;=\; O\!\left(\frac{r}{d^2} + \frac{1}{d}\right),
$$
*where $t_0 := \sqrt{4(4\ln 13 + 3)}$, and therefore*
$$
\lim_{k \to \infty} \frac{\Phi(k, r, d)}{k} \;=\; \mathbb{E}_V \max_{\sigma \in \mathrm{SEP}(d, d)} \operatorname{Tr}(\Pi_V \sigma) \;=\; \Theta\!\left(\frac{r}{d^2} + \frac{1}{d}\right).
$$

*Proof.* Under our convention $|V_j\rangle = d^{-1/2}\sum_{a,b} (V_j)_{ba}|a\rangle|b\rangle$, for any unit vectors $|u\rangle, |v\rangle \in \mathbb{C}^d$ we have $\langle u, v | V_j \rangle = d^{-1/2}\sum_{a,b} u_a^* v_b^* (V_j)_{ba} = d^{-1/2}\langle v | V_j | u^* \rangle$, where $|u^*\rangle := \sum_a u_a^* |a\rangle$. Hence
$$
\operatorname{Tr}\!\big(\Pi_V (|u\rangle\langle u| \otimes |v\rangle\langle v|)\big)
\;=\; \frac{1}{d}\sum_{j=1}^r \big|\langle v | V_j | u^* \rangle\big|^2
\;=\; \frac{1}{d}\,g_{v, u^*}(V)^2.
$$
Since $u \mapsto u^*$ is a bijection on unit vectors of $\mathbb{C}^d$, convexity of $\mathrm{SEP}(d, d)$ gives $\max_{\sigma \in \mathrm{SEP}}\operatorname{Tr}(\Pi_V \sigma) = K_{\mathrm{fr}}(V)^2 / d$, so Step 1 of Proposition 5.1 gives the upper bound with probability $\ge 1 - 2 e^{-3d}$ (and in expectation via the trivial ceiling $K_{\mathrm{fr}}(V)^2/d \le r/d \le d$, as $2 d e^{-3d} = O(1/d)$). For the deterministic lower bound, $\sigma = I_{d^2}/d^2 \in \mathrm{SEP}$ yields $\operatorname{Tr}(\Pi_V \sigma) = r/d^2$ and $\sigma = |0\rangle\langle 0| \otimes V_1|0\rangle\langle 0|V_1^\dagger \in \mathrm{SEP}$ yields $\operatorname{Tr}(\Pi_V \sigma) \ge |\langle 0, V_1 0 | V_1 \rangle|^2 = 1/d$, giving $\max_{\mathrm{SEP}} \ge \max(\frac{r}{d^2}, \frac{1}{d}) \ge \frac{1}{2}(\frac{r}{d^2} + \frac{1}{d})$. Finally, by the quantum de Finetti theorem (applied pointwise to $h_k(V) := \frac{1}{k}\|\sum_{a=1}^k (\Pi_V)_{R A_a}\|_\infty = \max_{\rho_{R A_1\cdots A_k}\text{ sym}}\operatorname{Tr}(\Pi_V \rho_{R A_1})$), $\lim_{k\to\infty} h_k(V) = \max_{\sigma \in \mathrm{SEP}}\operatorname{Tr}(\Pi_V \sigma)$ for every $V$; since $0 \le h_k(V) \le r$ uniformly, bounded convergence exchanges $\lim_{k\to\infty}$ and $\mathbb{E}_V$. $\square$

---

<a id="6-approximate-sequential-random-dilation-lower-bound"></a>
## 6. Approximate Sequential Random-Dilation Lower Bound (**ASB-12**)

We now strengthen Yoshida et al. ([`arXiv:2512.21260`](https://arxiv.org/abs/2512.21260), Theorem 8) and [`01-sqrt-d-lower-bound.md`](01-sqrt-d-lower-bound.md) (**ASB-04**) by composing the Yoshida et al. Fig. 8 gadget with our adaptive $(q_A = 1)$ lower bound (Theorem 4.2) and the precision/joint bounds proved in [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md).

Let $\Lambda : \mathcal{L}(\mathbb{C}^{d_{\mathrm{in}}}) \to \mathcal{L}(\mathbb{C}^{d_{\mathrm{out}}})$ be an unknown CPTP channel, and let $\mathcal{W}_\Lambda$ denote the 2-slot sequential quantum comb applying two forward calls to a **single shared random Stinespring isometry** $V : \mathbb{C}^{d_{\mathrm{in}}} \to \mathbb{C}^{d_{\mathrm{out}}} \otimes \mathcal{H}_E$ of $\Lambda$ (in the *weak delayed-environment* model: no environment feedback is fed into slot 2; both environments $(E_1, E_2)$ are emitted only at the end for a joint measurement plus classical feed-forward). Because any tester of $\mathcal{W}_\Lambda$ may input an entangled state $|\Phi_d^+\rangle_{XR}$ (holding an untouched reference $R$) and apply a coherent intermediate channel $\Phi$ with quantum memory between slots 1 and 2, the error metric for an approximate simulator $\tilde{\mathcal{W}}_\Lambda$ must be the **2-slot adaptive comb (tester) norm** $\frac{1}{2}\|\tilde{\mathcal{W}}_\Lambda - \mathcal{W}_\Lambda\|_{\diamond, 2} \le \varepsilon$ (i.e., half trace distance at most $\varepsilon$ on the joint output when placed in any 2-slot entangled tester — in particular, the Fig. 8 tester below; unentangled product-input trace distance is strictly too weak).

<a id="corollary-6-1"></a>
**Corollary 6.1 (Robust Approximate Sequential Random-Dilation Lower Bound; ASB-12).** *Let $d := \min(d_{\mathrm{in}}, d_{\mathrm{out}}) \ge 2$ and $\varepsilon \in (0, \frac{1}{2})$. Suppose an ordinary adaptive forward-query strategy $\tilde{\mathcal{W}}_\Lambda$ makes at most $N$ forward calls to an unknown CPTP channel $\Lambda : \mathcal{L}(\mathbb{C}^{d_{\mathrm{in}}}) \to \mathcal{L}(\mathbb{C}^{d_{\mathrm{out}}})$ and approximates two weak sequential forward calls to a single shared random Stinespring isometry $V$ of $\Lambda$ (with classical feed-forward allowed after a final projective measurement on $(E_1, E_2)$) to **2-slot adaptive comb / tester norm** at most $\varepsilon$: $\frac{1}{2}\|\tilde{\mathcal{W}}_\Lambda - \mathcal{W}_\Lambda\|_{\diamond, 2} \le \varepsilon$. Then:*
1. *(Dimension bound — proved directly below via Theorem 4.2, already on mixed-unitary $\Lambda$):*
   $$
   N \;=\; \Omega\!\left(\left(\tfrac{1}{2} - \varepsilon\right)^4 d^2\right).
   $$
2. *(Combined bound with the $(1, N)$ precision and joint lower bounds from [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md)):*
   $$
   N \;=\; \Omega\!\left(\max\!\left\{\left(\tfrac{1}{2} - \varepsilon\right)^4 d^2,\;\; \frac{d}{\sqrt{\varepsilon}},\;\; \frac{\min\!\big(1/\varepsilon,\; d^{10/7}\varepsilon^{-3/7}\big)}{\sqrt{\ln d}}\right\}\right).
   $$

*Proof.* First reduce $d_{\mathrm{in}} \ne d_{\mathrm{out}}$ to $d_{\mathrm{in}} = d_{\mathrm{out}} = d$: fix isometries $\iota_{\mathrm{in}} : \mathbb{C}^d \hookrightarrow \mathbb{C}^{d_{\mathrm{in}}}$ and $\iota_{\mathrm{out}} : \mathbb{C}^d \hookrightarrow \mathbb{C}^{d_{\mathrm{out}}}$. Given any channel $\Lambda_0$ on $\mathbb{C}^d$, extend it to $\Lambda(\rho) := \iota_{\mathrm{out}}\Lambda_0(\iota_{\mathrm{in}}^\dagger \rho \iota_{\mathrm{in}})\iota_{\mathrm{out}}^\dagger + \operatorname{Tr}\big((I - \iota_{\mathrm{in}}\iota_{\mathrm{in}}^\dagger)\rho\big)\,\iota_{\mathrm{out}}|0\rangle\langle 0|\iota_{\mathrm{out}}^\dagger$ (implemented in 1 ordinary call to $\Lambda_0$ via the projective measurement $\{\iota_{\mathrm{in}}\iota_{\mathrm{in}}^\dagger, I - \iota_{\mathrm{in}}\iota_{\mathrm{in}}^\dagger\}$, passing dummy $|0\rangle$ to $\Lambda_0$ on the orthogonal branch). On inputs supported in $\operatorname{im}(\iota_{\mathrm{in}})$, every Stinespring isometry $V$ of $\Lambda$ restricts to $\iota_{\mathrm{out}} V_0 \iota_{\mathrm{in}}^\dagger$ for a Stinespring isometry $V_0$ of $\Lambda_0$ (preserving shared gauges). Assume henceforth $d_{\mathrm{in}} = d_{\mathrm{out}} = d$.

We construct an $(q_A = 1, q_B = N)$ `QC-CC` simulator for $\mathcal{S}_d[A, B]$ (setting $A := \Phi$, $B := \Lambda$) via the Yoshida et al. ([`arXiv:2512.21260`](https://arxiv.org/abs/2512.21260), Fig. 8) reduction, aligned with our control convention $|0\rangle_C \mapsto B \circ A$, $|1\rangle_C \mapsto A \circ B$. Introduce a $d$-dimensional dummy register $D$ initialized in $|0\rangle_D$. Given any input state on $C \otimes X \otimes R$ (where $R$ is an untouched verifier reference):
1. Controlled on $|1\rangle_C$, apply $\mathrm{SWAP}(X, D)$. Feed $D$ into **slot 1** of the 2-slot comb ($V_1$), yielding output in $D$ and delayed environment $E_1$. Controlled on $|1\rangle_C$, apply $\mathrm{SWAP}(X, D)$ back.
2. Apply the single ordinary call to $A = \Phi$ on register $X$.
3. Controlled on $|1\rangle_C$, apply $\mathrm{SWAP}(X, D)$. Feed $X$ into **slot 2** of the 2-slot comb ($V_2$), yielding output in $X$ and delayed environment $E_2$. Controlled on $|1\rangle_C$, apply $\mathrm{SWAP}(X, D)$ back.
4. Apply $\mathrm{c\text{-}SWAP}_{C; E_1, E_2}$ controlled on $|1\rangle_C$ and trace out $(D, E_1, E_2)$.

*(Note on the weak delayed-environment model:* Since $\mathrm{c\text{-}SWAP}_{C; E_1, E_2} = |0\rangle\langle 0|_C \otimes I + |1\rangle\langle 1|_C \otimes \mathrm{SWAP} = I_C \otimes P_{\mathrm{sym}} + Z_C \otimes P_{\mathrm{asym}}$, applying $\mathrm{c\text{-}SWAP}_{C; E_1, E_2}$ and tracing out $(E_1, E_2)$ is **identically equal** to performing a projective SWAP-test measurement $\{P_{\mathrm{sym}}, P_{\mathrm{asym}}\}$ on $(E_1, E_2)$ alone, followed by 1 bit of classical feed-forward applying $Z_C$ on outcome `asym`.)

*Exact algebraic verification for any fixed shared Stinespring isometry $V = \sum_e K_e \otimes |e\rangle_E$ of $B = \Lambda$:* By linearity, evaluate on a pure state $|c\rangle_C |\psi\rangle_X$ and a single Kraus operator $L_l$ of $A = \Phi$.
- For $c = 0$: step 1 sends $D$ to $V_1$, step 2 applies $L_l$ to $X$, step 3 sends $X$ to $V_2$, and step 4 leaves $(E_1, E_2)$ alone, giving $\sum_{e_1, e_2} (K_{e_2} L_l|\psi\rangle)_X (K_{e_1}|0\rangle)_D |e_1\rangle_{E_1} |e_2\rangle_{E_2}$.
- For $c = 1$: step 1 routes $X$ to $V_1$, step 2 applies $L_l$ to $X$, step 3 routes $D$ to $V_2$, giving $\sum_{e_1, e_2} (L_l K_{e_1}|\psi\rangle)_X (K_{e_2}|0\rangle)_D |e_1\rangle_{E_1} |e_2\rangle_{E_2}$. Step 4 swaps $E_1 \leftrightarrow E_2$; relabeling dummy indices $e_1 \leftrightarrow e_2$ gives $\sum_{e_1, e_2} (L_l K_{e_2}|\psi\rangle)_X (K_{e_1}|0\rangle)_D |e_1\rangle_{E_1} |e_2\rangle_{E_2}$.

Combining both branches, the register pair $(D, E_1)$ factors out identically as the normalized vector $|\eta\rangle_{D E_1} := \sum_{e_1}(K_{e_1}|0\rangle)_D |e_1\rangle_{E_1}$ ($\|\eta\|_2^2 = \sum_{e_1}\langle 0|K_{e_1}^\dagger K_{e_1}|0\rangle = 1$ by trace preservation of $B$), leaving
$$
\sum_{e_2} \Big(|0\rangle\langle 0|_C \otimes K_{e_2} L_l + |1\rangle\langle 1|_C \otimes L_l K_{e_2}\Big)(|c\rangle_C |\psi\rangle_X) \otimes |e_2\rangle_{E_2} \otimes |\eta\rangle_{D E_1}.
$$
Tracing out $(D, E_1, E_2)$ and summing over $l$ reproduces $\mathcal{S}_d[A, B]$ **identically for every Stinespring gauge $V$**, and hence by linearity also for any random mixture $\mathcal{W}_B$ of shared gauges.

Replacing $\mathcal{W}_B$ with the $N$-query simulator $\tilde{\mathcal{W}}_B$ yields an ordinary adaptive `QC-CC` circuit $Q[A, B]$ making **$q_A = 1$ call to $A$** and **$q_B \le N$ calls to $B$**. Because steps 1–4 form a valid 2-slot entangled tester (for every $A$ and every input on $C \otimes X \otimes R$), the hypothesis $\frac{1}{2}\|\tilde{\mathcal{W}}_B - \mathcal{W}_B\|_{\diamond, 2} \le \varepsilon$ implies $\frac{1}{2}\|Q[A, B] - \mathcal{S}_d[A, B]\|_\diamond \le \varepsilon$ for all $A, B \in \mathrm{CPTP}(\mathbb{C}^d)$. Applying **Theorem 4.2** yields Part (1). Applying the single-slot $(q_A = 1, q_B = N)$ precision and joint lower bounds proved in [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) yields the remaining terms in Part (2). $\square$

*(Comparison: For $m = 2$ sequential calls, [`02-optimized-pbt-upper-bound.md`](02-optimized-pbt-upper-bound.md) (**ASB-07**) yields an upper bound of $O(d_{\mathrm{in}}^2/\sqrt{\varepsilon})$ ordinary forward queries.)*

---

<a id="7-flagged-and-unflagged-split-and-relabel-mixed-unitary-barriers"></a>
## 7. Flagged and Unflagged Split-and-Relabel Mixed-Unitary Barriers (**ASB-13**)

We conclude with two complementary results delineating the exact power and limits of split-and-relabel simulation on uniform mixed-unitary ensembles $A = \frac{1}{r}\sum_{i=1}^r \mathrm{Ad}_{U_i}$:
1. **Proposition 7.1 (Flagged tightness barrier):** If the simulator receives the classical index $i_a \in [r]$ immediately *after* each call to $A$, an explicit $(2q, 1)$ circuit simulates $\mathcal{S}_d[A, B]$ (for arbitrary unflagged $B$) to half diamond error $\le \sqrt{(r - 1)/(8q)}$. Since Theorem 3.4's proof holds **verbatim** in this post-call flagged model, **no proof conditioning on coin histories $(\mathbf{s}_A, \mathbf{s}_B)$ can surpass $\Omega(d)$ on independent Haar mixed-unitary ensembles with $r_A r_B \le d^2$**.
2. **Theorem 7.2 (Unflagged polar simulator & super-linear separation):** Removing the classical flags from the split-and-relabel circuit still yields an exact $U(d^2)$-invariant polar simulator (with zero non-matching leakage) for orthonormal unitary mixtures, **but** any $U(d^2)$-averaged CPTP post-processing suffers a strict super-linear separation at $q = r$ ($\mu \le e/\sqrt{r} \to 0$, forcing $q = \Omega(r\sqrt{\ln r})$ vs. $\mu_{\mathrm{flag}}(r, r) \ge 0.399$).

---

<a id="proposition-7-1"></a>
### 7.1 Proposition 7.1 (Post-Call Flagged Split-and-Relabel Controlled-SWAP Simulator)

Observe that the proof of Theorem 3.4 carries over **verbatim** against a strictly stronger simulator that is handed the classical coin flag $i_a \in [r_A]$ immediately **after** executing call $a$ to $A$ (and $j_b \in [r_B]$ immediately **after** executing call $b$ to $B$): in Lemma 3.3 Step 1, $\alpha_a$ remains independent of $(i_a, \dots, i_{q_A})$ because only *past* flags $(i_1, \dots, i_{a-1})$ have been revealed, and Lemmas 3.2 and 3.3 Step 2 already condition on full fixed $(\mathbf{s}_A, \mathbf{s}_B)$.

**Proposition 7.1 (Flagged Split-and-Relabel Simulator; ASB-13).** *Let $A = \frac{1}{r}\sum_{i=1}^r \mathrm{Ad}_{U_i}$ be any uniform mixture of $r \ge 1$ unknown unitaries on $\mathbb{C}^d$, accessed via the post-call flagged channel $\tilde{A}(\rho) := \frac{1}{r}\sum_{i=1}^r \mathrm{Ad}_{U_i}(\rho) \otimes |i\rangle\langle i|_{\mathrm{flag}}$, and let $B \in \mathrm{CPTP}(\mathbb{C}^d)$ be an **arbitrary unknown unflagged** channel. For every integer $q \ge 1$, there exists an explicit definite-order adaptive circuit $\mathcal{Q}_{\mathrm{flag}}$ making $2q$ calls to $\tilde{A}$ ($q$ parallel before $B$, $q$ parallel after $B$) and **$1$ call to $B$** such that*
$$
\mathcal{Q}_{\mathrm{flag}}[\tilde{A}, B] \;=\; \mu_{r, q}\,\mathcal{S}_d[A, B] \;+\; (1 - \mu_{r, q})\,(\mathcal{D}_C \otimes \mathrm{id}_F) \circ \mathcal{S}_d[A, B],
\qquad
\mu_{r, q} \;:=\; \frac{r}{q}\,\mathbb{E}_{X, Y \stackrel{\mathrm{iid}}{\sim}\mathrm{Bin}(q, 1/r)}\!\big[\min(X, Y)\big],
\tag{7.1}
$$
*where $\mathcal{D}_C(\tau) := |0\rangle\langle 0|\tau|0\rangle\langle 0| + |1\rangle\langle 1|\tau|1\rangle\langle 1|$. Consequently:*
1. $\dfrac{1}{2}\big\|\mathcal{Q}_{\mathrm{flag}}[\tilde{A}, B] - \mathcal{S}_d[A, B]\big\|_\diamond \;\le\; \dfrac{1 - \mu_{r, q}}{2} \;\le\; \sqrt{\dfrac{r - 1}{8 q}}$ *(so $q = \lceil \frac{r - 1}{8\varepsilon^2}\rceil$ gives half diamond error $\le \varepsilon$, **independent of $d$**).*
2. *For $q \le r$, $\mu_{r, q} \ge (1 - e^{-1})^2 \frac{q}{r} > 0.399\,\frac{q}{r}$, so error $\le \frac{1}{2} - 0.199\,\frac{q}{r}$.*
3. *(Exact asymptotic quantifier on $r_A r_B \le d^2$):* *For any **known** uniform mixed-unitary rank pair $(r_A, r_B)$ with $r_A r_B \le d^2$, running $\mathcal{Q}_{\mathrm{flag}}$ on whichever box has smaller rank ($\min(r_A, r_B) \le d$) simulates $\mathcal{S}_d[A, B]$ to half diamond error $\le \varepsilon$ using $O(d/\varepsilon^2)$ total queries. More generally, for **fixed** per-slot budgets $q_A, q_B \ge 2$ over worst-case known $(r_A, r_B)$ satisfying $r_A r_B \le d^2$, running $\mathcal{Q}_{\mathrm{flag}}$ on whichever box minimizes $r/q$ achieves error $\le \sqrt{\min(r_A/q_A, r_B/q_B)/4} \le \frac{1}{2}\big(\frac{r_A r_B}{q_A q_B}\big)^{1/4}$, so $q_A q_B = \Theta(d^2)$ (at fixed $\varepsilon$) is the exact asymptotic curve on $r_A r_B \le d^2$ (note that on a single fixed pair such as $(r_A, r_B) = (d, d)$, $(q_A = O(d/\varepsilon^2), q_B = 1)$ suffices; this is consistent with Corollary 3.6 because Corollary 3.6 chooses $(r_A, r_B)$ adversarially as a function of $(q_A, q_B)$, e.g. $r_B = 1, r_A = \Theta(\delta^2 d^2)$ when $q_B = 1$).*

*Proof.* Prepare a $q$-dimensional tag register in $|+\rangle_{\mathrm{tag}} := q^{-1/2}\sum_{a=1}^q |a\rangle_{\mathrm{tag}}$ and $2q$ dummy qudits $D_1, \dots, D_q, D'_1, \dots, D'_q$ in $|0\rangle$. By Kraus linearity, fix a pure input on $C \otimes T \otimes R$ and a single Kraus operator $V$ of $B$. Following our control convention ($|0\rangle_C \mapsto B \circ A = V U_i$, $|1\rangle_C \mapsto A \circ B = U_i V$):
1. **Pre-$B$ layer ($q$ calls to $\tilde{A}$):** Controlled on $|0\rangle_C |a\rangle_{\mathrm{tag}}$, swap $T \leftrightarrow D_a$. Apply $\tilde{A}^{\otimes q}$ to $(D_1, \dots, D_q)$, recording classical flags $\mathbf{s}_{\mathrm{pre}} = (i_1, \dots, i_q) \in [r]^q$. Controlled on $|0\rangle_C |a\rangle_{\mathrm{tag}}$, swap $T \leftrightarrow D_a$ back.
2. **Middle call ($1$ call to $B$):** Apply $B$ to $T$.
3. **Post-$B$ layer ($q$ calls to $\tilde{A}$):** Controlled on $|1\rangle_C |a'\rangle_{\mathrm{tag}}$, swap $T \leftrightarrow D'_{a'}$. Apply $\tilde{A}^{\otimes q}$ to $(D'_1, \dots, D'_q)$, recording classical flags $\mathbf{s}_{\mathrm{post}} = (i'_1, \dots, i'_q) \in [r]^q$. Controlled on $|1\rangle_C |a'\rangle_{\mathrm{tag}}$, swap $T \leftrightarrow D'_{a'}$ back.
4. **Classical matching & coherent dummy alignment:** Using $(\mathbf{s}_{\mathrm{pre}}, \mathbf{s}_{\mathrm{post}})$, classically compute a maximum-cardinality matching $\mathcal{M} = \{(a_1, a'_1), \dots, (a_M, a'_M)\} \subseteq [q] \times [q]$ with $i_{a_m} = i'_{a'_m}$; its size is $M = \sum_{i=1}^r \min(m_i^{\mathrm{pre}}, m_i^{\mathrm{post}})$ (any deterministic or uniform tie-breaking rule works). Extend $\mathcal{M}$ to a bijection $\pi : [q] \to [q]$ with $\pi(a'_m) = a_m$. Controlled on $|1\rangle_C$:
   - apply the tag permutation $|a'\rangle_{\mathrm{tag}} \mapsto |\pi(a')\rangle_{\mathrm{tag}}$;
   - for each matched pair $(a_m, a'_m) \in \mathcal{M}$, controlled on $|a_m\rangle_{\mathrm{tag}}$, apply $\mathrm{SWAP}(D_{a_m}, D'_{a'_m})$;
   - for each unmatched tag $t \notin \{a_1, \dots, a_M\}$, controlled on $|t\rangle_{\mathrm{tag}}$, apply a uniformly random phase $\pm 1$ to $|1\rangle_C$ (dephasing $C$).
5. Trace out `tag`, the flag registers, and all $2q$ dummy registers.

*Verification of zero dummy decoherence:* For any matched tag $t = a_m$ with $i_{a_m} = i'_{a'_m} =: i$:
- On $|0\rangle_C |a_m\rangle_{\mathrm{tag}}$: $T$ received $V U_i$; register $D_{a_m}$ holds $|0\rangle$, $D'_{a'_m}$ holds $U_i|0\rangle$, $D_b$ ($b \ne a_m$) holds $U_{i_b}|0\rangle$, and $D'_{b'}$ ($b' \ne a'_m$) holds $U_{i'_{b'}}|0\rangle$.
- On $|1\rangle_C |a_m\rangle_{\mathrm{tag}}$ (mapped from $|a'_m\rangle_{\mathrm{tag}}$): $T$ received $U_i V$; *before* the controlled swap, $D_{a_m}$ held $U_i|0\rangle$ and $D'_{a'_m}$ held $|0\rangle$; *after* $\mathrm{SWAP}(D_{a_m}, D'_{a'_m})$, **all $2q$ dummy registers are identical** to the $|0\rangle_C$ branch (overlap $= 1$), yielding $\mathcal{S}_d[\mathrm{Ad}_{U_i}, B]$ without decoherence.

On every unmatched tag $t$, the random phase cancels the $|0\rangle\langle 1|_C$ cross block, while $|0\rangle\langle 0|_C$ receives $B \circ \mathrm{Ad}_{U_{i_t}}$ and $|1\rangle\langle 1|_C$ receives $\mathrm{Ad}_{U_{i'_{\pi^{-1}(t)}}} \circ B$. Averaging over $\mathbf{s}_{\mathrm{pre}}, \mathbf{s}_{\mathrm{post}} \stackrel{\mathrm{iid}}{\sim} \mathrm{Unif}([r]^q)$, the diagonal blocks average independently to $B \circ A$ and $A \circ B$, while the $|0\rangle\langle 1|_C$ block weights each $i \in [r]$ by $\frac{1}{q}\mathbb{E}[\min(m_i^{\mathrm{pre}}, m_i^{\mathrm{post}})] = \mu_{r, q}/r$, proving (7.1).

Since $\frac{1}{2}\|\mathrm{id}_C - \mathcal{D}_C\|_\diamond = \frac{1}{2}$ and $\min(X, Y) = \frac{X + Y - |X - Y|}{2}$, Cauchy–Schwarz gives
$$
\frac{1 - \mu_{r, q}}{2} \;=\; \frac{r}{4 q}\,\mathbb{E}|X - Y|
\;\le\; \frac{r}{4 q}\sqrt{2\operatorname{Var}(X)}
\;=\; \frac{r}{4 q}\sqrt{\frac{2q}{r}\!\left(1 - \frac{1}{r}\right)}
\;=\; \sqrt{\frac{r - 1}{8 q}}.
$$
For $q \le r$, $\mathbb{E}[\min(X, Y)] \ge \Pr[X \ge 1]^2 = \big(1 - (1 - r^{-1})^q\big)^2 \ge (1 - e^{-q/r})^2 \ge (1 - e^{-1})^2 (q/r)^2$. (In Part (3), given fixed $q_A, q_B \ge 2$, set $q = \lfloor q_A/2\rfloor \ge q_A/3$ or $\lfloor q_B/2\rfloor \ge q_B/3$ — more simply $\frac{r-1}{8\lfloor q_A/2\rfloor} \le \frac{r}{4 q_A}$ for $r \ge 2, q_A \ge 2$ since $2\lfloor q_A/2\rfloor \ge q_A - 1 \ge q_A/2$.) $\square$

---

<a id="theorem-7-2"></a>
### 7.2 Theorem 7.2 (Unflagged Split-and-Relabel Polar Simulator and Stirling Converse)

Now remove the classical flags from Proposition 7.1's split-and-relabel architecture: run $A^{\otimes q}$ before $B$ and $A^{\otimes q}$ after $B$ on maximally entangled Choi dummies $|\Phi_d^+\rangle_{C_b D_b}$ (for $A = \frac{1}{r}\sum_{i=1}^r \mathrm{Ad}_{U_i}$ with **orthonormal** unknown unitaries $\langle U_i | U_k \rangle = \delta_{ik}$ in $\mathbb{C}^D$, $D := d^2$), using arbitrary normalized tag vectors $\sum_{a=0}^{q-1} \alpha_a |a\rangle$ on $|0\rangle_C$ and $\sum_{a'=0}^{q-1} \beta_{a'} |a'\rangle$ on $|1\rangle_C$. Swapping the single untouched $|\Phi_d^+\rangle$ dummy into a separate traced-out register leaves, on coin draws $(\mathbf{s}, \mathbf{s}') \in [r]^q \times [r]^q$, the remaining $n := 2q - 1$ Choi dummies (denoting $|e_i\rangle := |U_i\rangle \in \mathbb{C}^D$) in:
- $|0\rangle_C$ branch ($B \circ A$): $\sum_{a=0}^{q-1} \alpha_a\,(L U_{s_a}|T\rangle) \otimes |a\rangle_{\mathrm{tag}} |e_{v(\mathbf{s}, \mathbf{s}', a)}\rangle$, where $v(\mathbf{s}, \mathbf{s}', a) := (s_0, \dots, \widehat{s_a}, \dots, s_{q-1}, s'_0, \dots, s'_{q-1}) \in [r]^n$;
- $|1\rangle_C$ branch ($A \circ B$): $\sum_{a'=0}^{q-1} \beta_{a'}\,(U_{s'_{a'}} L|T\rangle) \otimes |a'\rangle_{\mathrm{tag}} |e_{w(\mathbf{s}, \mathbf{s}', a')}\rangle$, where $w(\mathbf{s}, \mathbf{s}', a') := (s_0, \dots, s_{q-1}, s'_0, \dots, \widehat{s'_{a'}}, \dots, s'_{q-1}) \in [r]^n$.

Then apply an arbitrary **unflagged** CPTP post-processing map $\mathcal{E}$ on $(C, \mathrm{tag}, \text{dummies})$ that is diagonal in the computational basis of $C$ (Kraus operators $|0\rangle\langle 0|_C \otimes K_\gamma^{(0)} + |1\rangle\langle 1|_C \otimes K_\gamma^{(1)}$ with $\sum_\gamma K_\gamma^{(c)\dagger} K_\gamma^{(c)} = I$) and traces out $(\mathrm{tag}, \text{dummies})$.

**Theorem 7.2 (Unflagged Split-and-Relabel Coherence & Super-Linear Flag-Removal Separation; ASB-13).** *Let $D \ge r \ge 1$ and $q \ge 1$, put $n := 2q - 1$, and define the canonical matched cross-operator on $\mathbb{C}^q \otimes (\mathbb{C}^D)^{\otimes n}$:*
$$
X_{\mathrm{phys}} \;:=\; \frac{1}{r^{2q}}\sum_{\mathbf{s}, \mathbf{s}' \in [r]^q} \sum_{\substack{a, a' \in \{0,\dots,q-1\} \\ s_a = s'_{a'}}} \alpha_a \beta_{a'}^*\, |a\rangle\langle a'| \otimes |e_{v(\mathbf{s},\mathbf{s}',a)}\rangle\langle e_{w(\mathbf{s},\mathbf{s}',a')}|,
$$
*with $U(D)$-twirl $\mathcal{T}_{U(D)}(X_{\mathrm{phys}}) := \mathbb{E}_{g \sim \mathrm{Haar}(U(D))}\!\big[(I_q \otimes g^{\otimes n}) X_{\mathrm{phys}} (I_q \otimes g^{\dagger \otimes n})\big]$. Under Schur–Weyl duality $(\mathbb{C}^D)^{\otimes n} \cong \bigoplus_{\lambda \vdash_D n} V_\lambda^D \otimes S^\lambda$, $\mathcal{T}_{U(D)}(X_{\mathrm{phys}}) = \bigoplus_{\lambda \vdash_D n} \frac{I_{V_\lambda^D}}{\dim V_\lambda^D} \otimes \frac{f^\lambda}{n!} A_\lambda$, where $A_\lambda \in \mathcal{L}(\mathbb{C}^q \otimes S^\lambda)$ is the square matrix (7.4) below.*
1. *(Exact achievability via blockwise polar completion — zero flags):* *Take uniform $\alpha_a = \beta_{a'} = q^{-1/2}$. Because $\mathcal{T}_{U(D)}(X_{\mathrm{phys}})$ can be rank-deficient (so its global unitary polar factor is non-unique), inside **each** square Schur–Weyl block choose a unitary polar factor $U_\lambda \in U(\mathbb{C}^q \otimes S^\lambda)$ satisfying $A_\lambda = U_\lambda |A_\lambda|$ ($|A_\lambda| := \sqrt{A_\lambda^\dagger A_\lambda}$), and define the strictly $U(D)$-invariant unitary*
   $$
   W_{\mathrm{pol}} \;:=\; \bigoplus_{\lambda \vdash_D n} I_{V_\lambda^D} \otimes U_\lambda \;\in\; U\!\big(\mathbb{C}^q \otimes (\mathbb{C}^D)^{\otimes n}\big).
   $$
   *Applying $W_{\mathrm{pol}}$ controlled on $|1\rangle_C$ and tracing out $(\mathrm{tag}, \text{dummies})$ annihilates **every** non-matching term ($s_a \ne s'_{a'}$) identically, yielding for **every** orthonormal rank-$r$ mixture $A$ ($D = d^2$) and **every** unflagged CPTP channel $B$:*
   $$
   \mathcal{Q}_{\mathrm{unflag}}[A, B] \;=\; \mu_{\mathrm{unflag}}(r, q)\,\mathcal{S}_d[A, B] \;+\; \big(1 - \mu_{\mathrm{unflag}}(r, q)\big)\,(\mathcal{D}_C \otimes \mathrm{id}_F)\circ \mathcal{S}_d[A, B],
   \qquad \mu_{\mathrm{unflag}}(r, q) := \big\|\mathcal{T}_{U(D)}(X_{\mathrm{phys}})\big\|_1.
   \tag{7.2}
   $$
   *In particular, for all $D \ge 2$ (including $D = d^2 = 4$), $\mu_{\mathrm{unflag}}(2, 2) = \frac{3 + \sqrt{3}}{8} \approx 0.591506$ (vs. $0.500$ at $q = 1$ and $0.625$ flagged) and $\mu_{\mathrm{unflag}}(2, 3) \approx 0.683211$ (vs. $0.6875$ flagged).*
2. *(Universal converse over all $U(D)$-averaged CPTP post-processings and tag weights):* *For **every** normalized $(\alpha, \beta)$ and **every** control-diagonal CPTP post-processing $\mathcal{E}$, averaging over a Haar-random orthonormal $r$-frame $\{g|e_1\rangle, \dots, g|e_r\rangle\} \subset \mathbb{C}^D$, the resulting matched coherence $\mu := \mathbb{E}_{g \sim \mathrm{Haar}(U(D))}\!\big[\Re\operatorname{Tr}\!\big(W (I_q \otimes g^{\otimes n}) X_{\mathrm{phys}} (I_q \otimes g^{\dagger\otimes n})\big)\big]$ (where $W := \sum_\gamma (K_\gamma^{(1)})^\dagger K_\gamma^{(0)}$ obeys $\|W\|_\infty \le 1$) satisfies:*
   $$
   \mu \;\le\; \big\|\mathcal{T}_{U(D)}(X_{\mathrm{phys}})\big\|_1
   \;\le\; \frac{\sqrt{q}}{r}\,\sqrt{\prod_{j=0}^{2q - 2}\!\left(1 + \frac{j}{r^2}\right)}
   \;\le\; \frac{\sqrt{q}}{r}\,\exp\!\left(\frac{(2q - 1)(q - 1)}{2 r^2}\right)
   \;\le\; \frac{\sqrt{q}}{r}\,e^{q^2 / r^2}.
   \tag{7.3}
   $$
   *Consequently:*
   - *Strict super-linear separation from flagged Proposition 7.1:* At $q = r$, $\mu_{\mathrm{unflag}}(r, r) \le e/\sqrt{r} \to 0$ (e.g., $\le 0.2661$ at $r = 100$ and $\le 0.0858$ at $r = 1000$, vs. $\mu_{\mathrm{flag}}(r, r) \ge 0.399$). For $r \ge 2$, whenever $q \le \frac{1}{2} r \sqrt{\ln r}$ we have $\mu \le \frac{(\ln r)^{1/4}}{\sqrt{2}\,r^{1/4}} \to 0$; thus constant coherence $\mu \ge \mu_0 > 0$ requires **$q = \Omega(r\sqrt{\ln r})$** ($\Omega(d\sqrt{\ln d})$ at $r = \Theta(d)$).
   - *Quadratic $q \to \sqrt{q}$ sparse-regime loss:* $c_q := \lim_{r \to \infty} r\,\mu_{\mathrm{unflag}}(r, q) \le \sqrt{q}$ (vs. $q$ flagged), with exact values $c_1 = 1$, $c_2 = \frac{2 + \sqrt{3}}{3} \approx 1.2440$, $c_3 \approx 1.4989$, $c_4 \approx 1.7118$, $c_5 \approx 1.9041$.

> **Explicit Scope Caveat ($U(d^2)$ vs. $SU(d) \times SU(d)$ symmetry):** For i.i.d. Haar unitaries $U_1, \dots, U_r \sim \mathrm{Haar}(SU(d))$, the Choi vectors $|U_i\rangle \in \mathbb{C}^{d^2}$ enjoy local $SU(d) \times SU(d)$ symmetry rather than full $U(d^2)$ symmetry (and are only approximately orthonormal). Accordingly, the converse in **Part (2)** applies strictly to **$U(d^2)$-averaged** (equivalently $U(d^2)$-equivariant / basis-independent) CPTP post-processings that treat the Choi dummies as an unknown orthonormal $r$-frame in $\mathbb{C}^{d^2}$; it does **not** by itself rule out a post-processing that exploits the finer tensor-product structure $U(d) \otimes U(d) \subset U(d^2)$. By contrast, the simulator in **Part (1)** works literally for **every** orthonormal unitary mixture (such as rotated Weyl–Heisenberg Pauli subsets).

*Proof.* **Part (1).** By construction, $W_{\mathrm{pol}} = \bigoplus_{\lambda \vdash_D n} I_{V_\lambda^D} \otimes U_\lambda$ is strictly unitary and commutes with $I_q \otimes g^{\otimes n}$ for **all** $g \in U(D)$ (even when $A_\lambda$ is singular; note an arbitrary global SVD polar completion on the nullspace need *not* be $U(D)$-invariant and can leak non-matching terms). By Schur–Weyl duality, every $(a, a')$ block of $W_{\mathrm{pol}}^\dagger$ lies in $\operatorname{span}\{P_\pi : \pi \in S_n\}$. Whenever $s_a \ne s'_{a'}$, the tuples $v(\mathbf{s}, \mathbf{s}', a)$ and $w(\mathbf{s}, \mathbf{s}', a')$ have strictly different symbol multiplicities (symbol $s_a$ occurs once fewer in $v$ than in $w$), so $\langle e_w | P_\pi | e_v \rangle = 0$ for every $\pi \in S_n$ and every non-matching term in the $|0\rangle\langle 1|_C$ block vanishes identically. On matched terms ($s_a = s'_{a'} = i$), applying $W_{\mathrm{pol}}$ controlled on $|1\rangle_C$ multiplies the $|0\rangle\langle 1|_C$ dummy block on the right by $W_{\mathrm{pol}}^\dagger$; by $U(D)$-invariance of $W_{\mathrm{pol}}$ and $S_r$-invariance across $i \in [r]$, each $i$ receives uniform weight $\frac{1}{r}\operatorname{Tr}(W_{\mathrm{pol}}^\dagger X_{\mathrm{phys}}) = \frac{1}{r}\operatorname{Tr}(W_{\mathrm{pol}}^\dagger \mathcal{T}_{U(D)}(X_{\mathrm{phys}})) = \frac{1}{r}\sum_{\lambda \vdash_D n} \frac{f^\lambda}{n!}\operatorname{Tr}(U_\lambda^\dagger U_\lambda |A_\lambda|) = \frac{1}{r}\|\mathcal{T}_{U(D)}(X_{\mathrm{phys}})\|_1$, while the diagonal blocks average independently to $B \circ A$ and $A \circ B$. For $r = 2$, $X_{\mathrm{phys}}$ is supported on $(\mathbb{C}^2)^{\otimes n}$, so all Schur–Weyl irreps with more than $2$ rows vanish identically and $\mu_{\mathrm{unflag}}(2, q)$ is independent of $D$ for all $D \ge 2$.

**Part (2).** Stacking $M_c := \sum_\gamma |\gamma\rangle \otimes K_\gamma^{(c)}$ ($M_c^\dagger M_c = I$) gives $W = M_1^\dagger M_0$, so $\|W\|_\infty \le 1$ and $\mu = \Re\operatorname{Tr}(W\,\mathcal{T}_{U(D)}(X_{\mathrm{phys}})) \le \|\mathcal{T}_{U(D)}(X_{\mathrm{phys}})\|_1$. By Schur–Weyl duality, $\mathcal{T}_{U(D)}(|e_v\rangle\langle e_w|) = \bigoplus_{\lambda \vdash_D n} \frac{I_{V_\lambda^D}}{\dim V_\lambda^D} \otimes \frac{f^\lambda}{n!}\sum_{\pi \in S_n}\langle e_w | P_\pi^\dagger | e_v \rangle\,\rho_\lambda(\pi)$ (where $P_\pi|e_{x_0},\dots,e_{x_{n-1}}\rangle = |e_{x_{\pi^{-1}(0)}},\dots,e_{x_{\pi^{-1}(n-1)}}\rangle$, so $\langle e_w|P_\pi^\dagger|e_v\rangle = \mathbf{1}[w_l = v_{\pi(l)}\ \forall l]$). Hence
$$
\big\|\mathcal{T}_{U(D)}(X_{\mathrm{phys}})\big\|_1 \;=\; \sum_{\lambda \vdash_D n} \frac{f^\lambda}{n!}\,\|A_\lambda\|_1,
\qquad
A_\lambda \;:=\; \sum_{a, a' = 0}^{q - 1} |a\rangle\langle a'| \otimes \sum_{\pi \in S_n} c_{a, a', \pi}\,\rho_\lambda(\pi),
\tag{7.4}
$$
where $c_{a, a', \pi} := \alpha_a \beta_{a'}^*\,\Pr_{\mathbf{s}, \mathbf{s}'}\!\big[s_a = s'_{a'} \text{ and } w_l = v_{\pi(l)}\ \forall\, 0 \le l < n\big]$.

Fix $(a, a')$ and view the $2q$ coordinate labels as $Z := \{s_0, \dots, s_{q-1}, s'_0, \dots, s'_{q-1}\}$. For each $\pi \in S_n$, define the bijection $\tilde\pi : Z \to Z$ by $\tilde\pi(s'_{a'}) := s_a$ and $\tilde\pi(w_l) := v_{\pi(l)}$ ($0 \le l < n$). A coloring $\mathbf{z} \in [r]^Z$ satisfies the matching constraints if and only if it is constant on each cycle of $\tilde\pi$, so $\Pr[\cdots] = r^{\operatorname{cyc}(\tilde\pi) - 2q}$. Let $\pi_0 \in S_n$ be the unique permutation giving the single transposition $\tilde\pi_0 = (s_a\ s'_{a'})$. As $\pi$ ranges over $S_n$, $\tau := \tilde\pi_0^{-1} \circ \tilde\pi$ fixes $s'_{a'}$ and ranges bijectively over all permutations of $Z \setminus \{s'_{a'}\} \cong S_n$. Multiplying $\tau$ by $(s_a\ s'_{a'})$ merges the fixed point $(s'_{a'})$ into the cycle of $s_a$, so $\operatorname{cyc}_{S_{2q}}(\tilde\pi) = \operatorname{cyc}_{S_n}(\tau|_{Z \setminus \{s'_{a'}\}})$ identically. By the unsigned Stirling generating function $\sum_{\sigma \in S_n} x^{\operatorname{cyc}(\sigma)} = \prod_{j=0}^{n-1}(x + j)$ at $x = r^2$ and finite-group Peter–Weyl orthogonality on $S_n$:
$$
\sum_{\lambda \vdash n} \frac{f^\lambda}{n!}\,\|A_\lambda\|_F^2
\;=\; \sum_{a, a'=0}^{q-1}\sum_{\pi \in S_n} |c_{a, a', \pi}|^2
\;=\; \left(\sum_{a=0}^{q-1}|\alpha_a|^2\right)\!\left(\sum_{a'=0}^{q-1}|\beta_{a'}|^2\right) r^{-4q}\prod_{j=0}^{2q - 2}(r^2 + j)
\;=\; \frac{1}{r^2}\prod_{j=0}^{2q - 2}\!\left(1 + \frac{j}{r^2}\right).
$$
Applying Cauchy–Schwarz first to the $q f^\lambda$ singular values of $A_\lambda$ ($\|A_\lambda\|_1 \le \sqrt{q f^\lambda}\,\|A_\lambda\|_F$) and then over $\lambda \vdash n$ (dropping $\ell(\lambda) \le D$ and using $\sum_{\lambda \vdash n} (f^\lambda)^2 = n!$):
$$
\big\|\mathcal{T}_{U(D)}(X_{\mathrm{phys}})\big\|_1
\;\le\; \sqrt{q}\,\sqrt{\sum_{\lambda \vdash n}\frac{(f^\lambda)^2}{n!}}\,\sqrt{\sum_{\lambda \vdash n}\frac{f^\lambda}{n!}\|A_\lambda\|_F^2}
\;=\; \frac{\sqrt{q}}{r}\,\sqrt{\prod_{j=0}^{2q - 2}\!\left(1 + \frac{j}{r^2}\right)}.
$$
Finally, $1 + j/r^2 \le e^{j/r^2}$ and $\sum_{j=0}^{2q - 2} j = (2q - 1)(q - 1) \le 2q^2$ give (7.3). $\square$

### Numerical Comparison: Flagged vs. Unflagged Split-and-Relabel Coherence

| $(q, r)$ | Flagged $\mu_{\mathrm{flag}}$ (Prop. 7.1) | Unflagged $\mu_{\mathrm{unflag}}$ (Thm 7.2) | Ratio $\mu_{\mathrm{unflag}}/\mu_{\mathrm{flag}}$ | Upper Bound (7.3) |
| --- | --- | --- | --- | --- |
| $(1, r)$ | $1/r$ | $1/r$ | $1.0000$ | $1/r$ |
| $(2, 2)$ | $0.625000$ ($5/8$) | $0.591506$ ($\frac{3+\sqrt{3}}{8}$) | $0.9464$ | $0.9682$ |
| $(2, 4)$ | $0.390625$ | $0.307191$ | $0.7864$ | $0.3865$ |
| $(2, 6)$ | $0.282407$ | $0.206206$ | $0.7302$ | $0.2455$ |
| $(3, 2)$ | $0.687500$ ($11/16$) | $0.683211$ | $0.9938$ | $2.2185$ |
| $(3, 3)$ | $0.563786$ | $0.479793$ | $0.8510$ | $0.9337$ |
| $(3, 4)$ | $0.478516$ | $0.366323$ | $0.7655$ | $0.5768$ |
| $(100, 100)$ | $\ge 0.399$ ($\approx 0.473$) | — | — | $\le 0.2661$ |
| $(1000, 1000)$ | $\ge 0.399$ ($\approx 0.473$) | — | — | $\le 0.0858$ |
