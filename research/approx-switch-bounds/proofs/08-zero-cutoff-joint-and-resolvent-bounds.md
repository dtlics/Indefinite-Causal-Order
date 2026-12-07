# Zero-Cutoff Two-Sided Joint $(d, 1/\varepsilon)$ Lower Bounds and Exact Resolvent Causal Witness

> **Status & Disclaimer:** Exploratory, self-contained analytical proofs covering **ASB-27**, **ASB-28**, and **ASB-29** (see [`RESULTS.md`](../RESULTS.md)), cross-checked symbolically over $\mathbb Q(d)$ and numerically by [`checks/verify_milestone2.py`](../checks/verify_milestone2.py) (output [`evidence/validation_milestone2.json`](../evidence/validation_milestone2.json)). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.** All proofs incorporate every correction from internal adversarial review and supersede the cutoff-restricted / weaker joint bounds of [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) (`ASB-17` and `ASB-18`).

---

## Contents

1. [Overview, Headline Results, and $(d, \varepsilon)$ Phase Diagrams](#1-overview-headline-results-and-phase-diagrams)
2. [Preliminaries, Vectorization, and Stopping-Time Comb Causality](#2-preliminaries-vectorization-and-stopping-time-comb-causality)
3. [Zero-Cutoff Two-Sided Adaptive $\mathrm{QC\text{-}CC}(1, N)$ Lower Bound and Random Dilation Corollary (**ASB-27**)](#3-zero-cutoff-qcc1n-lower-bound)
4. [Unrestricted Adaptive $\mathrm{QC\text{-}CC}(M, N)$ Lower Bound and $Q_\varepsilon(\mathcal S_d)$ (**ASB-28**)](#4-unrestricted-qccmn-lower-bound)
5. [Additive Causal Witness Barrier, Exact Woodbury Resolvent Witness, and Open Obstacles (**ASB-29**)](#5-additive-barrier-and-resolvent-witness)
6. [Proved vs. Open Status Matrix](#6-proved-vs-open-status-matrix)

---

<a id="1-overview-headline-results-and-phase-diagrams"></a>
## 1. Overview, Headline Results, and $(d, \varepsilon)$ Phase Diagrams

We establish two zero-cutoff, all-$d$, all-$\varepsilon$ joint lower bounds for approximating one application of the two-channel $d$-dimensional quantum switch $\mathcal S_d[A, B]$ by an ordinary adaptive quantum circuit with classical control of causal order ($\mathrm{QC\text{-}CC}$; Li [`arXiv:2611.16229`](https://arxiv.org/abs/2611.16229), Definition 4), together with a sharp additive witness barrier and a closed-form non-additive resolvent witness attaining the optimal $O(d^2)$ signal-to-noise ratio.

### 1.1 Headline Results

| ID | Result | Scope & Hard Channel Class | Bound | Section |
| :--- | :--- | :--- | :--- | :--- |
| **ASB-27** | **Theorem A** (`QC-CC(1, N)`) | **All** $d \ge 2$, **all** $\varepsilon \in (0, 1/2)$; single-probe full-control error $\le \varepsilon$. $A$ is a pure unitary for $d = 2$, even $4 \le d < d_0$, and all $d \ge d_0$ (2-unitary pinched mixture for odd $3 \le d < d_0$); $B$ is an $(r+1)$-unitary Haar mixture ($r = \lfloor c_0 d^2 \rfloor$, $d \ge d_0$; pinched 4-unitary for $3 \le d < d_0$; 2-unitary Clifford for $d = 2$). | $N \ge c_*\min\!\big(\dfrac{1}{\varepsilon},\; \dfrac{d^{3/2}}{\sqrt{\varepsilon}}\big)$ *(zero cutoffs, zero logs)* | [§3](#3-zero-cutoff-qcc1n-lower-bound) |
| **ASB-27** | **Corollary A.1** (Weak sequential random dilation) | **All** $d \ge 2$, **all** $\varepsilon \in (0, 1/2)$; 2-slot adaptive comb half-diamond (tester) distance $\le \varepsilon$ (Yoshida et al. [`arXiv:2512.21260v2`](https://arxiv.org/abs/2512.21260v2), Fig. 8, with 1-bit $Z_C$ feed-forward). | $N \ge c_*\min\!\big(\dfrac{1}{\varepsilon},\; \dfrac{d^{3/2}}{\sqrt{\varepsilon}}\big)$ forward calls to $B$ | [§3](#corollary-a-1) |
| **ASB-28** | **Theorem B** (General `QC-CC(M, N)`) | **All** $d \ge 2$, **all** $\varepsilon \in (0, 1/2)$; 2-unitary Haar mixtures for $d = 2$ and all $d \ge 16$ (even & odd uniformly), pinched 4-unitary for $3 \le d \le 15$. | $\dfrac{1}{MN} \le C\!\left(\dfrac{\sqrt{\varepsilon}}{d^2} + \dfrac{\sqrt{\varepsilon}}{d\sqrt{M}} + \dfrac{\sqrt{\varepsilon}}{d\sqrt{N}} + \varepsilon\right)$; for $M, N \ge d^2$: $MN \ge c\min\!\big(\dfrac{1}{\varepsilon}, \dfrac{d^2}{\sqrt{\varepsilon}}\big)$ | [§4](#4-unrestricted-qccmn-lower-bound) |
| **ASB-28** | **Theorem B(3) & Cor. B.1** | Adaptive outcome-dependent splits $M + N \le q$; general real dilution $R_{\lambda,\mu}$ with $\lambda, \mu \le d^{-2}$. | $Q_\varepsilon(\mathcal S_d) \ge c\min\!\big(\varepsilon^{-1/2},\; d\,\varepsilon^{-1/4}\big)$; $\delta_{\mathrm{full}}(\lambda, \mu) \ge c\,d^4\lambda^2\mu^2$ | [§4](#corollary-b-1) |
| **ASB-29** | **Proposition C.1** (Additive barrier) | Any Hermitian $\mathrm{SU}(d)$-invariant 1-slot causal $L_B$ ($\operatorname{Tr}_{A_O} L_B = 0$, $L_B\vert\Phi^+_{B_j}\rangle = 0$, unit signal) across the full 3-dim walled-Brauer commutant ($d \ge 3$; 2-dim at $d = 2$). | $\lambda_{\max}(\langle\hat V_A\vert S_B^2\vert\hat V_A\rangle) = \Omega\!\big(\frac{K}{d^2} + \frac{K^2}{d^3}\big) \implies \mathrm{SNR}(S_B) = O\!\big(\min(\sqrt{K}\,d, d^{3/2})\big)$ | [§5.2](#proposition-c-1) |
| **ASB-29** | **Theorem C** (Resolvent witness) | **All** $d \ge 2$, **all** $K \ge 1$, **all** $c > 0$; closed-form $M_{\mathrm{res}}^{(c)} = \varphi_c(\rho) - \frac{I_{A_O}}{d}\otimes \operatorname{Tr}_{A_O}[\varphi_c(\rho)]$. | Exact Woodbury signal identity; at $c = 2, 1 \le K \le d^2$: $\mathrm{SNR}(M_{\mathrm{res}}^{(2)}) \ge \frac{1}{3\sqrt{2}}(1 - \frac{3}{2d^2})\sqrt{K}\,d$; at $K = d^2$: **$\ge \frac{1}{2\sqrt{2}}(1 - \frac{3}{2d^2})\,d^2$** | [§5.3](#theorem-c) |

*Key improvements over [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md):*
- **Theorem A** eliminates every restriction and heavy component of `ASB-18` Theorem 7: no $\varepsilon \ge C_1(\ln d)^7 d^{-6}$ floor, no $e^{-c_2 d^2}$ additive floor (holds all the way to $\varepsilon \to 0^+$), no $\ln d$ boundary slivers, no $4 \mid d$ pinching reduction, no 4-phase adjoint-orbit ensemble, no trace bias $c = 1/(3\sqrt{K})$, no $M_{\mathrm{test}}$ observable, no $S_4$ Weingarten table, and no Bell-monogamy register-saving circuit. It uses only independent pure Haar unitaries $U, V_1, \dots, V_r \sim \mathrm{Haar}(\mathrm{SU}(d))$ ($r = \lfloor c_0 d^2 \rfloor$, $K = \lfloor c_K d \rfloor$).
- **Theorem B** improves `ASB-17` Theorem 4 by a **full factor of $d$** in the large-call product $MN$ ($d^2/\sqrt{\varepsilon}$ vs. $d/\sqrt{\varepsilon}$) and a **full factor of $\sqrt{d}$** in symmetric total query complexity $Q_\varepsilon(\mathcal S_d)$ ($d\,\varepsilon^{-1/4}$ vs. $\sqrt{d}\,\varepsilon^{-1/4}$), already at $K = 1$ using strict 2-unitary Haar mixtures for $d = 2$ and all $d \ge 16$ (even and odd uniformly).
- **Exact comparison of Theorem B with `05` Proposition 7.1 and Theorem 5:** In [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) Proposition 7.1, the weak-Bell $(1, 1)$ simulator of $R_{\lambda,\mu}$ achieves error $\varepsilon_{\mathrm{UB}} = \frac{d^2 - 1}{4}\,\lambda\mu\min(\lambda, \mu) + O(d^4\lambda\mu\min(\lambda,\mu)^2)$ whenever $\min(\lambda, \mu) \le d^{-2}$. At $(\lambda, \mu) = (1/M, 1/N)$, since $\min(1/M, 1/N) = 1/\max(M, N)$, this error is $\Theta\!\big(\frac{d^2}{MN\max(M, N)}\big)$. Theorem B matches Proposition 7.1 to the **exact exponent across all $(M, N)$ satisfying $\min(M, N) \le d^2 \le \max(M, N)$** (for instance: $(1, d^2) \mapsto d^{-2}$, $(d, d^2) \mapsto d^{-3}$, $(d, d^4) \mapsto d^{-7}$, $(d^2, d^2) \mapsto d^{-4}$, $(d^2, d^4) \mapsto d^{-8}$). When $\min(M, N) > d^2$, Theorem B's lower bound $\Theta(d^4/(M^2 N^2))$ is strictly smaller than Proposition 7.1's $\Theta(d^2/(MN\max(M,N)))$ (e.g., at $M = N = d^3$: $d^{-8}$ vs. $d^{-7}$), consistent with the quadratic-in-both-parameters scaling $\delta_{\mathrm{full}}(\lambda, \mu) = \Theta(\lambda^2\mu^2)$ of `05` Theorem 5. Corollary B.1 generalizes `05` Theorem 5 to $\delta_{\mathrm{full}}(\lambda, \mu) \ge c\,d^4\lambda^2\mu^2$ for all real $\lambda, \mu \in [0, d^{-2}]$ (while at $\lambda = 1, \mu \le d^{-2}$, $\frac{\sqrt{\lambda\varepsilon}}{d}$ dominates and yields $\delta_{\mathrm{full}}(1, \mu) \ge c\,d^2\mu^2$, matching Proposition 7.1).

### 1.2 Updated $(d, \varepsilon)$ Phase Diagrams

#### Single-slot two-sided adaptive $\mathrm{QC\text{-}CC}(1, N)$ (with $\varepsilon = d^{-a}$)

| Regime of $a = \log_d(1/\varepsilon)$ | `ASB-16` (`05` Thm. 3) | `ASB-17` (`05` Thm. 4) | `ASB-18` (`05` Thm. 7) | **Theorem A (`ASB-27`)** | `05` Prop. 7.2 ($K=d$) | `ASB-06` dPBT UB ([`02`](02-optimized-pbt-upper-bound.md)) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $0 < a \le 2$ | $d^a$ | — | — | **$d^a$** | — | $d^{2 + a/2}$ |
| $2 \le a \le 5/2$ | $d^2$ | $d^{1 + a/2}$ | $d^a$ *(up to $\sqrt{\ln d}$)* | **$d^a$** *(no logs)* | $d^{3/2 + a/2}$ | $d^{2 + a/2}$ |
| $5/2 \le a \le 3$ | $d^2$ | $d^{1 + a/2}$ | $d^{(10 + 3a)/7}$ | **$d^a$** *(hits $d^3$ at $a=3$)* | $d^{3/2 + a/2}$ | $d^{2 + a/2}$ |
| $3 \le a \le 6$ | $d^2$ | $d^{1 + a/2}$ | $d^{(10 + 3a)/7}$ | **$d^{3/2 + a/2}$** | $d^{3/2 + a/2}$ | $d^{2 + a/2}$ |
| $a > 6$ ($\varepsilon \to 0^+$) | $d^2$ | $d^{1 + a/2}$ | *drops to $d^{1 + a/2}$* | **$d^{3/2 + a/2}$** | $d^{3/2 + a/2}$ | $d^{2 + a/2}$ |

*(The regime transition of Theorem A occurs at $a = 3$, i.e. $\varepsilon = d^{-3}$, where $N = \Theta(d^3)$.)*

#### Symmetric total adaptive budget $Q_\varepsilon(\mathcal S_d)$ (with $\varepsilon = d^{-a}$)

| Regime of $a = \log_d(1/\varepsilon)$ | `ASB-14` (`05` Thm. 1) | `ASB-16` (`05` Thm. 3) | `ASB-17` (`05` Thm. 4) | **Theorem B (`ASB-28`)** | Gain over best prior precision bound |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $0 < a \le 2$ | $d^{a/4}$ | $d^{a/2}$ | — | **$d^{a/2}$** | $1\times$ (matches) |
| $2 \le a \le 4$ | $d^{a/4}$ | $d$ | $d^{1/2 + a/4}$ | **$d^{a/2}$** *(hits $d^2$ at $a=4$)* | up to **$d^{1/2}$** (at $a=4$: $d^2$ vs. $d^{3/2}$) |
| $a \ge 4$ ($\varepsilon \to 0^+$) | $d^{a/4}$ | $d$ | $d^{1/2 + a/4}$ | **$d^{1 + a/4}$** | **$d^{1/2}$ everywhere** |

*(The regime transition of Theorem B occurs at $a = 4$, i.e. $\varepsilon = d^{-4}$, where $Q_\varepsilon = \Theta(d^2)$. For fixed $\varepsilon \in (0, 1/2)$ with $a \to 0$, see [`09-depth-hierarchy-and-asymmetric-closure.md`](09-depth-hierarchy-and-asymmetric-closure.md) `ASB-30` for the log-free, Bisio-free $Q_\varepsilon(\mathcal S_d) = \Omega((\frac{1}{2}-\varepsilon)^2 d)$ bound.)*

---

<a id="2-preliminaries-vectorization-and-stopping-time-comb-causality"></a>
## 2. Preliminaries, Vectorization, and Stopping-Time Comb Causality

Conventions match [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md): $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$, $\mathrm{Ad}_U(\rho) := U\rho U^\dagger$, $\mathcal S_d[A, B]$ has Kraus operators $W_{\alpha\beta} = |0\rangle\langle 0|_C \otimes B_\beta A_\alpha + |1\rangle\langle 1|_C \otimes A_\alpha B_\beta$ (sending $|\Phi_d^+\rangle_{R_T P_T} \mapsto |VU\rangle_{R_T F_T}$ on $|0\rangle_C$ and $|UV\rangle_{R_T F_T}$ on $|1\rangle_C$ for $A = \mathrm{Ad}_U, B = \mathrm{Ad}_V$), and $\mathcal S_+[A, B]\,(\rho_T) := \mathcal S_d[A, B]\,(|+\rangle\langle +|_C \otimes \rho_T)$. Normalized Choi states are $J_{\mathrm{state}}(\Phi) := (\mathrm{id}_R \otimes \Phi)(|\Phi_{\dim R}^+\rangle\langle\Phi_{\dim R}^+|)$.

### 2.1 Unit-Normalized Comb and Vectorization Conventions

For a $(1, K_1)$ adaptive comb
$$
W \;\in\; \mathrm{Pos}\!\big(\mathcal H_{P_C} \otimes \mathcal H_{P_T} \otimes \mathcal H_A \otimes \mathcal H_{B_{[K_1]}} \otimes \mathcal H_{F_C} \otimes \mathcal H_{F_T}\big),
$$
where $\dim P_C = \dim F_C = 2$, $\dim P_T = \dim F_T = d$, $\mathcal H_A = A_I \otimes A_O \cong \mathbb C^{d^2}$, $\mathcal H_{B_j} = B_{j,I} \otimes B_{j,O} \cong \mathbb C^{d^2}$, and $\operatorname{Tr}[W] = 2 d^{K_1 + 2}$, define the **unit-normalized** Choi operator
$$
\hat W \;:=\; \frac{W}{2 d^{K_1 + 2}}, \qquad \operatorname{Tr}[\hat W] \;=\; 1.
$$
Matching $|W\rangle\rangle := \sum_{i,j=0}^{d-1} W_{ji}\,|i\rangle_{\mathrm{in}}|j\rangle_{\mathrm{out}}$ (and normalized $|W\rangle := d^{-1/2}|W\rangle\rangle$), the unnormalized link-product vector for a unitary $U \in U(d)$ is
$$
|U^*\rangle\rangle \;:=\; \sum_{i,j=0}^{d-1} U^*_{ji}\,|i\rangle_{\mathrm{in}}|j\rangle_{\mathrm{out}},
\qquad \||U^*\rangle\rangle\|^2 = d,
\qquad \mathbb E_{U \sim \mathrm{Haar}(\mathrm{SU}(d))}\!\big[d\,|U^*\rangle\rangle\langle\langle U^*|\big] = I_{d^2},
$$
so that $\langle\langle U^*|(|p\rangle_{\mathrm{in}}|a\rangle_{\mathrm{out}}) = U_{ap}$ and contracting along the $|00\rangle_{P_C F_C}$ path yields $\sum_a V_{fa} U_{ap} = (VU)_{fp}$ identically. Inserting $\mathrm{Ad}_U$ into $A$ and $\mathrm{Ad}_{V_1}, \dots, \mathrm{Ad}_{V_{K_1}}$ into $B_1, \dots, B_{K_1}$ yields the normalized Choi output state on $(R_C, R_T, F_C, F_T) \cong \mathbb C^{4 d^2}$ (identifying $R_C R_T \cong P_C P_T$ via the probe $|\Phi_{2d}^+\rangle = |\Phi_2^+\rangle_{R_C P_C}\otimes|\Phi_d^+\rangle_{R_T P_T}$):
$$
\rho(U, V_{[K_1]}) \;=\; \frac{1}{2d}\, L(U, V_{[K_1]})\, W\, L(U, V_{[K_1]})^\dagger \;=\; d^{K_1 + 1}\, L(U, V_{[K_1]})\, \hat W\, L(U, V_{[K_1]})^\dagger,
$$
where $L(U, V_{[K_1]}) := \langle\langle U^*|_A \otimes \bigotimes_{j=1}^{K_1} \langle\langle V_j^*|_{B_j}$. In particular, $\mathbb E_{U, V_{[K_1]}}[\operatorname{Tr}(\rho)] = \operatorname{Tr}[\hat W] = 1$. Every $(k, k)$-moment over $\mathrm{Haar}(\mathrm{SU}(d))$ equals the corresponding moment over $\mathrm{Haar}(\mathrm{U}(d))$ by global-phase cancellation.

Write $|\Phi_d^+\rangle := \frac{1}{\sqrt{d}}\sum_{i=0}^{d-1}|i, i\rangle$, $\Pi_{\Phi^+} := |\Phi_d^+\rangle\langle\Phi_d^+|$, and $P_{\mathrm{adj}} := I_{d^2} - \Pi_{\Phi^+}$. For any subsystem $X$ of dimension $d$, denote the conditional expectation onto $I_X \otimes \mathcal L(\mathcal H_{\bar X})$ by
$$
\mathcal P_X(H) \;:=\; \frac{I_X}{d} \otimes \operatorname{Tr}_X(H).
$$
Two elementary properties are used throughout:
- **Operator-norm contractivity:** $\mathcal P_X(H) = \mathbb E_{W \sim \mathrm{Haar}(\mathrm{U}(d))}[(W_X \otimes I) H (W_X^\dagger \otimes I)]$, so $\|\mathcal P_X(H)\|_{\mathrm{op}} \le \|H\|_{\mathrm{op}}$ and $\|(I - \mathcal P_X)(H)\|_{\mathrm{op}} \le 2\|H\|_{\mathrm{op}}$.
- **Partial-trace Pythagorean dominance:** For any operator $M$ on $\mathcal H_X \otimes \mathcal H_{\bar X}$ and $R := (I - \mathcal P_X)(M)$,
  $$
  \operatorname{Tr}_X[R R^\dagger] \;=\; \operatorname{Tr}_X[M M^\dagger] - \frac{1}{d}\operatorname{Tr}_X(M)\operatorname{Tr}_X(M)^\dagger \;\preceq\; \operatorname{Tr}_X[M M^\dagger],
  \qquad
  \operatorname{Tr}_X[R^\dagger R] \;\preceq\; \operatorname{Tr}_X[M^\dagger M].
  \tag{2.1}
  $$

### 2.2 Two-Sided Adaptive Stopping-Time Decomposition

Any two-sided adaptive simulator $\mathcal Q \in \mathrm{QC\text{-}CC}(1, K_1)$ decides at each step (via a finite-outcome quantum instrument on its private memory) whether to query $A$ next or the next unused $B$-slot. Labeling the $B$-slots in their chronological query order (before permuting slots), $\hat W = \sum_{t=0}^{K_1} \hat W^{(t)}$ where each unnormalized sub-comb $\hat W^{(t)} \succeq 0$ corresponds to the event that $A$ is queried immediately after $B_t$ and before $B_{t+1}$ ($B_1 \prec \cdots \prec B_t \prec A \prec B_{t+1} \prec \cdots \prec B_{K_1}$). Because the decision $t = k$ is made strictly *before* feeding $A_O$ and before preparing $B_{t+1,I}$, all operations from $A_O$ onward are unconditioned CPTP maps, so $\hat W^{(t)}$ satisfies the downward causal hierarchy:
$$
\operatorname{Tr}_{F}[\hat W^{(t)}] = \frac{I_{B_{K_1, O}}}{d} \otimes \hat W^{(t)}_{< K_1},
\quad
\operatorname{Tr}_{B_{s, I}}[\hat W^{(t)}_{< s}] = \frac{I_{B_{s-1, O}}}{d} \otimes \hat W^{(t)}_{< s-1} \;\;(s > t+1),
\quad
\operatorname{Tr}_{B_{t+1, I}}[\hat W^{(t)}_{< t+1}] = \frac{I_{A_O}}{d} \otimes \hat W^{(t)}_{\le t}
\tag{2.2}
$$
(with $\operatorname{Tr}_F[\hat W^{(K_1)}] = \frac{I_{A_O}}{d}\otimes \hat W^{(K_1)}_{\le K_1}$ for $t = K_1$). Importantly, the branch weight $\operatorname{Tr}[\hat W^{(t)}]$ *may* depend on past outputs $B_{1,O}, \dots, B_{t,O}$ (so causality is *not* assumed at slots $s \le t$), yet $\sum_{t=0}^{K_1}\operatorname{Tr}[\hat W^{(t)}] = 1$ and downward tracing in (2.2) yields two exact annihilation rules:
1. If $H$ acts as $I_{F_C F_T}$ on $F$, as **literal identity** $I_{B_r}$ on all $r > t$, and obeys $\operatorname{Tr}_{A_O}(H) = 0$, then $\operatorname{Tr}[H \hat W^{(t)}] = 0$.
2. If $s \in \{t+1, \dots, K_1\}$ and $H$ acts as $I_{F_C F_T}$ on $F$, as **literal identity** $I_{B_r}$ on all $r > s$, and obeys $\operatorname{Tr}_{B_{s, O}}(H) = 0$, then $\operatorname{Tr}[H \hat W^{(t)}] = 0$.

### 2.3 Two Auxiliary Small-Dimension Tools ($X$-Basis Twirl and 4-Pauli Check)

We record two one-line reductions used in both Theorem A and Theorem B to pass cleanly from full-control $\mathcal S_d$ to fixed-control $\mathcal S_+$ and to exclude $0$-query strategies on $\varepsilon \in [1/3, 1/2)$:

1. **Lossless $X$-basis $R_C \to F_C$ controlled-$Z$ twirl:** On $J_{\mathrm{state}}(\mathcal S_d[A, B])$ (input probe $|\Phi_2^+\rangle_{R_C P_C}\otimes|\Phi_d^+\rangle_{R_T P_T}$), measure $R_C$ in the $X$-basis $\{|+\rangle, |-\rangle\}$, apply $Z_{F_C}$ conditioned on outcome $|-\rangle$, and discard $R_C$. Since $\mathcal S_d[A, B]\,(|-\rangle\langle -|_C\otimes \rho) = (Z_{F_C}\otimes I)\,\mathcal S_+[A, B]\,(\rho)\,(Z_{F_C}\otimes I)$, this CPTP map sends $J_{\mathrm{state}}(\mathcal S_d[A, B]) \mapsto J_{\mathrm{state}}(\mathcal S_+[A, B])$ identically. By trace-distance contractivity, applying the same CPTP map to $J_{\mathrm{state}}(\mathcal Q[A, B])$ yields an adaptive simulator $\mathcal Q_+$ obeying
   $$
   \mathrm{TD}\big(J_{\mathrm{state}}(\mathcal Q_+[A, B]),\, J_{\mathrm{state}}(\mathcal S_+[A, B])\big) \;\le\; \mathrm{TD}\big(J_{\mathrm{state}}(\mathcal Q[A, B]),\, J_{\mathrm{state}}(\mathcal S_d[A, B])\big) \;\le\; \varepsilon
   \tag{2.3}
   $$
   with **zero** factor-of-$2$ error inflation (in particular preserving the odd-$d = 3$ block-replication cutoff $\frac{3}{2}\varepsilon < \frac{1}{2} \iff \varepsilon < \frac{1}{3}$).
2. **4-Pauli non-degeneracy check ($M, N \ge 1$ for all $d \ge 2$ and all $\varepsilon \in (0, 1/2)$):** Under the block-replication lift $\iota_{\mathrm{all}}(\Phi)(\rho) := (\mathrm{id}_k\otimes \Phi)(P_{2k}\rho P_{2k}) + \Pi_{d - 2k}\rho\Pi_{d - 2k}$ ($k := \lfloor d/2 \rfloor \ge 1$, so $d - 2k \in \{0, 1\}$; note $\iota_{\mathrm{all}}(\mathrm{Ad}_P)$ is a pure unitary for even $d$ and the 2-unitary pinched mixture $\frac{1}{2}\mathrm{Ad}_{(I_k\otimes P)\oplus 1} + \frac{1}{2}\mathrm{Ad}_{(I_k\otimes P)\oplus(-1)}$ for odd $d$), suppose $N = 0$, so $\rho_0 := J_{\mathrm{state}}(\mathcal Q_+[\mathrm{id}_d, B])$ is independent of $B$. Evaluate on the four lifted qubit Paulis $B_P := \iota_{\mathrm{all}}(\mathrm{Ad}_P)$ ($P \in \{I, X, Y, Z\}$), whose target states are $\tau_P := |+\rangle\langle +|\otimes\big(\frac{2k}{d}|\psi_P\rangle\langle\psi_P| + \frac{d-2k}{d}|\mathrm{tail}\rangle\langle\mathrm{tail}|\big)$, where $|\psi_P\rangle := (2k)^{-1/2}|I_k\otimes P\rangle\rangle$ are pairwise orthonormal and orthogonal to $|\mathrm{tail}\rangle := |d-1, d-1\rangle$ (for odd $d$). Measuring the orthonormal projectors $\{|+\rangle\langle +|\otimes |\psi_P\rangle\langle\psi_P|\}_{P}$ (probabilities $p_P$, sum $p$), $\{|+\rangle\langle +|\otimes |\mathrm{tail}\rangle\langle\mathrm{tail}|\}$ (probability $q$, with $q = 0$ if $d$ is even), and their complement ($1 - p - q$) yields, by data processing and $p \le 1 - q$,
   $$
   \max_P \mathrm{TD}(\rho_0, \tau_P) \;\ge\; \frac{1}{4}\sum_P \frac{1}{2}\!\left(\left|\frac{2k}{d} - p_P\right| + \sum_{Q \ne P} p_Q + \left|\frac{d-2k}{d} - q\right| + (1 - p - q)\right)
   \;\ge\; \frac{1}{2}\!\left(\frac{2k}{d} + \frac{1 - q}{2} + \left|\frac{d-2k}{d} - q\right|\right).
   $$
   The convex function $q \mapsto \frac{1-q}{2} + |\frac{d-2k}{d} - q|$ attains its global minimum at $q = \frac{d-2k}{d}$ with value $\frac{k}{d}$, giving
   $$
   \max_{P \in \{I, X, Y, Z\}} \mathrm{TD}(\rho_0, \tau_P) \;\ge\; \frac{2\lfloor d/2\rfloor}{d}\cdot\frac{3}{4} \;\ge\; \frac{2}{3}\cdot\frac{3}{4} \;=\; \frac{1}{2} \;>\; \varepsilon \qquad (\forall\, d \ge 2,\;\; \forall\, \varepsilon \in (0, 1/2)).
   \tag{2.4}
   $$
   Hence $N \ge 1$ (and symmetrically $M \ge 1$) holds strictly on the lifted Pauli promise for every $d \ge 2$ and every $\varepsilon \in (0, 1/2)$. *(A 2-element pair $\{I, X\}$ only yields $\frac{2}{3}\cdot\frac{1}{2} = \frac{1}{3}$ at $d = 3$ and would miss $\varepsilon \in [1/3, 1/2)$.)*

---

<a id="3-zero-cutoff-qcc1n-lower-bound"></a>
## 3. Zero-Cutoff Two-Sided Adaptive $\mathrm{QC\text{-}CC}(1, N)$ Lower Bound and Random Dilation Corollary (**ASB-27**)

<a id="theorem-a"></a>
**Theorem A (`ASB-27`: Zero-Cutoff Two-Sided $\mathrm{QC\text{-}CC}(1, N)$ Lower Bound).**
*There exist universal constants $c_* > 0$, $c_0 \in (0, 1/16]$, and $d_0 \ge 70$ such that for **every** integer $d \ge 2$, **every** $\varepsilon \in (0, 1/2)$, and **every** two-sided adaptive single-slot simulator $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ satisfying $\mathrm{TD}\big(J_{\mathrm{state}}(\mathcal Q[A, B]),\, J_{\mathrm{state}}(\mathcal S_d[A, B])\big) \le \varepsilon$ (a fortiori half-diamond error $\le \varepsilon$) on all promise pairs $(A, B)$ where*
- *$A$ is a **pure unitary** ($A = \mathrm{Ad}_U$, $U \in \mathrm{SU}(d)$) for $d = 2$, even $4 \le d < d_0$, and all $d \ge d_0$, and a **2-unitary pinched mixture** $\iota_{\mathrm{all}}(\mathrm{Ad}_U)$ for odd $3 \le d < d_0$, and*
- *$B$ is an $(r+1)$-unitary mixture ($r = \lfloor c_0 d^2 \rfloor$) for $d \ge d_0$, a pinched 4-unitary mixture for $3 \le d < d_0$, and a 2-unitary Clifford mixture for $d = 2$,*

*we have*
$$
N \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; \frac{d^{3/2}}{\sqrt{\varepsilon}}\right).
\tag{3.1}
$$

<a id="corollary-a-1"></a>
**Corollary A.1 (`ASB-27`: Weak Sequential Random Stinespring Dilation).**
*Let $B \in \mathrm{CPTP}(\mathbb C^d)$ be an unknown $d$-dimensional channel. Simulating two weak sequential forward calls to a shared random Stinespring dilation of $B$ in 2-slot adaptive comb half-diamond (tester) distance at most $\varepsilon$ requires*
$$
N \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; \frac{d^{3/2}}{\sqrt{\varepsilon}}\right)
$$
*forward calls to $B$ for **every** $d \ge 2$ and **every** $\varepsilon \in (0, 1/2)$.*

*Proof of Corollary A.1.* By the exact reduction of Yoshida et al. ([`arXiv:2512.21260v2`](https://arxiv.org/abs/2512.21260v2), Fig. 8; see also [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) Theorem 7 and [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md) Corollary 6.1), placing a single call to $A$ between the two sequential calls to $B$'s shared random Stinespring isometry $V_B : \mathbb C^d \to \mathbb C^d \otimes E$ (controlled on the switch qubit $C$, with a SWAP test on the two delayed environment registers $(E_1, E_2)$ followed by a **1-bit classical feed-forward $Z_C$** conditioned on the antisymmetric outcome) implements $\mathcal S_d[A, B]$ exactly. Replacing the two sequential dilation calls by any ordinary $N$-call simulator $\mathcal Q_B$ of 2-slot adaptive comb half-diamond error $\le \varepsilon$ produces a two-sided adaptive simulator $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ of $\mathcal S_d[A, B]$ with half-diamond (hence single-probe full-control) error $\le \varepsilon$ for every inserted CPTP channel $A \in \mathrm{CPTP}(\mathbb C^d)$ — including the pure unitaries for $d = 2$, even $4 \le d < d_0$, and $d \ge d_0$, as well as the 2-unitary pinched mixtures $A = \iota_{\mathrm{all}}(\mathrm{Ad}_U)$ for odd $3 \le d < d_0$. Applying Theorem A yields the stated bound. $\square$

---

### Complete Self-Contained Proof of Theorem A

#### Step 1: Reduction to $d \ge d_0$ and $\varepsilon \in (0, d^{-2}]$, and Pure-Haar Ensemble

First apply the lossless $X$-basis $R_C \to F_C$ controlled-$Z$ twirl (2.3) whenever invoking fixed-control $\mathcal S_+$ baselines:
- **Small dimensions $2 \le d < d_0$** (universal $d_0 \ge 70$ fixed below): Apply [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) Theorem 1 (`ASB-14`) with $M = 1$ (using the block-replication lift $\iota_{\mathrm{all}}$ for $3 \le d < d_0$, where $\iota_{\mathrm{all}}(\mathrm{Ad}_U)$ is pure unitary for even $d$ and a 2-unitary pinched mixture for odd $d$, inflating $\varepsilon$ by at most $\frac{d}{2\lfloor d/2\rfloor} \le \frac{3}{2}$). For $\varepsilon < 1/3$ (so $\frac{3}{2}\varepsilon < 1/2$), `ASB-14` yields $N \ge c_1 \varepsilon^{-1/2}$; for $\varepsilon \in [1/3, 1/2)$, the 4-Pauli check (2.4) yields $N \ge 1 \ge \frac{1}{\sqrt{3}}\varepsilon^{-1/2}$. Thus $N \ge c'_1 \varepsilon^{-1/2}$ for all $\varepsilon \in (0, 1/2)$ and $2 \le d < d_0$. When $\varepsilon \le d_0^{-3}$ we have $\varepsilon^{-1/2} \ge d_0^{-3/2} d^{3/2}\varepsilon^{-1/2}$, while for $\varepsilon \in (d_0^{-3}, 1/2)$ trivially $N \ge 1 > d_0^{-3}\varepsilon^{-1}$.
- **Large error $\varepsilon \in (d^{-2}, 1/2)$ (and baseline $N \ge c_3 d^2$ for $\varepsilon \le d^{-2}$) with pure unitary $A$ ($d \ge d_0$):** Invoke the **univariate $M = 1$ specialization** of [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) Theorem 3 (`ASB-16`) so that $A = \mathrm{Ad}_U$ stays strictly pure unitary (no $x$-dilution): fix $A = \mathrm{Ad}_U$ and vary $B_y = (1 - y)\mathrm{id}_d + y\mathrm{Ad}_V$ ($y \in [0, 1]$) for independent $U, V \sim \mathrm{Haar}(\mathrm{SU}(d))$. By (2.3), $\mathcal Q_+$ simulates $\mathcal S_+[\mathrm{Ad}_U, B_y]$ to error $\le \varepsilon$. If $N = 0$, averaging over $V$ forces $\varepsilon \ge 1 - d^{-2} > 1/2$, impossible; thus $N \ge 1$. With $Q_{U,V} := \frac{1}{4}(|s^+\rangle - |r^+\rangle)(\langle s^+| - \langle r^+|)$ (which obeys $0 \preceq Q_{U,V} \preceq I$, annihilates $|+\rangle|U\rangle$, and has $q_d := \mathbb E\operatorname{Tr}[Q_{U,V}|s^+\rangle\langle s^+|] \ge \frac{1}{4}(1 - d^{-2})^2$), the univariate Bernstein polynomial $p(y) := \mathbb E_{U,V}\operatorname{Tr}[Q_{U,V} J_{\mathrm{state}}(\mathcal Q_+[\mathrm{Ad}_U, B_y])] = \sum_{b=0}^N B_{N,b}(y)\,\tilde\alpha_b$ ($\tilde\alpha_b \ge 0$) obeys $|p(y) - q_d y| \le \varepsilon$ on $[0, 1]$. Using the exact ratio bound $B_{N,b}(1/(kN)) / B_{N,b}(1/N) \le e k^{-b}$ ($k > e$, `05` Lemma 5.1) and $B_{N,0}(1/(kN))\tilde\alpha_0 \le p(0) \le \varepsilon$, evaluating at $y_2 = 1/(kN)$ ($k = 6$) and dividing by $B_{N,1}(y_2) \le k^{-1}$ gives
  $$
  \tilde\alpha_1 \;\ge\; \left(1 - \frac{e}{k}\right)\frac{q_d}{N} - \left(2k + \frac{e}{k}\right)\varepsilon.
  $$
  Meanwhile, on $H_d^{(1)}(U, V) := \operatorname{span}\{|+\rangle|U\rangle, |s^+\rangle\} \subset H_d(U, V)$, positivity at $y_1 = 1/N$ ($B_{N,1}(1/N) \ge e^{-1}$) gives $\mathbb E[\langle s^-|\sigma_1|s^-\rangle] \le \mathbb E[\operatorname{Tr}[\Pi_{H_d^{(1)}}^\perp \sigma_1]] \le e\varepsilon$, where $\sigma_1 := J_{\mathrm{state}}(\bar{\mathcal Q}_{+,1}[\mathrm{Ad}_U, \mathrm{Ad}_V])$. Repeating Steps 2 and 4 of `05` Theorem 3 verbatim gives $N \ge c_3 \min(d^2, 1/\varepsilon)$ with a universal constant $c_3 > 0$ using **pure unitary** $A = \mathrm{Ad}_U$. For $\varepsilon \in (d^{-2}, 1/2)$, $\min(d^2, 1/\varepsilon) = 1/\varepsilon = \min(1/\varepsilon, d^{3/2}/\sqrt{\varepsilon})$.

Assume henceforth that $d \ge d_0$ and $\varepsilon \in (0, d^{-2}]$, so $N \ge c_3 d^2$. Fix universal constants $c_0 \in (0, 1/16]$ (chosen in Step 2) and $c_K \in (0, \min(\frac{1}{60}, \frac{\sqrt{c_0}}{40}))$, and set (independent of $\varepsilon$):
$$
r \;:=\; \lfloor c_0 d^2 \rfloor, \qquad K \;:=\; \lfloor c_K d \rfloor \;\ge\; 4, \qquad y_0 \;:=\; \frac{K}{r N}.
$$
Taking $d_0 \ge 70$ large enough ensures $K \ge 4$, $r y_0 = K/N \le c_K / (c_3 d) \le 1/4$, and $K \le r / 4$.

Draw independent **pure Haar** unitaries $U, V_1, \dots, V_r \sim \mathrm{Haar}(\mathrm{SU}(d))$. For each $j \in [r]$, define the unnormalized traceless part (smooth, with no singularity at $V_j \in Z(\mathrm{SU}(d))$):
$$
\mathring V_j \;:=\; V_j - \frac{\operatorname{Tr}(V_j)}{d}\,I_d,
\qquad \|\mathring V_j\|_{\mathrm{op}} \le 2,
\qquad \frac{1}{d}\operatorname{Tr}(\mathring V_j^\dagger \mathring V_j) = 1 - \frac{|\operatorname{Tr} V_j|^2}{d^2} \le 1.
$$
Feed $A = \mathrm{Ad}_U$ and $B_{\vec y} := (1 - \sum_{j=1}^r y_j)\mathrm{id}_d + \sum_{j=1}^r y_j \mathrm{Ad}_{V_j}$ into $\mathcal Q$ (padded with discarded dummy queries to exactly $1$ call to $A$ and $N$ calls to $B$), expanding over slot assignments $\mathbf s \in \{0, 1, \dots, r\}^N$ ($0$ denotes $\mathrm{id}_d$):
$$
J_{\mathrm{state}}\big(\mathcal Q[\mathrm{Ad}_U, B_{\vec y}]\big) \;=\; \sum_{\mathbf s \in \{0,\dots,r\}^N} p_{\vec y}(\mathbf s)\,\rho_{\mathbf s}(U, \vec V).
$$
For each $\mathbf s$, put $n_j(\mathbf s) := |\{i \in [N] : s_i = j\}|$, $S_0(\mathbf s) := \{j \in [r] : n_j = 0\}$, $S_1(\mathbf s) := \{j \in [r] : n_j = 1\}$ ($K_1 := |S_1|$), $R(\mathbf s) := \{j \in [r] : n_j \ge 2\}$, $S(\mathbf s) := S_1 \cup R$, and $K_{\mathrm{nz}}(\mathbf s) := \sum_{j=1}^r n_j$. Define the **collision-free good set** (discarding *all* repeated-unitary strings $R(\mathbf s) \ne \emptyset$):
$$
\mathrm{good}_0 \;:=\; \big\{\mathbf s \in \{0, \dots, r\}^N \;:\; K_{\mathrm{nz}}(\mathbf s) \le 4K \;\;\text{and}\;\; R(\mathbf s) = \emptyset\big\}.
$$

On $(R_C, R_T, F_C, F_T) \cong \mathbb C^{4d^2}$, the target Choi state is $\tau_{\vec y} = (1 - \sum_{j=1}^r y_j)|\psi_A\rangle\langle\psi_A| + \sum_{j=1}^r y_j |\psi_{\mathrm{sw}, j}\rangle\langle\psi_{\mathrm{sw}, j}|$, where
$$
|\psi_A\rangle := |\Phi_2^+\rangle|U\rangle,
\qquad
|\psi_{\mathring V_j}\rangle := \frac{1}{\sqrt{2}}\big(|00\rangle|\mathring V_j U\rangle + |11\rangle|U\mathring V_j\rangle\big),
\qquad
|\psi_{\mathrm{sw}, j}\rangle = \frac{\operatorname{Tr} V_j}{d}|\psi_A\rangle + |\psi_{\mathring V_j}\rangle.
$$
Note $\langle\psi_A|\psi_{\mathring V_j}\rangle = 0$, $\|\psi_{\mathring V_j}\|^2 \le 1$, and $(G_{\mathrm{all}})_{jk} := \langle\psi_{\mathring V_j}|\psi_{\mathring V_k}\rangle = \frac{1}{d}\operatorname{Tr}(\mathring V_j^\dagger \mathring V_k)$ satisfies $\mathbb E[G_{\mathrm{all}}] = (1 - d^{-2}) I_r$.

#### Step 2: Gram Concentration, Schur–Weyl Moment Dominance, and Zero-Cutoff Leakage Bound

For any unit vector $w \in \mathbb C^r$, $f_w(\vec V) := d^{-1/2}\big\|\sum_{j=1}^r w_j \mathring V_j\big\|_F$ satisfies $f_w^2 = w^\dagger G_{\mathrm{all}} w$, $\mathbb E[f_w^2] = 1 - d^{-2}$, and $\ell^2$-Hilbert–Schmidt Lipschitz constant $\le d^{-1/2}$ (since projection onto traceless matrices is contractive in $\|\cdot\|_F$). On the product manifold $\mathrm{SU}(d)^r$ equipped with the Hilbert–Schmidt metric, the Ricci curvature is $\mathrm{Ric}(\mathrm{SU}(d)^r) = \frac{d}{2} g_{\mathrm{HS}}$ (Killing form $B(X, Y) = 2d\operatorname{Tr}(XY)$), **independent of $r$**. By Gromov–Lévy concentration (Meckes, *The Random Matrix Theory of the Classical Compact Groups*, 2019, Thm. 5.17) and a union bound over a $\frac{1}{8}$-net of $S^{2r-1}$ of size $\le 17^{2r} = e^{2 c_0(\ln 17) d^2}$ (which controls $\|G_{\mathrm{all}} - I_r\|_{\mathrm{op}}$ up to $(1 - 2/8)^{-1} = \frac{4}{3}$), there exist universal constants $c_0 \in (0, 1/16]$ and $c_2 > 0$ (independent of $r, K_1, d$) such that for all $d \ge d_0$, the event $\mathcal E := \{\|G_{\mathrm{all}} - I_r\|_{\mathrm{op}} \le 1/4\}$ obeys
$$
\mathbb P(\mathcal E^c) \;\le\; 2 e^{-c_2 d^2}.
\tag{3.2}
$$
For any subset $S \subseteq [r]$, put $\mathcal E_S := \{\|G_S - I_{|S|}\|_{\mathrm{op}} \le 1/4\} \supseteq \mathcal E$, so $\mathbb P(\mathcal E_S^c) \le 2 e^{-c_2 d^2}$.

<a id="lemma-3-1"></a>
**Lemma 3.1 (Schur–Weyl Moment Dominance on $\mathrm{SU}(d)$).**
*For every $d \ge 2$, every integer $n \ge 1$ (including $n > d$), and every $V \in \mathrm{SU}(d)$, letting $\Lambda_n := \mathbb E_{W \sim \mathrm{Haar}(\mathrm{SU}(d))}\big[|W^*\rangle\rangle\langle\langle W^*|^{\otimes n}\big]$,*
$$
|V^*\rangle\rangle\langle\langle V^*|^{\otimes n}
\;\preceq\;
\left(\sum_{\lambda \vdash n,\, \ell(\lambda) \le d} (\dim \mathcal V_\lambda^d)^2\right) \Lambda_n
\;\preceq\;
d^{2n}\,\Lambda_n.
\tag{3.3}
$$

*Proof.* Under Schur–Weyl duality, $(\mathbb C^d)^{\otimes n} = \bigoplus_{\lambda \vdash n,\, \ell(\lambda) \le d} \mathcal V_\lambda^d \otimes \mathcal S_\lambda$. For distinct partitions $\lambda \ne \mu$ of the same integer $n$ with $\ell(\lambda), \ell(\mu) \le d$, their $\mathrm{SU}(d)$ highest weights $(\lambda_1 - \lambda_d, \dots, \lambda_{d-1} - \lambda_d)$ are distinct (if all differences agree, $\sum_i \lambda_i = \sum_i \mu_i = n$ forces $\lambda_d = \mu_d$), so the $\mathcal V_\lambda^d$ are pairwise non-isomorphic $\mathrm{SU}(d)$-irreps and $\Lambda_n^{\mathrm{SU}(d)} = \Lambda_n^{\mathrm{U}(d)}$ identically (equivalently by $\mathrm{U}(1)$ phase invariance). Writing $|V^*\rangle\rangle^{\otimes n} = \sum_\lambda |V_\lambda^*\rangle\rangle \otimes |I_{\mathcal S_\lambda}\rangle\rangle$, Schur orthogonality yields $\Lambda_n = \sum_\lambda \frac{f^\lambda}{\dim \mathcal V_\lambda^d}\,\Pi_\lambda$, where $\Pi_\lambda = I_{\mathcal V_\lambda^* \otimes \mathcal V_\lambda} \otimes \frac{|I_{\mathcal S_\lambda}\rangle\rangle\langle\langle I_{\mathcal S_\lambda}|}{f^\lambda}$ are mutually orthogonal projectors ($f^\lambda := \dim \mathcal S_\lambda$). Thus $|V^*\rangle\rangle^{\otimes n} \in \operatorname{ran}(\Lambda_n)$ and
$$
\langle\langle V^*|^{\otimes n} \Lambda_n^+ |V^*\rangle\rangle^{\otimes n}
\;=\; \sum_\lambda \frac{\dim \mathcal V_\lambda^d}{f^\lambda}\cdot (\dim \mathcal V_\lambda^d)\cdot f^\lambda
\;=\; \sum_\lambda (\dim \mathcal V_\lambda^d)^2
\;\le\; \Big(\sum_\lambda \dim \mathcal V_\lambda^d\Big)^2
\;\le\; d^{2n}.
$$
(By Cauchy's identity, $\sum_{\lambda \vdash n, \ell(\lambda) \le d} (\dim \mathcal V_\lambda^d)^2 = \binom{n + d^2 - 1}{n}$.) Since $v v^\dagger \preceq (v^\dagger \Lambda_n^+ v)\Lambda_n$ for every $v \in \operatorname{ran}(\Lambda_n)$ (as $\Lambda_n^{-1/2} v v^\dagger \Lambda_n^{-1/2}$ is rank-1 with trace $v^\dagger \Lambda_n^+ v$), (3.3) follows. $\square$

**Pure-Haar static support subspace (for $\mathbf s \in \mathrm{good}_0$).** Fix $\mathbf s \in \mathrm{good}_0$ ($S = S_1(\mathbf s)$, $|S| = K_1 \le 4K$, $R(\mathbf s) = \emptyset$). Filling every slot with $s_i = 0$ by $\mathrm{id}_d$ gives a unit-normalized $(1, K_1)$ adaptive comb $\hat W_{\mathbf s} = \sum_{t=0}^{K_1} \hat W_{\mathbf s}^{(t)}$ ($\operatorname{Tr}[\hat W_{\mathbf s}] = 1$). Define $\mathcal V_{\mathbf s} := V_A \oplus V_S$ with $V_S := \operatorname{span}\{V_{S_j}^{\mathrm{adj}}\}_{j=1}^{K_1}$ via unit-normalized parametrizations:
- $|\hat V_A(\zeta)\rangle := \frac{1}{\sqrt{2 d^2}}\,|I\rangle\rangle_{P_C F_C}|I\rangle\rangle_{P_T A_I}|I\rangle\rangle_{A_O F_T}\otimes |\zeta\rangle_{B_{[K_1]}}$ ($\|\hat V_A(\zeta)\| = \|\zeta\|$, $\zeta \in \mathcal H_{B_{[K_1]}}$);
- $|\hat S_j(\xi)\rangle := \frac{1}{\sqrt{2}}\big(|00\rangle_{P_C F_C}|\hat s_{0,j}(\xi)\rangle + |11\rangle_{P_C F_C}|\hat s_{1,j}(\xi)\rangle\big)$ ($\|\hat S_j(\xi)\| = \|\xi\|$, $\xi \in \mathcal H_{B_{-j}}$), where
  $$
  |\hat s_{0,j}(\xi)\rangle := |\Phi^+_{P_T A_I}\rangle \otimes \frac{1}{\sqrt{d^2-1}}\sum_{a,f=0}^{d-1}|a\rangle_{A_O}\big(P_{\mathrm{adj}}^{B_j}|a,f\rangle_{B_j}\big)|\xi\rangle_{B_{-j}}|f\rangle_{F_T},
  $$
  $$
  |\hat s_{1,j}(\xi)\rangle := |\Phi^+_{A_O F_T}\rangle \otimes \frac{1}{\sqrt{d^2-1}}\sum_{p,a=0}^{d-1}|p\rangle_{P_T}|a\rangle_{A_I}\big(P_{\mathrm{adj}}^{B_j}|p,a\rangle_{B_j}\big)|\xi\rangle_{B_{-j}}.
  $$
We have $V_A \perp V_S$ identically, and for $j \ne k$, direct contraction yields $\langle \hat s_{0,j} | \hat s_{0,k} \rangle = \langle \hat s_{1,j} | \hat s_{1,k} \rangle = \frac{1}{d^2 - 1} P_{\mathrm{adj}}$ (from $B_k$ to $B_j$), so $\|P_{V_{S_j}^{\mathrm{adj}}} P_{V_{S_k}^{\mathrm{adj}}}\|_{\mathrm{op}} = \frac{1}{d^2 - 1}$. By Gershgorin's disk theorem, the oblique Gram operator $\mathcal G_S$ on $V_S$ obeys
$$
\left(1 - \frac{K_1}{d^2 - 1}\right) I \;\preceq\; \mathcal G_S \;\preceq\; \left(1 + \frac{K_1}{d^2 - 1}\right) I.
\tag{3.4}
$$
Set $P_\perp := I - P_{\mathcal V_{\mathbf s}}$ and $\hat W_{\mathbf s,\perp\perp} := P_\perp \hat W_{\mathbf s} P_\perp$.

<a id="lemma-3-2"></a>
**Lemma 3.2 (Pure-Haar $S_2$ Spectral Gap & Zero-$e^{-c_2 d^2}$ Leakage).**
*For all $d \ge d_0$ and all $\varepsilon \in (0, 1/2)$,*
$$
\mathbb E_{\mathbf s \sim p_{\vec y_0}}\!\Big[\mathbf 1_{\mathrm{good}_0}\,\operatorname{Tr}\big[\hat W_{\mathbf s,\perp\perp}\big]\Big] \;\le\; 4\,\varepsilon.
\tag{3.5}
$$

*Proof.* Let $R_{\mathrm{all}} := \Pi_{\operatorname{span}(\{|\psi_A\rangle\} \cup \{|\psi_{\mathring V_j}\rangle\}_{j=1}^r)}$ and $P_S := \Pi_{\operatorname{span}(\{|\psi_A\rangle\} \cup \{|\psi_{\mathring V_j}\rangle\}_{j \in S})}$. Since $I - R_{\mathrm{all}}$ kills $\tau_{\vec y_0}$ identically, $\delta_{\mathbf s} := \mathbb E_{U, \vec V}\operatorname{Tr}[(I - R_{\mathrm{all}})\rho_{\mathbf s}]$ satisfies $\mathbb E_{\mathbf s}[\delta_{\mathbf s}] \le \varepsilon$. Fix $\mathbf s \in \mathrm{good}_0$ and define $\mathcal H_S := \{\mathbb P_{S_0}(\mathcal E^c \mid V_S) \le 1/4\}$; by Markov's inequality and (3.2), $\mathbb P(\mathcal H_S^c) \le 8 e^{-c_2 d^2}$. On $\mathcal E$, the Schur complement satisfies $G_{S_0 \mid S} \succeq \frac{3}{4} I_{|S_0|}$, so $R_{\mathrm{all}} - P_S \preceq \frac{4}{3}(I - P_S)\big(\sum_{j \in S_0}|\psi_{\mathring V_j}\rangle\langle\psi_{\mathring V_j}|\big)(I - P_S)$. Using $\mathbb E_{V_j}[|\psi_{\mathring V_j}\rangle\langle\psi_{\mathring V_j}|] \preceq \frac{1}{d^2}(I - |\psi_A\rangle\langle\psi_A|)$ (by Cauchy–Schwarz on $\frac{1}{\sqrt 2}(|00\rangle + |11\rangle)$ and $\mathbb E[|\mathring V U\rangle\langle\mathring V U|] = \frac{1}{d^2}(I - |U\rangle\langle U|)$), on $\mathcal H_S$ we get (for $c_0 \le 1/16$):
$$
\mathbb E_{S_0}[I - R_{\mathrm{all}} \mid U, V_S] \;\succeq\; \left(1 - \frac{1}{4} - \frac{4 r}{3 d^2}\right)(I - P_S) \;\succeq\; \frac{1}{2}(I - P_S).
$$
Because $(I - P_S) L(U, V_S) P_{\mathcal V_{\mathbf s}} = 0$ identically for **every** $(U, V_S)$ (including on $\mathcal H_S^c$ and when $V_j \in Z(\mathrm{SU}(d))$),
$$
\delta_{\mathbf s} \;\ge\; \frac{1}{2}\,\mathbb E_{U, V_S}\!\big[\mathbf 1_{\mathcal H_S}\operatorname{Tr}[(I - P_S)\rho_{\mathbf s}]\big] \;=\; \frac{1}{2}\operatorname{Tr}\!\big[\hat W_{\mathbf s,\perp\perp}\,\mathcal A_{\mathbf s}\big],
$$
where $\mathcal A_{\mathbf s} := P_\perp \mathbb E_{U, V_S}\big[\mathbf 1_{\mathcal H_S}\, d|U^*\rangle\rangle\langle\langle U^*|_A \otimes \bigotimes_{j \in S}(d|V_j^*\rangle\rangle\langle\langle V_j^*|_{B_j}) \otimes (I - P_S)\big] P_\perp$. Write $\mathbf 1_{\mathcal H_S} = 1 - \mathbf 1_{\mathcal H_S^c}$ and $P_S = \mathbf 1_{\mathcal E_S} P_S + \mathbf 1_{\mathcal E_S^c} P_S$:
- *On $\mathcal H_S^c$ and $\mathcal E_S^c$:* Average $U$ first ($\mathbb E_U[d|U^*\rangle\rangle\langle\langle U^*|] = I_A$) and apply $d|V_j^*\rangle\rangle\langle\langle V_j^*| \preceq d^2 I_{B_j}$ for each $j \in S$ ($K_1 \le 4 c_K d$). This subtracts at most $(\mathbb P(\mathcal H_S^c) + \mathbb P(\mathcal E_S^c))\,d^{2 K_1} P_\perp \le 10 e^{8 c_K d \ln d - c_2 d^2} P_\perp \preceq \frac{1}{4} P_\perp$ for $d \ge d_0$. Because this subtraction is **multiplicative** in $\hat W_{\mathbf s,\perp\perp}$, it produces **zero** additive $e^{-c_2 d^2}$ floor.
- *On $\mathcal E_S$:* $P_S \preceq |\psi_A\rangle\langle\psi_A| + \frac{4}{3}\sum_{j \in S}|\psi_{\mathring V_j}\rangle\langle\psi_{\mathring V_j}|$ (both vanishing on $\{p_c \ne f_c\}$).
  - $\mathcal M_A := \mathbb E_U[d|U^*\rangle\rangle\langle\langle U^*| \otimes |\psi_A\rangle\langle\psi_A|]$ satisfies $\|P_\perp \mathcal M_A P_\perp\|_{\mathrm{op}} = \frac{1}{d^2 - 1}$ by exact $S_2$ Weingarten integration.
  - For each $j \in S$, $\mathcal M_{S_j} := \mathbb E_{U, V_j}[d|U^*\rangle\rangle\langle\langle U^*| \otimes d|V_j^*\rangle\rangle\langle\langle V_j^*| \otimes |\psi_{\mathring V_j}\rangle\langle\psi_{\mathring V_j}|] \succeq 0$ annihilates the anti-switch vector $|\hat S_j^-(\xi)\rangle := \frac{1}{\sqrt 2}(|00\rangle|\hat s_{0,j}(\xi)\rangle - |11\rangle|\hat s_{1,j}(\xi)\rangle)$ **identically** (since $\|\mathring V_j U\|_F = \|U \mathring V_j\|_F$). For the diagonal block $M_{00}$ on $|00\rangle\langle 00|$, averaging $U$ via exact $S_2$ Weingarten yields
    $$
    \mathbb E_U\big[d|U^*\rangle\rangle\langle\langle U^*|\otimes |\mathring V_j U\rangle\langle\mathring V_j U|\big]
    \;=\; \Pi_{\Phi^+}^{P_T A_I}\otimes |\mathring V_j\rangle\langle\mathring V_j|_{A_O F_T} + \frac{1}{d^2 - 1} P_{\mathrm{adj}}^{P_T A_I}\otimes (I\otimes \mathring V_j)P_{\mathrm{adj}}(I\otimes \mathring V_j^\dagger).
    $$
    The second term is $\preceq \frac{\|\mathring V_j\|_{\mathrm{op}}^2}{d^2 - 1} I \preceq \frac{4}{d^2 - 1} I$. In the first term, averaging $V_j$ via exact $S_2$ Weingarten yields $K_{\mathrm{adj}} := (I_{B_j}\otimes P_{\mathrm{adj}}^{A_O F_T})(\Pi_{\Phi^+}\otimes \Pi_{\Phi^+} + \frac{1}{d^2 - 1} P_{\mathrm{adj}}\otimes P_{\mathrm{adj}})(I_{B_j}\otimes P_{\mathrm{adj}}^{A_O F_T}) \preceq \frac{d^2 - 1}{d^2}|\hat s_{0,j}\rangle\langle\hat s_{0,j}| + \frac{1}{d^2 - 1} I$ (exact spectrum $\big\{\frac{d^4-2d^2+2}{d^2(d^2-1)},\, \frac{1}{d^2-1},\, \frac{2}{d^2(d^2-1)},\, 0\big\}$). Thus $M_{00} \preceq \frac{d^2 - 1}{2 d^2}|\hat s_{0,j}\rangle\langle\hat s_{0,j}| + \frac{5}{2(d^2 - 1)} I$, and symmetrically for $M_{11}$. Any $|v\rangle = |00\rangle|v_0\rangle + |11\rangle|v_1\rangle \perp V_{S_j}^{\mathrm{adj}}$ decomposes orthogonally as $|v\rangle = \sqrt{2}|\hat S_j^-(\alpha)\rangle + |00\rangle|v_0'\rangle + |11\rangle|v_1'\rangle$ with $|v_c'\rangle \perp |\hat s_{c,j}\rangle$ and $\|v_0'\|^2 + \|v_1'\|^2 \le \|v\|^2$. Dropping $|\hat S_j^-\rangle \in \ker\mathcal M_{S_j}$ and applying Cauchy–Schwarz gives $\langle v|\mathcal M_{S_j}|v\rangle \le 2(\langle v_0'|M_{00}|v_0'\rangle + \langle v_1'|M_{11}|v_1'\rangle) \le \frac{5}{d^2 - 1}\|v\|^2$. Thus $\|P_\perp \mathcal M_{S_j} P_\perp\|_{\mathrm{op}} \le \frac{5}{d^2 - 1}$.

Hence $\mathcal A_{\mathbf s} \succeq \big(1 - \frac{1}{4} - \frac{1}{d^2 - 1} - \frac{20 K_1}{3(d^2 - 1)}\big) P_\perp \succeq \frac{1}{2} P_\perp$ for $d \ge d_0$, yielding $\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}] \le 4\delta_{\mathbf s}$. Taking $\mathbb E_{\mathbf s}[\mathbf 1_{\mathrm{good}_0}\,\cdot\,]$ gives (3.5). $\square$

#### Step 3: Exact Signal Extraction Restricted to $\mathrm{good}_0$ (No $\ln d$, No $e^{-c_2 d^2}$)

For each $j \in [r]$, set $y_0' := \frac{y_0}{1 - y_0}$, $B_{-j} := (1 - (r-1)y_0')\mathrm{id}_d + y_0'\sum_{i \ne j}\mathrm{Ad}_{V_i}$, and $B^{(j)}(z) := (1-z)B_{-j} + z\mathrm{Ad}_{V_j}$ ($z \in [0, 1]$), so $B^{(j)}(y_0) = B_{\vec y_0}$. Put $h_j(z) := \mathbb E_{U, \vec V}\langle\psi_{\mathring V_j}|\rho^{(j)}(z)|\psi_{\mathring V_j}\rangle = \sum_{m=0}^N B_{N,m}(z)\,\alpha_{j,m}$ ($\alpha_{j,m} \ge 0$). Since $\mathbb E|\operatorname{Tr} V|^2 = 1$ and $\mathbb E|\operatorname{Tr} V|^4 = 2$ ($d \ge 2$):
- On $j$: $\mathbb E[(1 - d^{-2}|\operatorname{Tr} V_j|^2)^2] = 1 - \frac{2}{d^2} + \frac{2}{d^4} \ge \frac{7}{8}$ ($d \ge 4$).
- On $i \ne j$: $\mathbb E_{V_i, V_j}|\frac{1}{d}\operatorname{Tr}(\mathring V_j^\dagger V_i)|^2 = \frac{d^2 - 1}{d^4} < \frac{1}{d^2}$, contributing at most $(r-1)y_0' d^{-2} \le \frac{2K}{d^2 N} \le \frac{2 c_K}{d N}$.
- Hence $\big|h_j(z) - (1 - \frac{2}{d^2} + \frac{2}{d^4}) z\big| \le \frac{2 c_K}{d N} + \varepsilon$ for all $z \in [0, 1]$.

Applying univariate nonnegative Bernstein extraction:
- For $m \ge 2$, evaluating at $z = m/N$ and using $B_{N,m}(m/N) \ge \frac{1}{3\sqrt{m}}$ (exact minimum of $B_{N,m}(m/N)\sqrt{m}$ is $\ge 0.3688 > 1/3$) gives $\alpha_{j,m} \le 3 m^{3/2}(\frac{2}{N} + \varepsilon)$.
- For $m = 0$, since $\bar\rho_{j,0}$ is independent of $V_j$ and $\mathbb E_{V_j}[|\psi_{\mathring V_j}\rangle\langle\psi_{\mathring V_j}|] \preceq \frac{1}{d^2}(I - |\psi_A\rangle\langle\psi_A|)$, evaluating at $z = 0$ gives $\alpha_{j,0} \le \frac{1}{d^2}(\frac{2K}{N} + \varepsilon) \le \frac{2 c_K}{dN} + \frac{\varepsilon}{d^2}$.
- Evaluating at $z = \frac{1}{kN}$ with **$k = 30$** (using $B_{N,m}(1/(kN)) \le \frac{1}{m!\,k^m}$ and $B_{N,1}(1/(kN)) \le \frac{1}{k}$) yields
  $$
  \alpha_{j,1} \;\ge\; \left(\frac{7}{8} - k\sum_{m=2}^\infty \frac{6 m^{3/2}}{m!\,k^m} - \frac{4 k c_K}{d}\right)\frac{1}{N} - C_1\varepsilon \;\ge\; \frac{1}{2N} - C_1\varepsilon,
  $$
  since at $k = 30$ we have $\frac{7}{8} - 30\sum_{m=2}^\infty \frac{6 m^{3/2}}{m!\,30^m} = 0.5863\ldots > 0.50$ and $\frac{120 c_K}{d} \le \frac{2}{d} < 0.086$ for all $d \ge d_0 \ge 70$. *(Equivalently, using the ratio bound $B_{N,m}(1/(kN))/B_{N,m}(1/N) \le e k^{-m} \le e k^{-2}$ for $m \ge 2$ gives $\frac{7}{8} - \frac{e}{20} = 0.7391\ldots > 0.50$ already at $k = 20$.)*
- Summing over $j \in [r]$ with $B_{N,1}(y_0) = \frac{K}{r}(1 - \frac{K}{rN})^{N-1} \ge \frac{3K}{4r}$ (since $r y_0 \le 1/4$ and $(1 - x/N)^{N-1} \ge 1 - x \ge 3/4$) yields
  $$
  H_1 \;:=\; \mathbb E_{\mathbf s}\!\left[\sum_{j \in S_1(\mathbf s)} h_j^{(\mathbf s)}\right] \;\ge\; \frac{3K}{8N} - C_2 K\varepsilon.
  $$

Now subtract the two complements of $\mathrm{good}_0$:
1. **High-weight tail $\{K_{\mathrm{nz}}(\mathbf s) > 4K\}$ (eliminating the $\ln d$ cutoff):** Put $B(t) := (1-t)\mathrm{id}_d + t \cdot \frac{1}{r}\sum_{\ell=1}^r \mathrm{Ad}_{V_\ell}$ and $g(t) := \mathbb E_{U,\vec V}\operatorname{Tr}[(I - |\psi_A\rangle\langle\psi_A|) J_{\mathrm{state}}(\mathcal Q[\mathrm{Ad}_U, B(t)])] = \sum_{m=0}^N B_{N,m}(t)\,\beta_m$. Since $|g(t) - (1 - d^{-2})t| \le \varepsilon$, at $t = m/N$ we get $\beta_m \le 3\sqrt{m}(\frac{m}{N} + \varepsilon)$. Because $0 \preceq |\psi_{\mathring V_j}\rangle\langle\psi_{\mathring V_j}| \preceq I - |\psi_A\rangle\langle\psi_A|$ and $K_1 \le K_{\mathrm{nz}} = m$, we bound $B_{N,m}(K/N)$ by $\mathrm{Pois}_K(m) := e^{-K} K^m / m!$ via **exact term-by-term dominance** valid for all $N \ge 1$ and all $m \ge 2K + 1$ (trivially $0 \le \mathrm{Pois}_K(m)$ if $m > N$; for $2K + 1 \le m \le N$, apply $1 - x \le e^{-x}$):
   $$
   \frac{B_{N, m}(K/N)}{\mathrm{Pois}_K(m)}
   \;=\; \left(\prod_{j=0}^{m-1}\Big(1 - \frac{j}{N}\Big)\right)\frac{(1 - K/N)^{N - m}}{e^{-K}}
   \;\le\; \exp\!\left(-\frac{m(m-1)}{2N} + \frac{Km}{N}\right)
   \;=\; \exp\!\left(\frac{m(2K - m + 1)}{2N}\right)
   \;\le\; 1.
   $$
   For every $K \ge 4$ and $m \ge m_0 := 4K + 1$, the consecutive ratio of $a_m := \mathrm{Pois}_K(m)\,m^{5/2}$ is $\frac{K}{m+1}(\frac{m+1}{m})^{5/2} \le \frac{K}{4K+2}(\frac{4K+2}{4K+1})^{5/2} \le 0.2564$. Hence by Stirling's inequality ($m_0! \ge \sqrt{2\pi m_0}\,(m_0/e)^{m_0}$),
   $$
   \frac{1}{K}\sum_{m > 4K} B_{N,m}(K/N)\,3 m^{5/2}
   \;\le\; \frac{3}{1 - 0.2564}\,\frac{m_0^{5/2}\mathrm{Pois}_K(m_0)}{K}
   \;\le\; 1.0685 \times 10^{-3} \;<\; \frac{1}{100} \qquad (\forall\, K \ge 4,\;\forall\, N \ge 1),
   $$
   so $\mathbb E_{\mathbf s}\big[\mathbf 1_{K_{\mathrm{nz}} > 4K}\sum_{j \in S_1} h_j^{(\mathbf s)}\big] \le \frac{1}{100}(\frac{K}{N} + K\varepsilon)$. *(Exact Poisson ratio at $K = 4$ is $1.0562 \times 10^{-3}$, decaying exponentially in $K$.)*

2. **Collision tail $\{K_{\mathrm{nz}}(\mathbf s) \le 4K,\; R(\mathbf s) \ne \emptyset\}$ (eliminating $e^{-c_2 d^2}$ via Lemma 3.1):** Split by $\mathbf 1_{\mathcal E_S} + \mathbf 1_{\mathcal E_S^c}$:
   - *On $\mathcal E_S$:* Union-bound over $\ell \in [r]$ with $n_\ell(\mathbf s) \ge 2$. Set $|\hat\varphi_\ell\rangle := |\psi_{\mathring V_\ell}\rangle / \|\psi_{\mathring V_\ell}\|$ (well-defined on $\mathcal E_S$ since $\|\psi_{\mathring V_\ell}\|^2 \ge 3/4$) and $\Pi_{\perp A,\ell} := I - |\psi_A\rangle\langle\psi_A| - |\hat\varphi_\ell\rangle\langle\hat\varphi_\ell|$. Splitting $|\psi_{\mathring V_j}\rangle = \Pi_{\perp A,\ell}|\psi_{\mathring V_j}\rangle + \langle\hat\varphi_\ell|\psi_{\mathring V_j}\rangle|\hat\varphi_\ell\rangle$, on $\mathcal E_S$ we have $\sum_{j \in S_1}|\psi_{\mathring V_j}\rangle\langle\psi_{\mathring V_j}| \preceq \frac{5}{4} I$ and $\sum_{j \in S_1}|\langle\hat\varphi_\ell|\psi_{\mathring V_j}\rangle|^2 \le \frac{4}{3}\cdot(\frac{1}{4})^2 = \frac{1}{12}$, so Cauchy–Schwarz gives
     $$
     \mathbf 1_{\mathcal E_S}\sum_{j \in S_1}\langle\psi_{\mathring V_j}|\rho_{\mathbf s}|\psi_{\mathring V_j}\rangle
     \;\le\; \frac{5}{2}\operatorname{Tr}[\Pi_{\perp A,\ell}\rho_{\mathbf s}] + \frac{2}{9}\langle\psi_{\mathring V_\ell}|\rho_{\mathbf s}|\psi_{\mathring V_\ell}\rangle.
     $$
     On $B^{(\ell)}(z)$, $\Pi_{\perp A,\ell}$ annihilates **both** $|\psi_A\rangle$ and $|\psi_{\mathrm{sw},\ell}\rangle$, so $\operatorname{Tr}[\Pi_{\perp A,\ell}\tau^{(\ell)}(z)] \le (1-z)(r-1)y_0' \le \frac{2K}{N}$ uniformly for all $z \in [0, 1]$. Thus the $m$-th Bernstein coefficient satisfies $\theta_{\ell, m} \le 3\sqrt{m}(\frac{2K}{N} + \varepsilon)$. Summing over $\ell \in [r]$ and $m \ge 2$ at $z = y_0 = K/(rN)$ (where $\sum_{m \ge 2} B_{N,m}(y_0) m^{3/2} \le C_3 (N y_0)^2 = C_3 K^2 / r^2$ and combining with $\alpha_{\ell, m} \le 3 m^{3/2}(\frac{2}{N} + \varepsilon)$) yields
     $$
     \le\; C_4\,r\cdot\frac{K^2}{r^2}\!\left(\frac{K}{N} + \varepsilon\right)
     \;=\; C_4\,\frac{K^2}{r}\!\left(\frac{K}{N} + \varepsilon\right)
     \;\le\; \frac{1}{100}\!\left(\frac{K}{N} + K\varepsilon\right)
     $$
     for $c_K / \sqrt{c_0} \le 1/40$ and $K/r \le 1/4$ (numerically $(C_{4,1} + C_{4,2})/1600 \approx 0.0077 < 0.01$).
   - *On $\mathcal E_S^c$:* Fix $\mathbf s$ with $K_{\mathrm{nz}}(\mathbf s) \le 4K$ and hold $U$ fixed. Define the PSD operator on $\mathcal H_{B_{[K_{\mathrm{nz}}]}}$
     $$
     Y_{\mathbf s}(U) \;:=\; \frac{1}{2d}\,\operatorname{Tr}_{R, F}\!\Big[\langle\langle U^*|_A (I - |\psi_A\rangle\langle\psi_A|)\, W_{\mathbf s}\, (I - |\psi_A\rangle\langle\psi_A|)|U^*\rangle\rangle_A\Big] \;\succeq\; 0,
     $$
     so that $\operatorname{Tr}[(I - |\psi_A\rangle\langle\psi_A|)\rho_{\mathbf s}(U, V_S)] = \operatorname{Tr}\big[Y_{\mathbf s}(U)\bigotimes_{i \in S(\mathbf s)} |V_i^*\rangle\rangle\langle\langle V_i^*|^{\otimes n_i}\big]$. Applying **Lemma 3.1** to each $i \in S(\mathbf s)$ (with $\sum_i n_i = K_{\mathrm{nz}} \le 4K$) gives $\bigotimes_i |V_i^*\rangle\rangle\langle\langle V_i^*|^{\otimes n_i} \preceq d^{2 K_{\mathrm{nz}}}\,\mathbb E_{V'_S}\big[\bigotimes_i |{V'_i}^*\rangle\rangle\langle\langle {V'_i}^*|^{\otimes n_i}\big]$. Multiplying by $\mathbf 1_{\mathcal E_S^c}(V_S)\cdot K_1$ and averaging over $(U, V_S)$ yields the **multiplicative** bound
     $$
     \mathbb E_{U, V_S}\!\left[\mathbf 1_{\mathcal E_S^c}\sum_{j \in S_1}\langle\psi_{\mathring V_j}|\rho_{\mathbf s}|\psi_{\mathring V_j}\rangle\right]
     \;\le\; 4K \cdot 2 e^{-c_2 d^2} d^{8K}\,\mathbb E_{U, V_S}\!\big[\operatorname{Tr}[(I - |\psi_A\rangle\langle\psi_A|)\rho_{\mathbf s}]\big]
     \;\le\; \frac{1}{100}\,\mathbb E_{U, V_S}\!\big[\operatorname{Tr}[(I - |\psi_A\rangle\langle\psi_A|)\rho_{\mathbf s}]\big]
     $$
     for $d \ge d_0$ (since $8 c_K d \ln d \ll c_2 d^2$). Summing over all $\mathbf s$ with $K_{\mathrm{nz}} \le 4K$ gives $\le \frac{1}{100} g(K/N) \le \frac{1}{100}(\frac{K}{N} + \varepsilon)$.

Combining yields $H_1^{\mathrm{good}_0} := \mathbb E_{\mathbf s}[\mathbf 1_{\mathrm{good}_0}\sum_{j \in S_1} h_j^{(\mathbf s)}] \ge \frac{K}{3N} - C_5 K\varepsilon$. Translate this to oblique signal weights $|e_k^{\mathrm{obl}}|^2 := \sum_{t=0}^{K_1}\sum_\nu \|\xi_{\nu, k}^{(t)}\|^2$ (from $\hat W_{\mathbf s}^{(t)} = \sum_\nu |w_\nu^{(t)}\rangle\langle w_\nu^{(t)}|$ with $|w_\nu^{(t)}\rangle = |\hat V_A(\zeta_\nu^{(t)})\rangle + \sum_{k=1}^{K_1}|\hat S_k(\xi_{\nu, k}^{(t)})\rangle + |w_{\nu,\perp}^{(t)}\rangle$). Note $\mathcal M_{S_j} P_{V_A} = 0$, $\langle\hat S_j(\xi_j)|\mathcal M_{S_j}|\hat S_j(\xi_j)\rangle = \frac{d^4-2d^2+2}{d^2(d^2-1)}\|\xi_j\|^2 < \|\xi_j\|^2$, $\langle\hat S_k(\xi_k)|\mathcal M_{S_j}|\hat S_k(\xi_k)\rangle \le \frac{1}{d^2 - 1}\|\xi_k\|^2$ ($k \ne j$, as tracing $B_k$ puts $\Pi_{\Phi^+}^{P_T A_I}\otimes \frac{1}{d^2-1}P_{\mathrm{adj}}^{A_O F_T}$ on the $|00\rangle$ half, killing $P_{\mathrm{adj}}^{P_T A_I}$), and $\|P_\perp \mathcal M_{S_j} P_\perp\|_{\mathrm{op}} \le \frac{5}{d^2 - 1}$. Splitting $V + \perp$ with $\|x+y\|^2 \le 2\|x\|^2 + 2\|y\|^2$, and applying Young's inequality $\|u + v\|^2 \le (1 + \eta)\|u\|^2 + (1 + \eta^{-1})\|v\|^2$ with $\eta = 1/4$ (so **$1 + \eta^{-1} = 5$**) between $k = j$ and $\sum_{k \ne j}$ yields
$$
\sum_{j=1}^{K_1}\operatorname{Tr}[\mathcal M_{S_j}\hat W_{\mathbf s}]
\;\le\; 2\!\left(1 + \frac{1}{4} + \frac{5 K_1^2}{d^2 - 1}\right)\sum_{k=1}^{K_1}|e_k^{\mathrm{obl}}|^2 + \frac{10 K_1}{d^2 - 1}\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}]
\;\le\; 3\sum_{k=1}^{K_1}|e_k^{\mathrm{obl}}|^2 + \frac{10 K_1}{d^2 - 1}\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}],
$$
since for $K_1 \le 4 c_K d \le d/15$ and $d \ge 4$, $\frac{5 K_1^2}{d^2 - 1} \le \frac{d^2}{45(d^2-1)} \le 0.0238$ and $2(1.25 + 0.0238) \le 2.55 < 3$. Applying Lemma 3.2 yields
$$
E_1 \;:=\; \mathbb E_{\mathbf s}\!\left[\mathbf 1_{\mathrm{good}_0}\sum_{k=1}^{K_1}|e_k^{\mathrm{obl}}|^2\right] \;\ge\; \frac{K}{9 N} - C_6 K\varepsilon.
\tag{3.6}
$$

#### Step 4: Closed-Form Exact Operators $\hat L_A^{(j)}, \hat L_B^{(j)}$

For $d \ge 2$ and each slot $j \in [K_1]$, define on $P_C \otimes P_T \otimes A \otimes B_{[K_1]}$ (acting as identity on $F_C, F_T, B_{-j}$):
$$
\begin{aligned}
\hat L_A^{(j)} &\;:=\; \frac{2 d^4}{(d^2 - 1)^2}\,|1\rangle\langle 1|_{P_C} \otimes I_{A_O} \otimes P_{\mathrm{adj}}^{P_T A_I}\!\left(\Pi_{\Phi^+}^{P_T B_{j,I}} \otimes \Big(\Pi_{\Phi^+}^{A_I B_{j,O}} - \frac{I}{d^2}\Big)\right)\!P_{\mathrm{adj}}^{P_T A_I}, \\
\hat L_B^{(j)} &\;:=\; \frac{2 d^2}{d^2 - 2}\,|0\rangle\langle 0|_{P_C} \otimes \Pi_{\Phi^+}^{P_T A_I} \otimes P_{\mathrm{adj}}^{B_j}\!\left(\Big(\Pi_{\Phi^+}^{A_O B_{j,I}} - \frac{I}{d^2}\Big) \otimes I_{B_{j,O}}\right)\!P_{\mathrm{adj}}^{B_j}.
\end{aligned}
\tag{3.7}
$$
Direct algebraic contraction yields:
1. **Exact causality:** $\operatorname{Tr}_{B_{j,O}}(\hat L_A^{(j)}) = 0$ and $\operatorname{Tr}_{A_O}(\hat L_B^{(j)}) = 0$.
2. **Exact spectrum & negative-part lower bound:**
   $$
   -\frac{2 d^2}{(d^2 - 1)^2} I \;\preceq\; \hat L_A^{(j)} \;\preceq\; 2 I,
   \qquad
   -\frac{2}{d^2 - 2} I \;\preceq\; \hat L_B^{(j)} \;\preceq\; 2 I
   \qquad \big(\|\hat L_A^{(j)}\|_{\mathrm{op}} = \|\hat L_B^{(j)}\|_{\mathrm{op}} = 2\big).
   \tag{3.8}
   $$
   *(Drop $\Pi_{\Phi^+}^{P_T B_{j,I}}\otimes \Pi_{\Phi^+}^{A_I B_{j,O}} \succeq 0$ and $\Pi_{\Phi^+}^{A_O B_{j,I}}\otimes I_{B_{j,O}} \succeq 0$ for the lower bounds; note $\frac{2 d^2}{(d^2-1)^2} < \frac{2}{d^2-2}$ for all $d \ge 2$.)*
3. **Exact eigenvectors & signal:** $\hat L_A^{(j)}|\hat S_j(\xi)\rangle = 2\cdot\frac{1}{\sqrt 2}|11\rangle|\hat s_{1,j}(\xi)\rangle$ and $\hat L_B^{(j)}|\hat S_j(\xi)\rangle = 2\cdot\frac{1}{\sqrt 2}|00\rangle|\hat s_{0,j}(\xi)\rangle$, hence
   $$
   \langle\hat S_j(\xi)|\hat L_A^{(j)}|\hat S_j(\xi)\rangle \;=\; \langle\hat S_j(\xi)|\hat L_B^{(j)}|\hat S_j(\xi)\rangle \;=\; \|\xi\|^2,
   \qquad
   \big\|\hat L_o^{(j)}|\hat S_j(\xi)\rangle\big\| \;=\; \sqrt{2}\,\|\xi\|.
   $$
4. **Identical vanishing of post-$A$ $V_A$, `C5a`, same-slot cross, and $V_A \times V_A$:**
   - $\hat L_A^{(j)}|\hat V_A(\zeta)\rangle \equiv 0$ (as $P_{\mathrm{adj}}^{P_T A_I}|\Phi^+_{P_T A_I}\rangle = 0$);
   - $\hat L_B^{(j)}|\Phi^+_{B_j}\rangle \equiv 0$ (as $P_{\mathrm{adj}}^{B_j}|\Phi^+_{B_j}\rangle = 0$ — kills `C5a` identically);
   - $\langle\hat V_A(\zeta)|\hat L_B^{(j)}|\hat S_j(\xi)\rangle = \sqrt{2}\langle\hat V_A(\zeta)|00, \hat s_{0,j}(\xi)\rangle \equiv 0$ (eliminates $M_{\mathrm{test}}$);
   - $\langle\hat V_A(\zeta)|\hat L_B^{(j)}|\hat V_A(\zeta')\rangle = \frac{1}{2d}\langle\zeta|\operatorname{Tr}_{A_O}(\hat L_B^{(j)})|\zeta'\rangle \equiv 0$.
5. **Exact `C2` & `C3` pre-$A$ $V_A$-variance:**
   - *Diagonal ($j = k$):* Using $\operatorname{Tr}_{A_O}[(\Pi_{\Phi^+}^{A_O B_{j,I}} - I/d^2)^2] = \frac{d^2 - 1}{d^3} I$, $\langle\hat V_A|(\hat L_B^{(j)})^2|\hat V_A\rangle = \frac{1}{2d}\operatorname{Tr}_{A_O}[(\hat L_B^{(j)})^2] \preceq \frac{2}{d^2 - 2}\,I_{B_{[K_1]}}$.
   - *Cross ($j \ne k$):* Direct index contraction $\operatorname{Tr}_{A_O}[(\Pi_{\Phi^+}^{A_O B_{j,I}} - I/d^2)(\Pi_{\Phi^+}^{A_O B_{k,I}} - I/d^2)] = \frac{1}{d^2}(\mathrm{SWAP}_{B_{j,I}, B_{k,I}} - \frac{I}{d})$ yields
     $$
     K_B^{(1,2)} \;:=\; \langle\hat V_A|\hat L_B^{(j)}\hat L_B^{(k)}|\hat V_A\rangle \;=\; \frac{2 d}{(d^2 - 2)^2}\, P_{\mathrm{adj}}^{\otimes 2}\!\left(\Big(\mathrm{SWAP}_{B_{j,I}, B_{k,I}} - \frac{I}{d}\Big)\otimes I_{B_{j,O} B_{k,O}}\right)\!P_{\mathrm{adj}}^{\otimes 2} \;\preceq\; \frac{2(d - 1)}{(d^2 - 2)^2}\,I,
     \tag{3.9}
     $$
     since $\lambda_{\max}(\mathrm{SWAP} - I/d) = 1 - 1/d$. Thus for $\hat S_B^{(t)} := \sum_{j=1}^t \hat L_B^{(j)}$ (and setting $\hat S_A^{(t)} := \sum_{j=t+1}^{K_1} \hat L_A^{(j)}$),
     $$
     \big\langle\hat V_A(\zeta)\big|(\hat S_B^{(t)})^2\big|\hat V_A(\zeta)\big\rangle \;\le\; \left(\frac{2 t}{d^2 - 2} + \frac{2 t(t - 1)(d - 1)}{(d^2 - 2)^2}\right)\|\zeta\|^2 \;\le\; O\!\left(\frac{K_1}{d^2} + \frac{K_1^2}{d^3}\right)\|\zeta\|^2.
     \tag{3.10}
     $$

#### Step 5: Exact Multi-Slot Causal Neumann Cancellation of `C5b` to Literal Zero

The **only** remaining nonzero block inside $\mathcal V_{\mathbf s}$ (besides the desired signal on $V_S$) is `C5b`: the cross-slot map $\mathcal A_m(H) : \mathcal H_{B_{-m}} \to \mathcal H_{B_{[K_1]}}$ defined by $\langle\zeta|\mathcal A_m(H)|\xi\rangle := \langle\hat V_A(\zeta)|H|\hat S_m(\xi)\rangle$, evaluated on $\hat S_B^{(t)}$ ($m \in [K_1]$). For each $k \in [K_1]$, write $S_{0,k}(f) : \mathcal H_{B_{-k}} \to \mathcal H_{A_O}\otimes \mathcal H_{B_{[K_1]}}$ for the $F_T = f$ slice of $|\hat s_{0,k}(\cdot)\rangle$ ($S_{0,k}(f)^\dagger S_{0,k}(f) = \frac{1}{d} I_{B_{-k}}$, $\sum_f S_{0,k}(f)^\dagger S_{0,k}(f) = I_{B_{-k}}$).

For any operator $T : \mathcal H_{B_{-k}} \to \mathcal H_{B_{[K_1]}}$, define two causal annihilators on $|0\rangle\langle 0|_{P_C} \otimes \Pi_{\Phi^+}^{P_T A_I} \otimes \mathcal H_{A_O} \otimes \mathcal H_{B_{[K_1]}}$:
$$
\hat R_k(T) \;:=\; 2\sqrt{d}\,|0\rangle\langle 0|_{P_C}\otimes \Pi_{\Phi^+}^{P_T A_I}\otimes \sum_{f=0}^{d-1}\big(|f\rangle_{A_O}\otimes T\big)\,S_{0,k}(f)^\dagger,
\qquad
\hat R_{k,\mathrm{both}}(T) \;:=\; \frac{d^2}{d^2 - 1}(I - \mathcal P_{A_O})(I - \mathcal P_{B_{k,O}})\hat R_k(T).
\tag{3.11}
$$

<a id="lemma-3-3"></a>
**Lemma 3.3 (Exact Properties & Sharp Contraction of $\hat R_k, \hat R_{k,\mathrm{both}}$).**
*For every $d \ge 2$, every $K_1 \ge 1$, every $k, m \in [K_1]$, and every $T : \mathcal H_{B_{-k}} \to \mathcal H_{B_{[K_1]}}$:*
1. *Exact causality:* $\operatorname{Tr}_{A_O}(\hat R_k(T)) = 0$ (since $\sum_a \langle a, a|P_{\mathrm{adj}}^{B_k} = \sqrt{d}\langle\Phi^+|P_{\mathrm{adj}}^{B_k} = 0$); $\operatorname{Tr}_{A_O}(\hat R_{k,\mathrm{both}}(T)) = \operatorname{Tr}_{B_{k,O}}(\hat R_{k,\mathrm{both}}(T)) = 0$.
2. *Exact diagonal inversion:* $\mathcal A_k(\hat R_k(T)) = T$ and $\mathcal A_k(\hat R_{k,\mathrm{both}}(T)) = T$ (since $\hat Q_k(T) := \hat R_k(T) - (I - \mathcal P_{A_O})(I - \mathcal P_{B_{k,O}})\hat R_k(T) = (I - \mathcal P_{A_O})\mathcal P_{B_{k,O}}\hat R_k(T)$ obeys $\mathcal A_k(\hat Q_k(T)) = \frac{1}{d^2} T$).
3. *Exact norms:*
   $$
   \|\hat R_k(T)\|_{\mathrm{op}} = 2\|T\|_{\mathrm{op}},
   \qquad
   \big\|\hat R_k(T)^\dagger |\hat V_A(\zeta)\rangle\big\| = \sqrt{2}\,\|T^\dagger\zeta\|,
   \qquad
   \big\|\hat R_k(T)|\hat V_A(\zeta)\rangle\big\| \le \sqrt{\frac{2}{d^2 - 1}}\,\|T\|_{\mathrm{op}}\|\zeta\|,
   \qquad
   \|\hat Q_k(T)\|_{\mathrm{op}} \le \frac{4}{\sqrt{d^2 - 1}}\|T\|_{\mathrm{op}}.
   $$
4. *Off-diagonal and adjoint contraction:*
   $$
   \|\mathcal A_m(\hat R_k(T))\|_{\mathrm{op}} \le \frac{\|T\|_{\mathrm{op}}}{d^2 - 1}\;\;(m \ne k),
   \qquad
   \|\mathcal A_m(\hat R_k(T)^\dagger)\|_{\mathrm{op}} \le \frac{\|T\|_{\mathrm{op}}}{\sqrt{d^2 - 1}}\;\;(\forall\,m, k),
   \qquad
   \|\mathcal A_m(\hat Q_k(T))\|_{\mathrm{op}},\; \|\mathcal A_m(\hat Q_k(T)^\dagger)\|_{\mathrm{op}} \le \frac{2\|T\|_{\mathrm{op}}}{\sqrt{d^2 - 1}}\;\;(\forall\,m, k).
   $$

*Proof.*
(1) Immediate from $\langle\Phi^+|P_{\mathrm{adj}} = 0$ and the definitions of $I - \mathcal P_X$.
(2) $\langle\hat V_A(\zeta)|\hat R_k(T)|\hat S_k(\xi)\rangle = \frac{1}{2\sqrt d}\cdot 2\sqrt d\sum_f \langle\zeta|T S_{0,k}(f)^\dagger S_{0,k}(f)|\xi\rangle = \langle\zeta|T|\xi\rangle$. Writing $P_{\mathrm{adj}} = I - \Pi_{\Phi^+}$, the $\Pi_{\Phi^+}$ part of $\mathcal P_{B_{k,O}}\hat R_k(T)$ is proportional to $I_{A_O}$ and annihilated by $I - \mathcal P_{A_O}$, leaving
$$
\hat Q_k(T) \;=\; (I - \mathcal P_{A_O})\!\left[\frac{2}{\sqrt{d(d^2 - 1)}}\sum_{a, f=0}^{d-1} |f\rangle\langle a|_{A_O} \otimes \big((\langle f|_{B_{k,O}} T)\otimes I_{B_{k,O}}\big)\langle a|_{B_{k,I}}\right].
$$
Direct contraction gives $\mathcal A_k(\hat Q_k(T)) = \frac{1}{d^2} T$, and on any $|u\rangle = \sum_a |a\rangle_{A_O}|a\rangle_{B_{k,I}}|v_a\rangle$ (the orthogonal complement of $\{a = b_{k,i}\}$ is annihilated), $\frac{4}{d(d^2-1)}\sum_f \|\langle f|_{B_{k,O}} T(\sum_a |v_a\rangle)\|^2 = \frac{4}{d(d^2-1)}\|T(\sum_a |v_a\rangle)\|^2 \le \frac{4}{d^2-1}\|T\|_{\mathrm{op}}^2 \sum_a \|v_a\|^2$; multiplying by $\|I - \mathcal P_{A_O}\|_{\mathrm{op}\to\mathrm{op}} \le 2$ gives $\|\hat Q_k(T)\|_{\mathrm{op}} \le \frac{4}{\sqrt{d^2-1}}\|T\|_{\mathrm{op}}$.
(3) $\hat R_k(T)\hat R_k(T)^\dagger = 4d\sum_f |f\rangle\langle f|_{A_O}\otimes T(S_{0,k}(f)^\dagger S_{0,k}(f))T^\dagger = 4 I_{A_O}\otimes T T^\dagger$, so $\|\hat R_k(T)\|_{\mathrm{op}} = 2\|T\|_{\mathrm{op}}$. Likewise $\|\hat R_k(T)^\dagger|\hat V_A(\zeta)\rangle\|^2 = 2\sum_f \|S_{0,k}(f)T^\dagger\zeta\|^2 = 2\|T^\dagger\zeta\|^2$, and $\|\hat R_k(T)|\hat V_A(\zeta)\rangle\|^2 = \frac{2}{d^2-1}\sum_{f,f'}\|T\langle P_{\mathrm{adj}}|f', f\rangle|_{B_k}\zeta\|^2 \le \frac{2}{d^2-1}\|T\|_{\mathrm{op}}^2\|P_{\mathrm{adj}}^{B_k}\zeta\|^2$.
(4) For $m \ne k$, $\mathcal A_m(\hat R_k(T)) = T\sum_f S_{0,k}(f)^\dagger S_{0,m}(f) = 2 T \langle\hat S_k|\hat S_m\rangle_0$ has norm $\le \frac{\|T\|_{\mathrm{op}}}{d^2-1}$. For every $m, k$:
$$
\big|\langle\zeta|\mathcal A_m(\hat R_k(T)^\dagger)|\xi\rangle\big|
\;=\; \big|\langle\hat R_k(T)\hat V_A(\zeta)|\hat S_m(\xi)\rangle_0\big|
\;\le\; \big\|\hat R_k(T)|\hat V_A(\zeta)\rangle\big\|\cdot\frac{\|\xi\|}{\sqrt 2}
\;\le\; \frac{\|T\|_{\mathrm{op}}}{\sqrt{d^2 - 1}}\,\|\zeta\|\|\xi\|.
$$
Finally, $|\langle\hat V_A(\zeta)|\hat Q_k|\hat S_m(\xi)\rangle| \le \frac{1}{2}\|\hat Q_k(T)\|_{\mathrm{op}}\|\zeta\|\|\xi\| \le \frac{2}{\sqrt{d^2-1}}\|T\|_{\mathrm{op}}\|\zeta\|\|\xi\|$ (and likewise for $\hat Q_k^\dagger$). $\square$

**Tagged causal real Banach space.** Fix $t \in \{0, 1, \dots, K_1\}$ (1-indexed slots $1, \dots, K_1$). Define allowed tags:
$$
\mathrm{tags}(m) \;:=\; \begin{cases} \{0,\, t+1,\, \dots,\, K_1\} & \text{if } m \le t, \\ \{m,\, m+1,\, \dots,\, K_1\} & \text{if } m > t, \end{cases}
$$
where tag $s = 0$ denotes operators acting as **literal identity** $I_{B_r}$ on all $r > t$ (and obeying $\operatorname{Tr}_{A_O} = 0$ once mapped to $H$), and tag $s \in \{t+1, \dots, K_1\}$ denotes operators acting as **literal identity** $I_{B_r}$ on all $r > s$ with $\operatorname{Tr}_{B_{s,O}} = 0$ (for $m < s$, both $T_{m,s}$ and $\hat R_m(T_{m,s})$ obey $\operatorname{Tr}_{B_{s,O}} = 0$; for $m = s$, $\hat R_{m,\mathrm{both}}(T_{m,m})$ enforces $\operatorname{Tr}_{B_{m,O}} = 0$). View the finite-dimensional tagged space $\mathcal X_t := \bigoplus_{m=1}^{K_1}\bigoplus_{s \in \mathrm{tags}(m)} \mathcal X_{m,s}$ as a **real** Banach space (since Hermitian symmetrization $H_{m,s} + H_{m,s}^\dagger$ below is **$\mathbb R$-linear**, not $\mathbb C$-linear!) equipped with the norm
$$
\|T\|_{\mathrm{causal}} \;:=\; \max_{m \in [K_1]} \sum_{s \in \mathrm{tags}(m)} \|T_{m,s}\|_{\mathrm{op}}.
$$
Define the $\mathbb R$-linear map $\mathcal R_{\mathrm{causal}}^{(t)}(T) := \sum_{s \in \{0, t+1, \dots, K_1\}} H_s(T)$, where each $(m, s)$ deposits $H_{m,s} + H_{m,s}^\dagger$ into tag $s$, with $H_{m,s} := \hat R_{m,\mathrm{both}}(T_{m,m})$ if $m > t$ and $s = m$, and $H_{m,s} := \hat R_m(T_{m,s})$ otherwise. By the causal hierarchy (2.2), every $H_s(T)$ is Hermitian and satisfies $\operatorname{Tr}[H_s(T)\hat W^{(t)}] = 0$ identically.

For each $k \in [K_1]$ and output tag $s \in \{0, t+1, \dots, K_1\}$, route $\mathcal A_k(H_s(T))$ to the **unique** valid tag $\mathrm{route}(k, s) := \max(s, k)$ if $k > t$, else $s$. This preserves every tag invariant:
- if $k \le t$ and $s = 0$, $I_{B_{>t}}$ persists;
- if $k < s$ ($s > t$), $\mathcal A_k$ does not touch $B_s$, so $\operatorname{Tr}_{B_{s,O}} = 0$ and $I_{B_{>s}}$ persist;
- if $k \ge s$ and $k > t$, $I_{B_{>k}}$ persists and tag $k$ subsequently passes through $\hat R_{k,\mathrm{both}}$, restoring $\operatorname{Tr}_{B_{k,O}} = 0$.

Set $E := \mathcal A_{\mathrm{tag}} \circ \mathcal R_{\mathrm{causal}}^{(t)} - \mathrm{Id}_{\mathcal X_t}$ (an $\mathbb R$-linear operator on $\mathcal X_t$). Because $\mathrm{route}(k, \cdot)$ partitions the incoming tags $s$ into **disjoint** buckets $s' \in \mathrm{tags}(k)$, Lemma 3.3(2),(4) gives (for $d \ge 3$, where $\frac{d^2}{d^2-1}(\frac{1}{d^2-1} + \frac{5}{\sqrt{d^2-1}}) \le 6.023 < 7$):
$$
\sum_{s' \in \mathrm{tags}(k)} \|(E(T))_{k, s'}\|_{\mathrm{op}}
\;\le\; \sum_{m=1}^{K_1}\sum_{s \in \mathrm{tags}(m)} \frac{7}{\sqrt{d^2 - 1}}\|T_{m,s}\|_{\mathrm{op}}
\;\le\; \frac{7 K_1}{\sqrt{d^2 - 1}}\|T\|_{\mathrm{causal}},
$$
so (with zero $K_1^2$ or $2^{K_1}$ branching blowup!)
$$
\|E\|_{\mathrm{causal}\to\mathrm{causal}} \;\le\; \frac{7 K_1}{\sqrt{d^2 - 1}} \;\le\; \frac{1}{2}
\qquad \Big(\text{for } K_1 \le 4 c_K d \le \frac{d}{15},\; d \ge 4\Big).
\tag{3.12}
$$
Initialize $T^{(0)} \in \mathcal X_t$ by placing $\mathcal A_m(\hat S_B^{(t)})$ (which acts as $I_{B_{>t}}$) into tag $\mathrm{route}(m, 0)$. Writing $T_m^{(j)} := \mathcal A_m(\hat L_B^{(j)})$ ($j \ne m$), direct contraction gives $T_m^{(j)\dagger} T_m^{(j')} = \frac{1}{2(d^2 - 1)} K_B^{(j, j')}$ ($j \ne j'$) and $\|T_m^{(j)\dagger} T_m^{(j)}\|_{\mathrm{op}} = \frac{1}{(d^2 - 1)(d^2 - 2)}$, whence by (3.9):
$$
\|T^{(0)}\|_{\mathrm{causal}}
\;\le\; \sqrt{\frac{K_1}{(d^2 - 1)(d^2 - 2)} + \frac{K_1^2}{(d + 1)(d^2 - 2)^2}}
\;\le\; \frac{2\sqrt{K_1}}{d^2} + \frac{2 K_1}{d^{5/2}} \qquad (d \ge 3).
\tag{3.13}
$$
By (3.12), the Neumann series $T^* := \sum_{n=0}^\infty (-E)^n T^{(0)}$ converges in the real Banach space $\mathcal X_t$ with $\|T^*\|_{\mathrm{causal}} \le 2\|T^{(0)}\|_{\mathrm{causal}} \le \frac{4\sqrt{K_1}}{d^2} + \frac{4 K_1}{d^{5/2}}$, and the **exact causal witness**
$$
M^{(t)} \;:=\; \hat S_A^{(t)} + \hat S_B^{(t)} - M_{\mathrm{corr}}^{(t)},
\qquad
M_{\mathrm{corr}}^{(t)} \;:=\; \mathcal R_{\mathrm{causal}}^{(t)}(T^*)
\tag{3.14}
$$
satisfies:
1. **Exact causality:** $\operatorname{Tr}[M^{(t)} \hat W^{(t)}] = 0$ identically for every $t \in \{0, \dots, K_1\}$ (even for adaptive branching combs whose branch probabilities depend on $B_{1,O}, \dots, B_{t,O}$).
2. **Exact vanishing of `C5b` and $(V_A, V_A)$:** $P_{V_A} M^{(t)} P_{V_S} = 0$ identically, and $P_{V_A} M^{(t)} P_{V_A} = 0$ (as $\operatorname{Tr}_{A_O}(M^{(t)}|_{p_c=0}) = 0$ and $M^{(t)}|_{p_c=1} P_{V_A} = 0$).
3. **Small operator norm of $M_{\mathrm{corr}}^{(t)}$:** For $d \ge 4$ and $K_1 \le 4 c_K d \le d/15$,
   $$
   \|M_{\mathrm{corr}}^{(t)}\|_{\mathrm{op}}
   \;\le\; 2\sum_{m, s} \frac{d^2}{d^2 - 1}\!\left(2 + \frac{4}{\sqrt{d^2 - 1}}\right)\|T^*_{m,s}\|_{\mathrm{op}}
   \;\le\; 12 K_1 \|T^*\|_{\mathrm{causal}}
   \;\le\; 48\!\left(\frac{K_1^{3/2}}{d^2} + \frac{K_1^2}{d^{5/2}}\right)
   \;\le\; \frac{1.04}{\sqrt{d}}
   \;\le\; \frac{1}{8}
   \tag{3.15}
   $$
   where the final inequality $\frac{1.0396}{\sqrt{d}} \le \frac{1}{8}$ holds for all **$d \ge 70$** (in particular for all $d \ge d_0$).
4. **Controlled $V_A$-variance of $M_{\mathrm{corr}}^{(t)}$:** By Lemma 3.3(3), for every unit $|\zeta\rangle$ and $d \ge 4$,
   $$
   \big\|M_{\mathrm{corr}}^{(t)}|\hat V_A(\zeta)\rangle\big\|
   \;\le\; \sum_{m, s}\frac{d^2}{d^2 - 1}\!\left(\sqrt{2} + \frac{\sqrt{2} + 8}{\sqrt{d^2 - 1}}\right)\|T^*_{m,s}\|_{\mathrm{op}}
   \;\le\; 6 K_1 \|T^*\|_{\mathrm{causal}}
   \;\le\; 24\,\frac{\sqrt{K_1}}{d}\!\left(\frac{K_1}{d} + \left(\frac{K_1}{d}\right)^{3/2}\right)
   \;=\; O\!\left(\frac{\sqrt{K_1}}{d}\right).
   \tag{3.16}
   $$

*(Numerical transparency note: In [`checks/verify_milestone2.py`](../checks/verify_milestone2.py), undamped Neumann iteration already converges for $(d = 3, K_1 = 2)$ and $(d = 4, K_1 = 2)$ to residual $< 10^{-14}$; for $(d = 2, K_1 = 3)$ — which lies outside the proved contraction regime $K_1 \le d/15, d \ge 4$ — undamped Neumann diverges while **damped Richardson iteration** $T^{(n+1)} = (1 - \eta) T^{(n)} + \eta(T^{(0)} - E(T^{(n)}))$ with **$\eta = 0.55$** converges to $(I + E)T^* = T^{(0)}$ with residual $< 10^{-13}$.)*

#### Step 6: Closing the Proof

For each $\mathbf s \in \mathrm{good}_0$, start from $0 = \sum_{t=0}^{K_1} \operatorname{Tr}[M^{(t)} \hat W_{\mathbf s}^{(t)}]$, decompose every unnormalized eigenvector $|w\rangle = |w_A\rangle + |w_S\rangle + |w_\perp\rangle$ of $\hat W_{\mathbf s}^{(t)}$ ($|w_A\rangle = |\hat V_A(\zeta)\rangle$, $|w_S\rangle = \sum_{k=1}^{K_1}|\hat S_k(\xi_k)\rangle$), and rearrange to
$$
\sum_{t=0}^{K_1}\operatorname{Tr}\big[M^{(t)}\hat W_{\mathbf s, VV}^{(t)}\big]
\;\le\; \sum_{t=0}^{K_1}\Big(\big|\operatorname{Tr}\big[M^{(t)}(\hat W_{\mathbf s, V\perp}^{(t)} + \hat W_{\mathbf s, \perp V}^{(t)})\big]\big| + \big|\operatorname{Tr}\big[M^{(t)}\hat W_{\mathbf s, \perp\perp}^{(t)}\big]\big|\Big).
$$
Bound each block as follows:

| Block | Exact / Bound (per $\mathbf s \in \mathrm{good}_0$, summed over $t$) | Justification |
| :--- | :--- | :--- |
| $(V_A, V_A)$ | **$0$** | $\operatorname{Tr}_{A_O} = 0$ on $p_c = 0$; $\hat L_A^{(j)} P_{V_A} = 0$ on $p_c = 1$. |
| $(V_A, V_S)$ (`C5a` + `C5b` + same-slot) | **$0$** | Exact Neumann cancellation $P_{V_A} M^{(t)} P_{V_S} = 0$ (Step 5). |
| $(V_S, V_S)$ (**Signal + `C4`**) | **$\ge \frac{1}{2}\sum_{k=1}^{K_1}\vert e_k^{\mathrm{obl}}\vert^2$** | Split $\hat L_o^{(j)} = (\hat L_o^{(j)})_+ - (\hat L_o^{(j)})_-$ with $(\hat L_o^{(j)})_+ \succeq 0$ and $(\hat L_o^{(j)})_- \preceq \frac{2}{d^2 - 2} I$ by (3.8). Put $\vert w_{S,-j}\rangle := \vert w_S\rangle - \vert\hat S_j(\xi_j)\rangle$; dropping $\langle w_{S,-j}\vert(\hat L_o^{(j)})_+\vert w_{S,-j}\rangle \ge 0$ yields $\langle w_S\vert\hat L_o^{(j)}\vert w_S\rangle \ge \Vert\xi_j\Vert^2 + 2\operatorname{Re}\langle\hat S_j(\xi_j)\vert\hat L_o^{(j)}\vert w_{S,-j}\rangle - \frac{2}{d^2-2}\Vert w_{S,-j}\Vert^2$. Since $\langle\hat S_j(\xi_j)\vert\hat L_o^{(j)}\vert\hat S_k(\xi_k)\rangle = 2\langle\hat S_j(\xi_j)\vert\hat S_k(\xi_k)\rangle_o$ has norm $\le \frac{1}{d^2-1}\Vert\xi_j\Vert\Vert\xi_k\Vert$ ($k \ne j$) and $\Vert w_{S,-j}\Vert^2 \le \frac{3}{2}\sum_k \Vert\xi_k\Vert^2$ by (3.4), summing over $j$ gives $\ge (1 - \frac{2(K_1-1)}{d^2-1} - \frac{3 K_1}{d^2-2})\sum_k \Vert\xi_k\Vert^2 \ge (1 - \frac{5 K_1}{d^2-2})\sum_k \Vert\xi_k\Vert^2$; subtracting $\Vert M_{\mathrm{corr}}^{(t)}\Vert_{\mathrm{op}}\Vert w_S\Vert^2 \le \frac{1}{8}\cdot 2\sum_k \Vert\xi_k\Vert^2 = \frac{1}{4}\sum_k \Vert\xi_k\Vert^2$ by (3.4) and (3.15) leaves $\ge \frac{1}{2}\sum_k \Vert\xi_k\Vert^2$ ($d \ge d_0$). |
| $(V_A, \perp)$ (**`C2` + `C3` + $M_{\mathrm{corr}}$**) | $\le O\!\big(\frac{\sqrt{K}}{d} + \frac{K}{d^{3/2}}\big)\sqrt{\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}]}$ | Cauchy–Schwarz using (3.10), (3.16), $\hat L_A^{(j)} P_{V_A} = 0$, and $\sum_t \operatorname{Tr}[P_{V_A}\hat W_{\mathbf s}^{(t)}] \le 1$. |
| $(V_S, \perp)$ (**`C10`**) | $\le O\!\big(\sqrt{\sum_k \vert e_k^{\mathrm{obl}}\vert^2}\sqrt{\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}]}\big) + O\big(\sqrt{K}\,\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}]\big)$ | Detailed in the 3-line calculation immediately below. |
| $(\perp, \perp)$ (**`C12`**) | $\le (8K + 1)\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}]$ | $\Vert M^{(t)}\Vert_{\mathrm{op}} \le 2 K_1 + \frac{1}{8} \le 8K + 1$. |

*Complete `C10` verification for $(V_S, \perp)$:*
- *For $\hat S_A^{(t)}$:* Whenever $t < j < k$, $\hat L_A^{(j)}$ acts as $I_{B_{>j}}$ while $\hat L_A^{(k)}$ acts as $I_{B_{>k}}$ with $\operatorname{Tr}_{B_{k,O}}(\hat L_A^{(k)}) = 0$, so (2.2) yields $\operatorname{Tr}[\hat L_A^{(j)}\hat L_A^{(k)}\hat W_{\mathbf s}^{(t)}] = 0$. Hence $\operatorname{Tr}[(\hat S_A^{(t)})^2 \hat W_{\mathbf s}^{(t)}] = \sum_{j > t}\operatorname{Tr}[(\hat L_A^{(j)})^2 \hat W_{\mathbf s}^{(t)}]$. Using $\hat L_A^{(j)} P_{V_A} = 0$ and Cauchy–Schwarz, $\langle w|(\hat L_A^{(j)})^2|w\rangle \le 4\|\hat L_A^{(j)}|\hat S_j(\xi_j)\rangle\|^2 + 4\|\hat L_A^{(j)}|w_{S,-j}\rangle\|^2 + 8\|w_\perp\|^2$. For every $k \ne j$, tracing out $(B_k, A_O, F)$ gives $\operatorname{Tr}_{B_k, A_O, F}(|\hat s_{1,k}(\xi_k)\rangle\langle\hat s_{1,k}(\xi_k)|) = \frac{1}{d^2 - 1} P_{\mathrm{adj}}^{P_T A_I}\otimes |\xi_k\rangle\langle\xi_k|_{B_{-k}}$, and using $\operatorname{Tr}_{P_T A_I}\big[\big(P_{\mathrm{adj}}^{P_T A_I}(\Pi_{\Phi^+}^{P_T B_{j,I}}\otimes(\Pi_{\Phi^+}^{A_I B_{j,O}} - \frac{I}{d^2}))P_{\mathrm{adj}}^{P_T A_I}\big)^2\big] \preceq \operatorname{Tr}_{P_T A_I}\big[\Pi_{\Phi^+}^{P_T B_{j,I}}\otimes(\Pi_{\Phi^+}^{A_I B_{j,O}} - \frac{I}{d^2})^2\big] = \frac{d^2 - 1}{d^4} I_{B_j}$ gives
  $$
  \big\langle\hat S_k(\xi_k)\big|(\hat L_A^{(j)})^2\big|\hat S_k(\xi_k)\big\rangle
  \;\le\; \frac{1}{2}\cdot\frac{1}{d^2 - 1}\cdot\frac{4 d^8}{(d^2 - 1)^4}\cdot\frac{d^2 - 1}{d^4}\,\|\xi_k\|^2
  \;=\; \frac{2 d^4}{(d^2 - 1)^4}\,\|\xi_k\|^2
  \;=\; O(d^{-4})\,\|\xi_k\|^2.
  $$
  By Cauchy–Schwarz over $k \ne j$ and summing over $j > t$, $\sum_{j > t}\|\hat L_A^{(j)}|w_{S,-j}\rangle\|^2 \le \frac{2 K_1^2 d^4}{(d^2 - 1)^4}\sum_k \|\xi_k\|^2 = O(d^{-2})\sum_k \|\xi_k\|^2$. Thus $\operatorname{Tr}[(\hat S_A^{(t)})^2 \hat W_{\mathbf s}^{(t)}] = O\big(\sum_k |e_k^{\mathrm{obl},(t)}|^2 + K_1\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}^{(t)}]\big)$, and Cauchy–Schwarz against $\hat W_{\mathbf s,\perp\perp}^{(t)}$ yields $|\operatorname{Tr}[\hat S_A^{(t)} \hat W_{\mathbf s, V\perp}^{(t)}]| = O\big(\sqrt{\sum_k |e_k^{\mathrm{obl},(t)}|^2 \operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}^{(t)}]} + \sqrt{K_1}\operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}^{(t)}]\big)$ (noting $|\operatorname{Tr}[\hat S_A^{(t)}\hat W_{\mathbf s, \perp\perp}^{(t)}]| \le 2 K_1 \operatorname{Tr}[\hat W_{\mathbf s,\perp\perp}^{(t)}]$ is already in `C12`).
- *For $\hat S_B^{(t)}$:* $\big\|\sum_{j=1}^t \hat L_B^{(j)}|\hat S_j(\xi_j)\rangle\big\|^2 = 2\big\|\sum_{j=1}^t |00, \hat s_{0,j}(\xi_j)\rangle\big\|^2 \le 4\sum_j \|\xi_j\|^2$ by (3.4). For each $k \in [K_1]$, tracing out $B_k$ puts $\frac{1}{d^2-1} P_{\mathrm{adj}}^{A_O F_T}$ on $(A_O, F_T)$, and by (3.10) $\big\|\sum_{j \le t, j \ne k} \hat L_B^{(j)}|\hat S_k(\xi_k)\rangle\big\|^2 = O(\frac{K_1}{d^2} + \frac{K_1^2}{d^3})\|\xi_k\|^2$; Cauchy–Schwarz over $k \in [K_1]$ gives $O(\frac{K_1^2}{d^2} + \frac{K_1^3}{d^3})\sum_k \|\xi_k\|^2 = O(1)\sum_k \|\xi_k\|^2$ (since $K_1 = O(d)$).
- *For $M_{\mathrm{corr}}^{(t)}$:* $\|M_{\mathrm{corr}}^{(t)}\|_{\mathrm{op}} \le 1/8$ by (3.15).

Taking $\mathbb E_{\mathbf s}[\mathbf 1_{\mathrm{good}_0}\,\cdot\,]$, applying $L^2$ Cauchy–Schwarz with Lemma 3.2 ($\mathbb E[\mathbf 1_{\mathrm{good}_0}\operatorname{Tr}\hat W_{\mathbf s,\perp\perp}] \le 4\varepsilon$), and absorbing $C'\sqrt{E_1 \varepsilon} \le \frac{1}{4} E_1 + C'^2\varepsilon$ gives
$$
\frac{1}{4} E_1 \;\le\; O\!\left(\frac{\sqrt{K\varepsilon}}{d} + \frac{K\sqrt{\varepsilon}}{d^{3/2}} + K\varepsilon\right).
$$
Inserting (3.6) ($E_1 \ge \frac{K}{9N} - C_6 K\varepsilon$) and dividing by $K = \lfloor c_K d \rfloor = \Theta(d)$ yields
$$
\frac{1}{N} \;\le\; C_*\!\left(\frac{\sqrt{\varepsilon}}{d^{3/2}} + \varepsilon\right)
\qquad\Longrightarrow\qquad
N \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; \frac{d^{3/2}}{\sqrt{\varepsilon}}\right). \qquad \square
$$

---

<a id="4-unrestricted-qccmn-lower-bound"></a>
## 4. Unrestricted Adaptive $\mathrm{QC\text{-}CC}(M, N)$ Lower Bound and $Q_\varepsilon(\mathcal S_d)$ (**ASB-28**)

`ASB-17` Theorem 4 (`05` §6) stalled at $MN = \Omega(d/\sqrt{\varepsilon})$ ($Q_\varepsilon(\mathcal S_d) = \Omega(\sqrt{d}\,\varepsilon^{-1/4})$) at $K = 1$ for two independent reasons: (i) bounding the bypass variance $\operatorname{Tr}[\bar L_B^2 P_{V_0}\hat W_B P_{V_0}]$ by $O(d^{-2})$ missed the **causal marginal dominance** $\hat Z_0 \preceq \frac{I_{A_O}}{d}\otimes \hat Z'_B$, which drops it by a full factor of $d^2$ to **$O(d^{-4})$**; and (ii) a nonzero cross term $\langle V_A(\Phi_B)|\bar L_o|S_d\rangle = 1/\sqrt{d}$ forced the use of $M_{\mathrm{test}}$ and Cauchy–Schwarz Bernstein (injecting $O(\sqrt{\varepsilon}/d)$). Here we resolve both simultaneously with an exact 3-term closed-form causal witness $M_B(d)$ over $\mathbb Q(d)$ that annihilates the entire $(d^4 + 2d^2 + 1)$-dimensional support subspace $V_d$ except $|S_{\mathrm{adj}}\rangle\langle S_{\mathrm{adj}}|$.

<a id="theorem-b"></a>
**Theorem B (`ASB-28`: Unrestricted Adaptive $\mathrm{QC\text{-}CC}(M, N)$ Lower Bound).**
*There exist universal constants $C, c > 0$ such that for **every** integer $d \ge 2$, **every** $\varepsilon \in (0, 1/2)$, and **every** two-sided adaptive simulator $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ satisfying $\mathrm{TD}\big(J_{\mathrm{state}}(\mathcal Q[A_x, B_y]),\, J_{\mathrm{state}}(\mathcal S_d[A_x, B_y])\big) \le \varepsilon$ over two-unitary Haar mixtures $A_x = (1-x)\mathrm{id}_d + x\mathrm{Ad}_U$, $B_y = (1-y)\mathrm{id}_d + y\mathrm{Ad}_V$ ($U, V \in \mathrm{SU}(d)$, $x, y \in [0, 1]$) for $d = 2$ and all $d \ge 16$ (even and odd uniformly; pinched 4-unitary mixtures for $3 \le d \le 15$), we have $M, N \ge 1$ and*
$$
\frac{1}{MN} \;\le\; C\!\left(\frac{\sqrt{\varepsilon}}{d^2} \;+\; \frac{\sqrt{\varepsilon}}{d\sqrt{M}} \;+\; \frac{\sqrt{\varepsilon}}{d\sqrt{N}} \;+\; \varepsilon\right).
\tag{4.1}
$$
*In particular, for all $d \ge 2$ and all $\varepsilon \in (0, 1/2)$:*
1. *For $M, N \ge d^2$: $M \cdot N \;\ge\; c\,\min\!\left(\dfrac{1}{\varepsilon},\; \dfrac{d^2}{\sqrt{\varepsilon}}\right)$.*
2. *In general: $M \cdot N \;\ge\; c\,\min\!\left(\dfrac{1}{\varepsilon},\; \dfrac{d\sqrt{\min(M, N)}}{\sqrt{\varepsilon}},\; \dfrac{d^2}{\sqrt{\varepsilon}}\right)$.*
3. *Total query complexity (including adaptive outcome-dependent splits $m_h + n_h \le q$):*
   $$
   Q_\varepsilon(\mathcal S_d) \;\ge\; c\,\min\!\left(\frac{1}{\sqrt{\varepsilon}},\;\; d\,\varepsilon^{-1/4}\right).
   \tag{4.2}
   $$

<a id="corollary-b-1"></a>
**Corollary B.1 (`ASB-28`: General Real Dilution Lower Bound $\delta_{\mathrm{full}}(\lambda, \mu)$).**
*For real $\lambda, \mu \in [0, 1]$, let $\delta_{\mathrm{full}}(\lambda, \mu) := \inf_{\mathcal Q \in \mathrm{QC\text{-}CC}(1, 1)} \sup_{A, B} \mathrm{TD}\big(J_{\mathrm{state}}(\mathcal Q[A, B]),\, J_{\mathrm{state}}(R_{\lambda,\mu}[A, B])\big)$ be the single-probe full-control simulation error of the diluted switch $R_{\lambda,\mu}[A, B] := \mathcal S_d[(1-\lambda)\mathrm{id}_d + \lambda A,\; (1-\mu)\mathrm{id}_d + \mu B]$. Then there exist universal constants $C, c > 0$ such that for every $d \ge 2$ and every $\lambda, \mu \in [0, 1]$ with $\varepsilon := \delta_{\mathrm{full}}(\lambda, \mu) < 1/2$,*
$$
\lambda\mu \;\le\; C\!\left(\frac{\sqrt{\varepsilon}}{d^2} + \frac{\sqrt{\lambda\varepsilon}}{d} + \frac{\sqrt{\mu\varepsilon}}{d} + \varepsilon\right).
$$
*In particular, $\delta_{\mathrm{full}}(\lambda, \mu) \ge c\,d^4 \lambda^2 \mu^2$ for all $\lambda, \mu \in [0, d^{-2}]$ (and $\delta_{\mathrm{full}}(1, \mu) \ge c\,d^2 \mu^2$ for $\mu \in [0, d^{-2}]$, matching `05` Prop. 7.1).*

---

### Complete Self-Contained Proof of Theorem B and Corollary B.1

#### Step 1: Small Dimensions, $(1, 1)$ Slice, and Block-Orthogonal Geometry of $V_d$

- **Small dimensions $2 \le d \le 15$:** Apply the lossless $X$-basis controlled-$Z$ twirl (2.3) to obtain $\mathcal Q_+$ simulating $\mathcal S_+$ to error $\le \varepsilon$ with zero factor-of-$2$ loss. For $\varepsilon \in [1/3, 1/2)$, the 4-Pauli check (2.4) yields $M, N \ge 1$, hence $MN \ge 1 \ge \frac{1}{\sqrt{3}}\varepsilon^{-1/2}$. For $\varepsilon < 1/3$ (so the odd-$d$ block-replication inflation $\frac{d}{2\lfloor d/2\rfloor}\varepsilon \le \frac{3}{2}\varepsilon < 1/2$), [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) Theorem 1 (`ASB-14`) yields $MN \ge c_1 \varepsilon^{-1/2}$. Thus for all $2 \le d \le 15$ and all $\varepsilon \in (0, 1/2)$, $\frac{1}{MN} \le C_1\sqrt{\varepsilon} \le 15^2 C_1 \frac{\sqrt{\varepsilon}}{d^2}$.

Assume henceforth $d \ge 16$ (the witness $M_B(d)$ itself exists for **all** $d \ge 3$). Since $\varepsilon < 1/2 < 1 - d^{-2}$, averaging over Haar $U$ (resp. $V$) forces $M, N \ge 1$. Form the averaged $(1, 1)$-slot comb $\bar{\mathcal Q}_{1,1} := \frac{1}{MN}\sum_{i=1}^M \sum_{j=1}^N \mathcal Q_{\{i\},\{j\}}$ (inserting $\mathrm{id}_d$ into all remaining slots), with unit-normalized Choi operator $\hat W = \hat W_A + \hat W_B$ ($\operatorname{Tr}[\hat W] = 1$, $\hat W := W / (2 d^3)$), where $\hat W_A \succeq 0$ has causal order $A \prec B$ ($\operatorname{Tr}_{F_C F_T}\hat W_A = \frac{I_{B_O}}{d}\otimes \hat W'_A$) and $\hat W_B \succeq 0$ has causal order $B \prec A$ ($\operatorname{Tr}_{F_C F_T}\hat W_B = \frac{I_{A_O}}{d}\otimes \hat W'_B$). Let $\sigma_{1,1}(U, V) := J_{\mathrm{state}}(\bar{\mathcal Q}_{1,1}[\mathrm{Ad}_U, \mathrm{Ad}_V]) = d^2 L(U, V)\hat W L(U, V)^\dagger$.

Recall the four-path support subspace $V_d = V_0 \oplus V_A^{\mathrm{adj}} \oplus V_B^{\mathrm{adj}} \oplus \mathbb C|S_{\mathrm{adj}}\rangle \subset \{p_c = f_c\} \subset \mathbb C^{4 d^6}$ ($\dim V_d = d^4 + 2d^2 + 1$; identical to `05` §6), parametrized with unit-normalized adjoint-projected blocks ($d_a := d^2 - 1$):
- $V_0 := \{|\Phi^+_{P_C F_C}\rangle|\Phi^+_{P_T F_T}\rangle|\zeta\rangle_{AB}\}$. Under the diagonal $\mathrm{SU}(d)$ action $U_{P_T}\otimes U^*_{A_I}\otimes U_{A_O}\otimes U^*_{B_I}\otimes U_{B_O}\otimes U^*_{F_T}$, its 2-dimensional invariant subspace is spanned by orthonormal $|u_{\tau_1}\rangle$ ($\tau_1 = |\Phi^+_A\Phi^+_B\rangle$) and $|u_{\tau_2'}\rangle$ ($\tau_2' = \frac{|\tau_2\rangle - d^{-1}|\tau_1\rangle}{\sqrt{1 - d^{-2}}}$, $|\tau_2\rangle := \frac{1}{d}\sum_{x,y}|x,y,y,x\rangle_{A_I A_O B_I B_O}$).
- $V_A^{\mathrm{adj}} := \{|\Phi^+_{P_C F_C}\rangle|v_A^{\mathrm{adj}}\rangle_{P_T A F_T}|\beta\rangle_B\}$, where $|v_A^{\mathrm{adj}}\rangle := \frac{1}{\sqrt{d_a}} P_{\mathrm{adj}}^A |I\rangle\rangle_{P_T A_I}|I\rangle\rangle_{A_O F_T}$ ($\|v_A^{\mathrm{adj}}\| = 1$). Its 1-dimensional $\mathrm{SU}(d)$-invariant line is spanned by $|u_{A\Phi}\rangle$ ($\beta = \Phi^+_B$).
- $V_B^{\mathrm{adj}} := \{|\Phi^+_{P_C F_C}\rangle|v_B^{\mathrm{adj}}\rangle_{P_T B F_T}|\alpha\rangle_A\}$, symmetrically, with 1-dimensional $\mathrm{SU}(d)$-invariant line $|u_{B\Phi}\rangle$ ($\alpha = \Phi^+_A$).
- $|S_{\mathrm{adj}}\rangle := |00\rangle_{P_C F_C}|s_0\rangle + |11\rangle_{P_C F_C}|s_1\rangle$, where $|s_0\rangle := \sqrt{\frac{d}{2 d_a^2}} P_{\mathrm{adj}}^A P_{\mathrm{adj}}^B \sum_{p,m,t}|p,p,m,m,t,t\rangle$ and $|s_1\rangle := \sqrt{\frac{d}{2 d_a^2}} P_{\mathrm{adj}}^A P_{\mathrm{adj}}^B \sum_{p,m,t}|p,m,t,p,m,t\rangle$ ($\|s_0\|^2 = \|s_1\|^2 = \frac{1}{2}$, $\langle s_0|s_1\rangle = -\frac{1}{2 d_a}$).

**Exact block-orthogonal geometry of $V_d$:**
- $(V_0 \oplus \mathbb C|S_{\mathrm{adj}}\rangle) \perp (V_A^{\mathrm{adj}} \oplus V_B^{\mathrm{adj}})$ identically (since $P_{\mathrm{adj}}^A|\Phi^+_A\rangle = P_{\mathrm{adj}}^B|\Phi^+_B\rangle = 0$);
- $P_{V_0}|S_{\mathrm{adj}}\rangle = \frac{1}{\sqrt{d_a}}\,|u_{\tau_2'}\rangle$ (with $\langle u_{\tau_1}|S_{\mathrm{adj}}\rangle = 0$);
- $\|P_{V_A^{\mathrm{adj}}} P_{V_B^{\mathrm{adj}}}\|_{\mathrm{op}} = \frac{1}{d_a}$ (so the block Gram operator has spectrum inside $[1 - d_a^{-1/2}, 1 + d_a^{-1/2}]$, strictly positive for all $d \ge 2$).

Thus every $|w\rangle \in \mathbb C^{4 d^6}$ admits a unique direct-sum decomposition
$$
|w\rangle \;=\; |w_0\rangle + |w_A\rangle + |w_B\rangle + \alpha|S_{\mathrm{adj}}\rangle + |w_\perp\rangle,
\qquad
|w_0\rangle \;=\; P_{V_0}|w\rangle - \frac{\alpha}{\sqrt{d_a}}|u_{\tau_2'}\rangle,
\tag{4.3a}
$$
where $|w_\perp\rangle := P_{V_d^\perp}|w\rangle$, and we denote by $Q_A, Q_B$ the **oblique** projections $|w\rangle \mapsto |w_A\rangle \in V_A^{\mathrm{adj}}$ and $|w\rangle \mapsto |w_B\rangle \in V_B^{\mathrm{adj}}$ along $V_d$ (vanishing on $V_d^\perp$). *(In terms of orthogonal projections, inverting $I - P_{V_A^{\mathrm{adj}}} P_{V_B^{\mathrm{adj}}}$ gives $\|w_A\|^2 \le \frac{2}{(1 - 1/d_a)^2}\big(\|P_{V_A^{\mathrm{adj}}}|w\rangle\|^2 + \frac{1}{d_a^2}\|P_{V_B^{\mathrm{adj}}}|w\rangle\|^2\big)$; the constant $\frac{2}{(1 - 1/d_a)^2}$ equals $4.5$ at $d = 2$ and $\frac{128}{49} \approx 2.612 < 3$ for all **$d \ge 3$**:*
$$
\|w_A\|^2 \;\le\; 3\|P_{V_A^{\mathrm{adj}}}|w\rangle\|^2 + \frac{3}{d_a^2}\|P_{V_B^{\mathrm{adj}}}|w\rangle\|^2,
\qquad
\|w_B\|^2 \;\le\; 3\|P_{V_B^{\mathrm{adj}}}|w\rangle\|^2 + \frac{3}{d_a^2}\|P_{V_A^{\mathrm{adj}}}|w\rangle\|^2 \qquad (d \ge 3).
\tag{4.3b}
$$
*In Step 2 below we bound the oblique weights $\operatorname{Tr}[Q_A^\dagger Q_A \hat W]$ and $\operatorname{Tr}[Q_B^\dagger Q_B \hat W]$ directly, without passing through orthogonal projections.)*

#### Step 2: Leakage, Signal Lower Bound, and Oblique Single-Slot Weights (All $\varepsilon \in (0, 1/2)$)

1. **Leakage (`05` Theorem 4 Step 1, Eq. (12) — valid for all $d \ge 16$ and all $\varepsilon \in (0, 1/2)$):**
   Because `05` Step 1 uses pure Haar $U, V$ with zero parity assumption and requires only $M, N \ge 1$,
   $$
   \operatorname{Tr}[\hat W_{\perp\perp}] \;=\; \frac{1}{2 d^3}\operatorname{Tr}[W_{\perp\perp}] \;\le\; \frac{e^2}{d^2 \gamma_0(d)}\,\varepsilon \;\le\; C_{\mathrm{leak}}\,\varepsilon
   $$
   (where $d^2\gamma_0(d) \ge 0.01185$ for all $d \ge 16$).
2. **Pure-Haar signal lower and upper bounds:**
   Consider the anti-control projector $\Pi_{\Phi^-}^{P_C F_C}\otimes I_{P_T F_T}$ ($0 \preceq \Pi_{\Phi^-} \preceq I$). It annihilates $V_0, V_A^{\mathrm{adj}}, V_B^{\mathrm{adj}}$ and $\mathcal S_d[\mathrm{id}, \mathrm{id}], \mathcal S_d[\mathrm{Ad}_U, \mathrm{id}], \mathcal S_d[\mathrm{id}, \mathrm{Ad}_V]$ identically, while $\mathbb E_{U,V}\operatorname{Tr}[\Pi_{\Phi^-}|\psi_{UV}\rangle\langle\psi_{UV}|] = \frac{1}{2}(1 - d^{-2})$. Applying `05` Lemma 5.1 (nonnegative bivariate Bernstein, $k = 12$) to $p(x, y) := \mathbb E_{U,V}\operatorname{Tr}[\Pi_{\Phi^-} J_{\mathrm{state}}(\mathcal Q[A_x, B_y])]$ gives $\mathbb E_{U,V}\operatorname{Tr}[\Pi_{\Phi^-}\sigma_{1,1}] \ge \frac{c_1}{MN} - C_1\varepsilon$. Writing $\hat W_A = \sum_i |w_{A,i}^{\mathrm{tot}}\rangle\langle w_{A,i}^{\mathrm{tot}}|$, $\hat W_B = \sum_i |w_{B,i}^{\mathrm{tot}}\rangle\langle w_{B,i}^{\mathrm{tot}}|$, $e_A := \sum_i |\alpha_{A,i}|^2$, and $e_B := \sum_i |\alpha_{B,i}|^2$, since $\Pi_{\Phi^-} L(U, V)(V_0 + V_A^{\mathrm{adj}} + V_B^{\mathrm{adj}}) = 0$ and $\mathbb E_{U,V}[d^2\|\Pi_{\Phi^-} L(U, V)|S_{\mathrm{adj}}\rangle\|^2] = \|\Pi_{\Phi^-}|S_{\mathrm{adj}}\rangle\|^2 = \frac{1}{2} - \langle s_0|s_1\rangle = \frac{d^2}{2 d_a}$, Cauchy–Schwarz yields
   $$
   \mathbb E_{U,V}\operatorname{Tr}[\Pi_{\Phi^-}\sigma_{1,1}] \;\le\; \frac{d^2}{d_a}(e_A + e_B) + 2\operatorname{Tr}[\hat W_{\perp\perp}]
   \qquad\Longrightarrow\qquad
   e_A + e_B \;\ge\; \frac{c_2}{MN} - C_2\varepsilon.
   \tag{4.4}
   $$
   Conversely, $p(1/M, 1/N) \le \frac{1}{2MN} + \varepsilon$ with $B_{M,1}(1/M)B_{N,1}(1/N) \ge e^{-2}$ and reverse Cauchy–Schwarz ($\|u\|^2 \le 2\|u+v\|^2 + 2\|v\|^2$) yields $e_A + e_B \le C_2'(\frac{1}{MN} + \varepsilon)$.
3. **Oblique single-slot weights $\operatorname{Tr}[Q_A^\dagger Q_A \hat W]$ and $\operatorname{Tr}[Q_B^\dagger Q_B \hat W]$:**
   Let $\Pi_{\perp, 0B}(V) := I_{4d^2} - \Pi_{\operatorname{span}\{|\Phi_2^+\rangle|I\rangle,\, |\Phi_2^+\rangle|V\rangle\}}$. On $\mathcal S_d[A_{1/M}, B_{1/N}]$, the $(I, I)$ and $(I, V)$ terms are killed identically, so $\mathbb E_{U,V}\operatorname{Tr}[\Pi_{\perp, 0B}(V)\, J_{\mathrm{state}}(\mathcal Q[A_{1/M}, B_{1/N}])] \le \frac{1}{M} + \varepsilon$. Dropping $(a, b) \ne (1, 1)$ ($B_{M,1}(1/M)B_{N,1}(1/N) \ge e^{-2}$) gives $\mathbb E_{U,V}\operatorname{Tr}[\Pi_{\perp, 0B}(V)\,\sigma_{1,1}] \le e^2(\frac{1}{M} + \varepsilon)$. Now decompose $\hat W = \sum_i |w_i\rangle\langle w_i|$ via (4.3a): $|w_i\rangle = |w_{0,i}\rangle + |w_{A,i}\rangle + |w_{B,i}\rangle + \alpha_i|S_{\mathrm{adj}}\rangle + |w_{\perp,i}\rangle$. Because $\Pi_{\perp, 0B}(V) L(U, V)(|w_{0,i}\rangle + |w_{B,i}\rangle) = 0$ identically,
   $$
   \Pi_{\perp, 0B}(V) L(U, V)|w_i\rangle \;=\; \Pi_{\perp, 0B}(V) L(U, V)\big(|w_{A,i}\rangle + \alpha_i|S_{\mathrm{adj}}\rangle + |w_{\perp,i}\rangle\big).
   $$
   On any $|w_{A,i}\rangle = |\Phi^+_{P_C F_C}\rangle|v_A^{\mathrm{adj}}\rangle|\beta_i\rangle_B \in V_A^{\mathrm{adj}}$, independent Haar averaging gives the exact identity $d^2\mathbb E_{U,V}\|\Pi_{\perp, 0B}(V) L(U, V)|w_{A,i}\rangle\|^2 = (1 - \frac{1}{d_a})\|\beta_i\|^2 \ge \frac{1}{2}\|w_{A,i}\|^2$ (since $\langle I|\mathring U\rangle = 0$ and $\mathbb E_U|\langle \hat{\mathring V}|\mathring U\rangle|^2 = d_a^{-1}$). Applying $\|a\|^2 \le 2\|a+b+c\|^2 + 4\|b\|^2 + 4\|c\|^2$ and summing over $i$ yields
   $$
   \frac{1}{2}\sum_i \|w_{A,i}\|^2
   \;\le\; 2\,\mathbb E_{U,V}\operatorname{Tr}[\Pi_{\perp, 0B}(V)\,\sigma_{1,1}] + 4(e_A + e_B) + 4\operatorname{Tr}[\hat W_{\perp\perp}]
   \;\le\; 2 e^2\!\left(\frac{1}{M} + \varepsilon\right) + 4 C_2'\!\left(\frac{1}{MN} + \varepsilon\right) + 4 C_{\mathrm{leak}}\varepsilon.
   $$
   Since $N \ge 1$ (so $\frac{1}{MN} \le \frac{1}{M}$), and symmetrically for $Q_B$, we obtain the **oblique weight bounds**:
   $$
   \operatorname{Tr}\big[Q_A^\dagger Q_A \hat W\big] \;=\; \sum_i \|w_{A,i}\|^2 \;\le\; C_3\!\left(\frac{1}{M} + \varepsilon\right),
   \qquad
   \operatorname{Tr}\big[Q_B^\dagger Q_B \hat W\big] \;=\; \sum_i \|w_{B,i}\|^2 \;\le\; C_3\!\left(\frac{1}{N} + \varepsilon\right).
   \tag{4.5}
   $$
   *(Remark on oblique vs. orthogonal projection: Because $\|P_{V_A^{\mathrm{adj}}} P_{V_B^{\mathrm{adj}}}\|_{\mathrm{op}} = 1/d_a > 0$, the naive orthogonal inequality $\operatorname{Tr}[P_{V_A^{\mathrm{adj}}}\hat W] \le C_3(\frac{1}{M} + \varepsilon)$ fails when $M \gg d^4 N$ — e.g., $|w\rangle = |\Phi^+_{P_C F_C}\rangle|v_B^{\mathrm{adj}}\rangle|0, 1\rangle_A \in V_B^{\mathrm{adj}}$ has exact oblique weight $\|Q_A|w\rangle\|^2 = 0$ yet $\operatorname{Tr}[P_{V_A^{\mathrm{adj}}}|w\rangle\langle w|] = d_a^{-2} > 0$. The orthogonal projector instead satisfies $\operatorname{Tr}[P_{V_A^{\mathrm{adj}}}\hat W] \le C_3(\frac{1}{M} + \frac{1}{d_a^2 N} + \varepsilon)$, whereas (4.5) directly supplies the exact oblique quantities needed in Step 5.)*

#### Step 3: Exact 3-Term Closed-Form Witness $M_B(d)$ Over $\mathbb Q(d)$ (All $d \ge 3$)

Viewing the $p_c = 0$ halves of $|s_0\rangle, |u_{\tau_2'}\rangle, |u_{B\Phi}\rangle$ (each of Frobenius norm $1/\sqrt{2}$) as real $d^5 \times d$ matrices from $F_T$ to $(P_T, A_I, A_O, B_I, B_O)$, define three $\mathrm{SU}(d)$-invariant, Hermitian, $A_O$-traceless operators on $(P_T, A_I, A_O, B_I, B_O)$:
$$
\begin{aligned}
X_0 &\;:=\; \Pi_{\Phi^+}^{P_T A_I} \otimes P_{\mathrm{adj}}^B\!\left(\Big(\Pi_{\Phi^+}^{A_O B_I} - \frac{I}{d^2}\Big)\otimes I_{B_O}\right)\!P_{\mathrm{adj}}^B, \\
X_1 &\;:=\; R_1 + R_1^\top, \qquad R_1 \;:=\; (I - \mathcal P_{A_O})\big(u_{\tau_2'} s_0^\top\big), \\
X_2 &\;:=\; R_2 + R_2^\top, \qquad R_2 \;:=\; (I - \mathcal P_{A_O})\big(u_{B\Phi} s_0^\top\big).
\end{aligned}
\tag{4.6}
$$

<a id="lemma-4-1"></a>
**Lemma 4.1 (Exact Symbolic Feature Matrix & Coefficients Over $\mathbb Q(d)$).**
*For **every** integer $d \ge 2$ (verified symbolically over $\mathbb Q(d)$ by wiring-diagram loop counting and numerically at $d = 2, 3, 4, 5$ to $< 10^{-16}$ in [`checks/verify_milestone2.py`](../checks/verify_milestone2.py)):*
1. *Automatic vanishing:* $\langle u_{\tau_1}|(Z_{P_C}\otimes X_j)|S_{\mathrm{adj}}\rangle = \langle u_{A\Phi}|(Z_{P_C}\otimes X_j)|S_{\mathrm{adj}}\rangle = 0$ for all $j \in \{0, 1, 2\}$.
2. *Exact $3\times 3$ matrix $F_3(d)$ with rows $\langle S_{\mathrm{adj}}|\cdot|S_{\mathrm{adj}}\rangle,\; \langle u_{\tau_2'}|\cdot|S_{\mathrm{adj}}\rangle,\; \langle u_{B\Phi}|\cdot|S_{\mathrm{adj}}\rangle$ and columns $Z_{P_C}\otimes X_0,\; Z_{P_C}\otimes X_1,\; Z_{P_C}\otimes X_2$:*
   $$
   F_3(d) \;=\; \begin{pmatrix}
   \dfrac{(d^2 - 2)^2}{2 d^2 d_a} & \dfrac{d^4 - 3d^2 + 3}{2 d\, d_a^{5/2}} & -\dfrac{d^2 - 2}{2 d\, d_a^{5/2}} \\[10pt]
   \dfrac{d^2 - 2}{2 d^2 \sqrt{d_a}} & \dfrac{d^4 - 2d^2 - 1}{4 d\, d_a^2} & -\dfrac{1}{2 d\, d_a^2} \\[10pt]
   \dfrac{d^2 - 2}{2 d^2 \sqrt{d_a}} & -\dfrac{1}{4 d\, d_a^2} & \dfrac{d(d^2 - 2)}{4 d_a^2}
   \end{pmatrix},
   \qquad
   \det F_3(d) \;=\; \frac{(d^2 - 4)(d^2 - 2)(d^4 - 2d^2 + 2)}{32\, d^4\, d_a^3}.
   \tag{4.7}
   $$
   *(Thus $\det F_3(2) = 0$ reproduces the $d = 2$ degeneracy of `05` §7.3, while $\det F_3(d) > 0$ for **every** $d \ge 3$.)*
3. *Exact closed-form solution of $F_3(d)\,(c_0, c_1, c_2)^\top = (1, 0, 0)^\top$ for all $d \ge 3$:*
   $$
   \begin{aligned}
   c_0(d) &\;=\; \frac{2 d^2 (d^2 - 1)(d^4 - 2d^2 - 2)}{(d^2 - 4)(d^2 - 2)(d^4 - 2d^2 + 2)} \;\in\; (2,\, 3.8611], \qquad \lim_{d\to\infty} c_0(d) = 2, \\
   c_1(d) &\;=\; -\frac{4 d\sqrt{d^2 - 1}}{d^2 - 4} \;\in\; [-6.7883,\, -4), \qquad\qquad\qquad\;\;\;\; \lim_{d\to\infty} c_1(d) = -4, \\
   c_2(d) &\;=\; c_1(d)\,\frac{d^2(d^2 - 2)}{d^4 - 2d^2 + 2} \;\in\; [-6.5794,\, -4), \qquad\qquad\quad \lim_{d\to\infty} c_2(d) = -4.
   \end{aligned}
   \tag{4.8}
   $$

*Proof sketch of polynomial inequalities in (3).* Substituting $d = t + 3$ ($t \ge 0$) and clearing positive denominators, every one of $c_0(d) - 2$, $4 - c_0(d)$, $49 - c_1(d)^2$, $c_1(d)^2 - c_2(d)^2$, $c_1(d)^2 - 16$, and $c_2(d)^2 - 16$ has strictly positive integer coefficients for every power of $t$ (minimum cleared numerator coefficients $10, 2, 33, 64, 112, 112$ respectively), establishing $c_0(d) \in (2, 4)$ and $16 < c_2(d)^2 < c_1(d)^2 < 49$ for all $d \ge 3$. For part (1), note $\langle u_{\tau_1}|$ and $\langle u_{A\Phi}|$ carry $|\Phi^+_B\rangle$ (annihilated by $P_{\mathrm{adj}}^B$ in $X_0$ and $s_0^\top$), while for $s_0 u_i^\top$, $\langle s_1|u_{\tau_1}\rangle = \langle s_1|u_{A\Phi}\rangle = 0$ and the $\mathcal P_{A_O}$ partial traces vanish by $P_{\mathrm{adj}}^B|\Phi^+_B\rangle = 0$ (verified symbolically over $\mathbb Q(d)$ together with all 9 entries of $F_3(d)$). $\square$

Set $M_B := Z_{P_C} \otimes X$, where $X := c_0(d) X_0 + c_1(d) X_1 + c_2(d) X_2$, and define $M_A$ symmetrically by swapping $(A_I, A_O) \leftrightarrow (B_I, B_O)$ and flipping $Z_{P_C} \to -Z_{P_C}$. Because $M_B$ is Hermitian and $\mathrm{SU}(d)$-invariant:
- $\operatorname{Tr}_{A_O}(M_B) = 0 \implies \operatorname{Tr}[(M_B \otimes I_F)\hat W_B] = 0$ identically;
- On all 6 block pairs $V_i \times V_j$ ($i, j \in \{0, A, B\}$): every vector carries $|\Phi^+_{P_C F_C}\rangle$, and $\langle\Phi^+_2|Z_{P_C}|\Phi^+_2\rangle = 0 \implies P_{V_i} M_B P_{V_j} = 0$ identically;
- On the 3 off-diagonal block pairs $V_i \times |S_{\mathrm{adj}}\rangle$ ($i \in \{0, A, B\}$): $P_{V_i} M_B |S_{\mathrm{adj}}\rangle$ is $\mathrm{SU}(d)$-invariant, hence lies in $\operatorname{span}\{|u_{\tau_1}\rangle, |u_{\tau_2'}\rangle\}$ ($i = 0$), $\mathbb C|u_{A\Phi}\rangle$ ($i = A$), or $\mathbb C|u_{B\Phi}\rangle$ ($i = B$) — **all four annihilated identically** by Lemma 4.1 (and conjugates vanish by Hermiticity, including for complex vectors);
- On $|S_{\mathrm{adj}}\rangle$: $\langle S_{\mathrm{adj}}|M_B|S_{\mathrm{adj}}\rangle = 1$.

#### Step 4: Analytical Norm and Causal $V_0$-Variance Bounds ($O(d^{-4})$)

<a id="lemma-4-2"></a>
**Lemma 4.2 (Elementary All-$d$ Norm and Variance Bounds for $M_B$, all $d \ge 3$).**
1. *Operator norm:* $\|M_B\|_{\mathrm{op}} = \|X\|_{\mathrm{op}} \le 4 + \frac{28}{d} \le \frac{40}{3}$.
2. *Causal $V_0$ variance:* For **every** PSD $B \prec A$ sub-comb $\hat W_B \succeq 0$ ($\operatorname{Tr}_F \hat W_B = \frac{I_{A_O}}{d}\otimes \hat W'_B$),
   $$
   \operatorname{Tr}\!\big[(M_B^2 \otimes I_F)\, P_{V_0}\hat W_B P_{V_0}\big]
   \;\le\; \left\|\frac{1}{d^2}\operatorname{Tr}_{P_T, A_O}(X^2)\right\|_{\mathrm{op}}\operatorname{Tr}[\hat W_B]
   \;\le\; \frac{541}{d^4}\,\operatorname{Tr}[\hat W_B].
   \tag{4.9}
   $$
3. *$V_A^{\mathrm{adj}}$ and $V_B^{\mathrm{adj}}$ variances:*
   $$
   \big\|\langle v_A^{\mathrm{adj}}|X^2|v_A^{\mathrm{adj}}\rangle\big\|_{\mathrm{op}} \;\le\; \frac{1224}{d^2},
   \qquad
   \big\|\langle v_B^{\mathrm{adj}}|X^2|v_B^{\mathrm{adj}}\rangle\big\|_{\mathrm{op}} \;\le\; \frac{1224}{d^2}.
   \tag{4.10}
   $$

*Proof.* By $\mathrm{SU}(d)$-invariance on $F_T$ and Frobenius norm $1/\sqrt{2}$, $s_0^\top s_0 = u_{\tau_2'}^\top u_{\tau_2'} = u_{B\Phi}^\top u_{B\Phi} = \frac{1}{2d} I_d$, so $\|s_0\|_{\mathrm{op}} = \|u_{\tau_2'}\|_{\mathrm{op}} = \|u_{B\Phi}\|_{\mathrm{op}} = \frac{1}{\sqrt{2d}}$ and $\|u_{\tau_2'} s_0^\top\|_{\mathrm{op}} = \|u_{B\Phi} s_0^\top\|_{\mathrm{op}} = \frac{1}{2d}$.
1. $\|X_0\|_{\mathrm{op}} = 1 - \frac{2}{d^2} < 1$. By contractivity of $I - \mathcal P_{A_O}$, $\|R_1\|_{\mathrm{op}}, \|R_2\|_{\mathrm{op}} \le 2\cdot\frac{1}{2d} = \frac{1}{d}$, so $\|X_1\|_{\mathrm{op}}, \|X_2\|_{\mathrm{op}} \le \frac{2}{d}$. Using $|c_0| < 4$ and $|c_1|, |c_2| < 7$, $\|X\|_{\mathrm{op}} \le 4 + \frac{28}{d} \le \frac{40}{3}$ ($d \ge 3$).
2. Write the **orthogonal** projection $P_{V_0}\hat W_B P_{V_0} = \Pi_{\Phi^+}^{P_C F_C}\otimes \Pi_{\Phi^+}^{P_T F_T}\otimes \hat Z_0$. Extending $|\psi_0\rangle := |\Phi^+_{P_C F_C}, \Phi^+_{P_T F_T}\rangle$ to an orthonormal basis $\{|\psi_r\rangle\}_{r=0}^{4d^2-1}$ and using $\hat W_B \succeq 0$ gives **causal marginal dominance** (even with arbitrary complex coherence between $V_0$ and $V_0^\perp$ and non-scalar marginals):
   $$
   \hat Z_0 \;=\; \langle\psi_0|\hat W_B|\psi_0\rangle
   \;\preceq\; \sum_{r=0}^{4d^2-1}\langle\psi_r|\hat W_B|\psi_r\rangle
   \;=\; \operatorname{Tr}_{P_C F_C P_T F_T}[\hat W_B]
   \;=\; \frac{I_{A_O}}{d}\otimes \hat Z'_B,
   \qquad \hat Z'_B := \operatorname{Tr}_{P_C P_T}[\hat W'_B],
   \quad \operatorname{Tr}[\hat Z'_B] = \operatorname{Tr}[\hat W_B].
   $$
   Since $M_B^2 = I_{P_C}\otimes X^2$, tracing $F_C, F_T, P_C, P_T$ leaves $\operatorname{Tr}_{AB}[(\frac{1}{d}\operatorname{Tr}_{P_T}(X^2))\hat Z_0] \le \operatorname{Tr}_{A_I B}[(\frac{1}{d^2}\operatorname{Tr}_{P_T, A_O}(X^2))\hat Z'_B] \le \|\frac{1}{d^2}\operatorname{Tr}_{P_T, A_O}(X^2)\|_{\mathrm{op}}\operatorname{Tr}[\hat W_B]$. By operator Cauchy–Schwarz, $X^2 \preceq 3(c_0^2 X_0^2 + c_1^2 X_1^2 + c_2^2 X_2^2)$:
   - Exact partial trace yields $\frac{1}{d^2}\operatorname{Tr}_{P_T, A_O}(X_0^2) = \frac{d^2 - 2}{d^6}\,I_{A_I}\otimes P_{\mathrm{adj}}^B \preceq \frac{1}{d^4} I$.
   - For $i \in \{1, 2\}$ ($M_i = u_i s_0^\top$), by $X_i^2 \preceq 2(R_i R_i^\top + R_i^\top R_i)$ and the Pythagorean dominance identity (2.1),
     $$
     \operatorname{Tr}_{P_T, A_O}(X_i^2) \;\preceq\; 2\operatorname{Tr}_{P_T, A_O}(M_i M_i^\top + M_i^\top M_i) \;=\; \frac{1}{d}\operatorname{Tr}_{P_T, A_O}(u_i u_i^\top + s_0 s_0^\top).
     $$
     Exact wiring-diagram contractions yield:
     - $\operatorname{Tr}_{P_T, A_O}(u_{\tau_2'} u_{\tau_2'}^\top) = \frac{1}{2}\operatorname{Tr}_{A_O}(|\tau_2'\rangle\langle\tau_2'|) \preceq \frac{d^2 + 1}{d(d^2 - 1)} I \preceq \frac{5}{4d} I$ ($d \ge 3$; actual norm $\frac{1}{2d}$);
     - $\operatorname{Tr}_{P_T, A_O}(u_{B\Phi} u_{B\Phi}^\top) = \frac{1}{2 d d_a} I_{A_I}\otimes P_{\mathrm{adj}}^B \preceq \frac{1}{16 d} I$ ($d \ge 3$);
     - $\|\operatorname{Tr}_{P_T, A_O}(s_0 s_0^\top)\|_{\mathrm{op}} \le \frac{2d^2 + 6d + 4}{2d(d^2-1)^2} = \frac{d + 2}{d(d - 1)^2(d + 1)} < \frac{1}{d}$ ($d \ge 3$, summing the 5 wiring-diagram operator norms).
     Dividing by $d^3$ gives $\frac{1}{d^2}\|\operatorname{Tr}_{P_T, A_O}(X_1^2)\|_{\mathrm{op}} \le \frac{2.25}{d^4}$ and $\frac{1}{d^2}\|\operatorname{Tr}_{P_T, A_O}(X_2^2)\|_{\mathrm{op}} \le \frac{1.1}{d^4}$. Summing: $3(16\cdot 1 + 49\cdot 2.25 + 49\cdot 1.1)/d^4 = 540.45/d^4 < 541/d^4$.
3. From part (1), $X_1^2, X_2^2 \preceq \frac{4}{d^2} I$. For $X_0^2$, exact symbolic contraction (verified over $\mathbb Q(d)$ for all $d \ge 2$) gives:
   $$
   \langle v_A^{\mathrm{adj}}|X_0^2|v_A^{\mathrm{adj}}\rangle \;=\; \frac{(d^2 - 1)(d^2 - 2)}{d^6}\, P_{\mathrm{adj}}^B \;\preceq\; \frac{1}{d^2} I_B,
   $$
   $$
   \langle v_B^{\mathrm{adj}}|X_0^2|v_B^{\mathrm{adj}}\rangle \;=\; \frac{(d^2 - 3)(d^2 - 2)}{d^4(d^2 - 1)}\,\Pi_{\Phi^+}^A + \frac{2(d^2 - 2)}{d^6(d^2 - 1)}\, I_A,
   $$
   whose exact eigenvalues are $\frac{(d^2 - 2)^2}{d^6}$ (on $\Pi_{\Phi^+}^A$) and $\frac{2(d^2 - 2)}{d^6(d^2 - 1)}$ (on $P_{\mathrm{adj}}^A$), both strictly less than $\frac{1}{d^2}$ for every $d \ge 2$. Hence both norms are at most $3(16 + 49\cdot 4 + 49\cdot 4)/d^2 = 1224/d^2$. $\square$

#### Step 5: Concluding Theorem B and Corollary B.1

Expand $0 = \operatorname{Tr}[(M_B\otimes I_F)\hat W_B]$ using the direct-sum decomposition (4.3a) of each unnormalized eigenvector $|w_i\rangle$ of $\hat W_B$:
$$
|w_i\rangle \;=\; P_{V_0}|w_i\rangle + |w_{A,i}\rangle + |w_{B,i}\rangle + \alpha_{B,i}\!\left(|S_{\mathrm{adj}}\rangle - \frac{1}{\sqrt{d_a}}|u_{\tau_2'}\rangle\right) + |w_{\perp,i}\rangle.
$$
Inside $V_d \times V_d$, every block vanishes except $\sum_i |\alpha_{B,i}|^2 = e_B$. On $(V_d, \perp)$, notice that the first term uses the **orthogonal** projector $P_{V_0}$ (so Lemma 4.2(2) applies directly!), while the shift $-\frac{\alpha_{B,i}}{\sqrt{d_a}}|u_{\tau_2'}\rangle$ combines with $\alpha_{B,i}|S_{\mathrm{adj}}\rangle$ (having norm $|\alpha_{B,i}|\sqrt{1 - 1/d_a} < |\alpha_{B,i}|$) into the $(S_{\mathrm{adj}}, \perp)$ cross term, and the middle terms have exact oblique squared norms $\sum_i \|w_{A,i}\|^2 = \operatorname{Tr}[Q_A^\dagger Q_A \hat W_B]$ and $\sum_i \|w_{B,i}\|^2 = \operatorname{Tr}[Q_B^\dagger Q_B \hat W_B]$. Applying Cauchy–Schwarz with Lemma 4.2 gives
$$
e_B \;\le\; O\!\left(\frac{\sqrt{\operatorname{Tr}[\hat W_B]\operatorname{Tr}[\hat W_{B,\perp\perp}]}}{d^2} + \frac{\sqrt{\operatorname{Tr}[Q_A^\dagger Q_A \hat W_B]\operatorname{Tr}[\hat W_{B,\perp\perp}]}}{d} + \frac{\sqrt{\operatorname{Tr}[Q_B^\dagger Q_B \hat W_B]\operatorname{Tr}[\hat W_{B,\perp\perp}]}}{d} + \sqrt{e_B\operatorname{Tr}[\hat W_{B,\perp\perp}]} + \operatorname{Tr}[\hat W_{B,\perp\perp}]\right).
$$
Add the symmetric $A \leftrightarrow B$ inequality for $e_A = \operatorname{Tr}[(M_A\otimes I_F)\hat W_{A, VV}]$, apply discrete Cauchy–Schwarz across $\{A, B\}$ (using $\operatorname{Tr}[\hat W_A] + \operatorname{Tr}[\hat W_B] = 1$, $\operatorname{Tr}[Q_A^\dagger Q_A(\hat W_A + \hat W_B)] = \operatorname{Tr}[Q_A^\dagger Q_A \hat W]$, etc.), insert $\operatorname{Tr}[\hat W_{\perp\perp}] \le C_{\mathrm{leak}}\varepsilon$ and the oblique weight bounds (4.5), note $\frac{1}{d}\sqrt{(\frac{1}{M} + \varepsilon)\varepsilon} \le \frac{\sqrt{\varepsilon}}{d\sqrt{M}} + \varepsilon$ (and similarly for $N$), absorb $C'\sqrt{(e_A + e_B)\varepsilon} \le \frac{1}{2}(e_A + e_B) + \frac{C'^2}{2}\varepsilon$, and substitute (4.4) ($e_A + e_B \ge \frac{c_2}{MN} - C_2\varepsilon$). This yields (4.1) for **all** $d \ge 2$ and **all** $\varepsilon \in (0, 1/2)$.

**Deriving (4.2) for $Q_\varepsilon(\mathcal S_d)$:** Any adaptive $\mathrm{QC\text{-}CC}$ protocol with total budget at most $q$ (even with outcome-dependent split $m_h + n_h \le q$) pads cleanly to a fixed $\mathrm{QC\text{-}CC}(q, q)$ protocol with identical output state by appending $q - m_h$ discarded dummy calls to $A$ and $q - n_h$ discarded dummy calls to $B$. Setting $M = N = q$ in (4.1) gives $q^{-2} \le C(\frac{\sqrt{\varepsilon}}{d^2} + \frac{2\sqrt{\varepsilon}}{d\sqrt{q}} + \varepsilon)$, forcing
$$
q \;\ge\; c\,\min\!\Big(\varepsilon^{-1/2},\;\; d^{2/3}\varepsilon^{-1/3},\;\; d\,\varepsilon^{-1/4}\Big).
$$
By the exact geometric-mean identity $d^{2/3}\varepsilon^{-1/3} = (\varepsilon^{-1/2})^{1/3}(d\,\varepsilon^{-1/4})^{2/3} \ge \min(\varepsilon^{-1/2},\; d\,\varepsilon^{-1/4})$ (for all $d, \varepsilon > 0$), the middle term drops out identically, proving (4.2).

**Proof of Corollary B.1 (general real $\lambda, \mu \in [0, 1]$):** For $d \ge 16$, apply Steps 2–5 directly to a single $(1, 1)$ comb $\mathcal Q \in \mathrm{QC\text{-}CC}(1, 1)$ simulating $R_{\lambda,\mu}$ with single-probe error $\varepsilon := \delta_{\mathrm{full}}(\lambda, \mu) < 1/2$, evaluating at $(A, B) = (\mathrm{Ad}_U, \mathrm{Ad}_V)$ (no Bernstein extraction needed, since $\mathcal Q$ is already $(1, 1)$ and the target $R_{\lambda,\mu}[\mathrm{Ad}_U, \mathrm{Ad}_V] = \mathcal S_d[A_\lambda, B_\mu]$ directly has weights $\lambda\mu$, $\lambda$, $\mu$): Step 2 yields $\operatorname{Tr}[\hat W_{\perp\perp}] \le \frac{\varepsilon}{d^2\gamma_0(d)}$, $c_2\lambda\mu - C_2\varepsilon \le e_A + e_B \le C'_2(\lambda\mu + \varepsilon)$, $\operatorname{Tr}[Q_A^\dagger Q_A \hat W] \le C_3(\lambda + \varepsilon)$, and $\operatorname{Tr}[Q_B^\dagger Q_B \hat W] \le C_3(\mu + \varepsilon)$; Step 5 immediately yields $\lambda\mu \le C(\frac{\sqrt{\varepsilon}}{d^2} + \frac{\sqrt{\lambda\varepsilon}}{d} + \frac{\sqrt{\mu\varepsilon}}{d} + \varepsilon)$. For $2 \le d \le 15$: at $d = 2$, `05` Theorem 5 (via the lossless $X$-basis twirl (2.3)) yields $\varepsilon \ge c_2\lambda^2\mu^2$; for $3 \le d \le 15$, if $\varepsilon \ge 1/3$ then $\lambda\mu \le 1 \le 3\varepsilon$, while if $\varepsilon < 1/3$ the block-replication lift $\iota_{\mathrm{all}}$ satisfies $R_{\lambda,\mu}[\iota_{\mathrm{all}}(A), \iota_{\mathrm{all}}(B)]|_{P_{2k}} = \mathrm{id}_k\otimes R_{\lambda,\mu}[A, B]$ identically on $P_{2k}$ (since $\mathrm{id}_d|_{P_{2k}} = \mathrm{id}_k\otimes \mathrm{id}_2$), reducing to $d = 2$ with at most $\frac{3}{2}$ error inflation and giving $\lambda\mu \le C_1\sqrt{\varepsilon} \le 15^2 C_1 \frac{\sqrt{\varepsilon}}{d^2}$. Finally, when $\lambda, \mu \le d^{-2}$, both $\frac{\sqrt{\lambda\varepsilon}}{d}$ and $\frac{\sqrt{\mu\varepsilon}}{d}$ are $\le \frac{\sqrt{\varepsilon}}{d^2}$, so $\lambda\mu \le 3C\frac{\sqrt{\varepsilon}}{d^2} + C\varepsilon$, forcing $\delta_{\mathrm{full}}(\lambda, \mu) \ge c\min(\lambda\mu,\; d^4\lambda^2\mu^2) = c\,d^4\lambda^2\mu^2$ (since $\lambda\mu \le d^{-4} \implies d^4\lambda^2\mu^2 \le \lambda\mu$). At $\lambda = 1, \mu \le d^{-2}$, $\frac{\sqrt{\lambda\varepsilon}}{d} = \frac{\sqrt{\varepsilon}}{d}$ dominates and yields $\delta_{\mathrm{full}}(1, \mu) \ge c\,d^2\mu^2$. $\square$

---

<a id="5-additive-barrier-and-resolvent-witness"></a>
## 5. Additive Causal Witness Barrier, Exact Woodbury Resolvent Witness, and Open Obstacles (**ASB-29**)

Can Theorem A ($N = \Omega(d^{3/2}/\sqrt{\varepsilon})$, achieved at $K = \Theta(d)$) be pushed to the exact dPBT upper bound $N = \Theta(d^2/\sqrt{\varepsilon})$ by increasing the active port count to $K = d^b$ with $b \in (1, 2]$? Below we map every constraint of the multi-slot witness program, prove a sharp $\mathrm{SNR} = O(d^{3/2})$ barrier against *all* symmetric additive 1-slot causal witnesses (Proposition C.1), break that barrier with a 5-line exact Sherman–Morrison–Woodbury resolvent witness attaining $\mathrm{SNR} = \Omega(d^2)$ at $K = d^2$ (Theorem C), and isolate the remaining open obstacles.

### 5.1 Complete Exponent LP Diagnosis for $K = d^b$ ($b \in [0, 2]$, $\varepsilon = d^{-a}$, $N = d^n$)

| Constraint | `ASB-18` (`05` Thm. 7) | **Theorem A (`ASB-27`)** | With **Resolvent $M_{\mathrm{res}}^{(2)}$** | Status for $b \in (1, 2]$ |
| :--- | :---: | :---: | :---: | :--- |
| **C1 / C12** ($K\varepsilon$ vs. $K/N$) | $n < a$ | $n < a$ | $n < a$ *($\Vert M_{\mathrm{res}}^{(2)}\Vert_{\mathrm{op}} \le 1$)* | Open all the way to $b = 2$ |
| **C2** (diag $V_A\times\perp$) | $n < 1 + \frac{b}{2} + \frac{a}{2}$ | $n < 1 + \frac{b}{2} + \frac{a}{2}$ | $n < 1 + \frac{b}{2} + \frac{a}{2}$ | Gives $2 + \frac{a}{2}$ at $b = 2$ |
| **C3** (cross $V_A\times\perp$) | $n < \frac{3}{2} + \frac{a}{2}$ | $n < \frac{3}{2} + \frac{a}{2}$ | **$n < 1 + \frac{b}{2} + \frac{a}{2}$** | **Solved by Theorem C** |
| **C4** (triple off-diag $V_S\times V_S$) | $b < 2/3$ | **$b < 2$** *(drop $(\hat L_o)_+$)* | $b < 2$ *(needs $P_{\mathrm{adj}}$ check)* | Solved for $\hat L_o$ |
| **C5a** ($P_\Phi$ cross $V_A\times S_k$) | $n < 4 - 3b$ | **$\equiv 0$** | **$\equiv 0$** *(with $P_{\mathrm{adj}}$)* | Solved |
| **C5b** ($P_{\mathrm{adj}}$ cross $V_A\times S_k$) | $n < 4 - 2b$ | **$\equiv 0$** *(Neumann, $b \le 1$)* | **Open** for $b \in (1, 2]$ | **Obstacle A** ([§5.4](#5-4-open-obstacles)) |
| **C6 / $R(\mathbf s) \ne \emptyset$** (Birthday) | $n < 6 - 5b$ | **$b \le 1$** *(discard $R \ne \emptyset$)* | **Open** for single-oracle $B_{\vec y}$ | **Obstacle B** (absent for $R_{1,\mu}^{(1,K)}$) |
| **$\mathcal E_S^c$ bad event** | $d^{2 K_1} \ll e^{c_2 d^2}$ | $K_1 \ll d^2 / \ln d$ | $K_1 \ll d^2 / \ln d$ | **Obstacle C** (only $\sqrt{\ln d}$ shy) |

<a id="proposition-c-1"></a>
### 5.2 Proposition C.1: Symmetric Additive 1-Slot Causal Witness Barrier

**Proposition C.1 (`ASB-29`: Additive 1-Slot Causal Witness Barrier).**
*Let $d \ge 2$ and $K \ge 1$. For **any** Hermitian $\mathrm{SU}(d)$-invariant 1-slot causal operator $L_B$ on $|0\rangle\langle 0|_{P_C}\otimes \Pi_{\Phi^+}^{P_T A_I}\otimes \mathcal H_{A_O}\otimes \mathcal H_{B_j}$ satisfying $\operatorname{Tr}_{A_O}(L_B) = 0$, $L_B|\Phi^+_{B_j}\rangle = 0$ (equivalently $L_B = P_{\mathrm{adj}}^{B_j} L_B P_{\mathrm{adj}}^{B_j}$), and unit switch signal $\langle\hat S_j|L_B|\hat S_j\rangle = 1$, the additive $K$-slot sum $S_B := \sum_{j=1}^K L_B^{(j)}$ obeys*
$$
\lambda_{\max}\!\big(\langle\hat V_A|S_B^2|\hat V_A\rangle\big) \;=\; \Omega\!\left(\frac{K}{d^2} + \frac{K^2}{d^3}\right)
$$
*(attained on the product adjoint state $|0, 1\rangle^{\otimes K}_{B_I B_O} \in (\operatorname{ran} P_{\mathrm{adj}})^{\otimes K}$), capping its signal-to-noise ratio at*
$$
\mathrm{SNR}(S_B) \;:=\; \frac{K}{\sqrt{\lambda_{\max}\big(\langle\hat V_A|S_B^2|\hat V_A\rangle\big)}} \;=\; O\!\Big(\min\!\big(\sqrt{K}\,d,\; d^{3/2}\big)\Big)
\qquad (\forall\, K \ge 1).
$$

*Proof.* Under the diagonal $\mathrm{SU}(d)$ action on $A_O \otimes \mathrm{adj}(B_j)$, the commutant (the walled Brauer algebra $B_{2,1}(d)$ compressed by $P_{\mathrm{adj}}^{B_j}$) is **3-dimensional** for all $d \ge 3$ (and 2-dimensional at $d = 2$, where $L_B = \hat L_B$ is uniquely forced by $\operatorname{Tr}_{A_O}(L_B) = 0$ and $\langle\hat S_j|L_B|\hat S_j\rangle = 1$, so (3.9) already yields exact variance $\frac{2K}{2} + \frac{2K(K-1)}{4} = K + \frac{K(K-1)}{2}$ on $|0, 1\rangle^{\otimes K}$). Assume $d \ge 3$ and span the commutant by the three Hermitian operators:
$$
B_0 := I_{A_O}\otimes P_{\mathrm{adj}}^{B_j},
\qquad
B_1 := P_{\mathrm{adj}}^{B_j}\big(\Pi_{\Phi^+}^{A_O B_{j,I}}\otimes I_{B_{j,O}}\big)P_{\mathrm{adj}}^{B_j},
\qquad
B_2 := P_{\mathrm{adj}}^{B_j}\big(\mathrm{SWAP}_{A_O, B_{j,O}}\otimes I_{B_{j,I}}\big)P_{\mathrm{adj}}^{B_j}.
$$
By Hermiticity, write $L_B = c_0 B_0 + c_1 B_1 + c_2 B_2$ with $c_0, c_1, c_2 \in \mathbb R$ (suppressing the factor $|0\rangle\langle 0|_{P_C}\otimes \Pi_{\Phi^+}^{P_T A_I}$), and set $x := c_1 / d$, $y := c_2$. Since $|0, 1\rangle \in \operatorname{ran} P_{\mathrm{adj}}$ (as $\langle\Phi^+|0, 1\rangle = 0$), evaluating the $A_O$-slice $M_{01} := \langle 0, 1|L_B|0, 1\rangle_{A_O}$ yields
$$
M_{01} \;=\; c_0 I_d + x\,|0\rangle\langle 0| + y\,|1\rangle\langle 1|.
$$
1. *Causality:* $\operatorname{Tr}_{A_O}(L_B) = 0 \implies \operatorname{Tr}(M_{01}) = 0 \implies d c_0 + x + y = 0$.
2. *Unit signal:* Since $\langle\hat S_j|L_B|\hat S_j\rangle = \frac{1}{2}\langle\hat s_{0,j}|L_B|\hat s_{0,j}\rangle = 1$, direct contraction against $\operatorname{Tr}_{F_T}(|\hat s_{0,j}\rangle\langle\hat s_{0,j}|) = \frac{d}{d^2-1} P_{\mathrm{adj}}^{B_j}(\Pi_{\Phi^+}^{A_O B_{j,I}}\otimes I_{B_{j,O}})P_{\mathrm{adj}}^{B_j}$ gives $\frac{d^2 - 2}{d} x - \frac{2}{d} y = 2$, i.e., $x - \frac{2}{d^2 - 2} y = \frac{2d}{d^2 - 2}$.
3. *Off-diagonal variance ($j \ne k$):* On $|0, 1\rangle^{\otimes 2}_{B_j B_k}$, substituting $c_0 = -(x + y)/d$ and applying $(x + y)^2 \le 2(x^2 + y^2)$ followed by Cauchy–Schwarz on $x - \frac{2}{d^2 - 2} y = \frac{2d}{d^2 - 2}$ yields
   $$
   \begin{aligned}
   \langle 01, 01|\langle\hat V_A|L_B^{(j)} L_B^{(k)}|\hat V_A\rangle|01, 01\rangle
   &\;=\; \frac{1}{2d}\operatorname{Tr}(M_{01}^2)
   \;=\; \frac{1}{2d}\!\left(x^2 + y^2 - \frac{(x + y)^2}{d}\right) \\
   &\;\ge\; \frac{d - 2}{2 d^2}(x^2 + y^2)
   \;\ge\; \frac{d - 2}{2 d^2}\cdot\frac{\big(\frac{2d}{d^2 - 2}\big)^2}{1 + \big(\frac{2}{d^2 - 2}\big)^2}
   \;=\; \frac{2(d - 2)}{(d^2 - 2)^2 + 4}
   \;=\; \Omega\!\left(\frac{1}{d^3}\right).
   \end{aligned}
   $$
   *(Exact numerical minima of $d^3\langle 01^{\otimes 2}|K_B^{(1,2)}|01^{\otimes 2}\rangle$: $2.0769$ at $d = 3$, $1.8824$ at $d = 4$, $1.8382$ at $d = 5$, approaching $2$ as $d \to \infty$.)*
4. *Diagonal variance ($j = k$):* Since $\sigma_0 := \operatorname{Tr}_{F_T}(|\hat s_{0,j}\rangle\langle\hat s_{0,j}|)$ has $\operatorname{Tr}(\sigma_0) = 1$, rank $d$, and $\|\sigma_0\|_{\mathrm{op}} = 1/d$ (so $\operatorname{Tr}(\sigma_0^2) = 1/d$), Cauchy–Schwarz on $2 = \operatorname{Tr}(L_B \sigma_0)$ gives $4 \le \operatorname{Tr}(L_B^2)\operatorname{Tr}(\sigma_0^2) = \frac{1}{d}\operatorname{Tr}(L_B^2)$, i.e. $\operatorname{Tr}(L_B^2) \ge 4d$. By $\mathrm{SU}(d)$-invariance on the irreducible space $\mathrm{adj}(B_j)$ ($\dim = d^2 - 1$), $\langle\hat V_A|(L_B^{(j)})^2|\hat V_A\rangle = \frac{1}{2d}\operatorname{Tr}_{A_O}(L_B^2) = \frac{\operatorname{Tr}(L_B^2)}{2d(d^2 - 1)} P_{\mathrm{adj}}^{B_j} \succeq \frac{2}{d^2 - 1} P_{\mathrm{adj}}^{B_j}$.

Summing diagonal ($K$ terms) and off-diagonal ($K(K-1)$ terms) on $|0, 1\rangle^{\otimes K}_{B_I B_O}$ gives $\langle 01^{\otimes K}|\langle\hat V_A|S_B^2|\hat V_A\rangle|01^{\otimes K}\rangle \ge \frac{2K}{d^2 - 1} + \frac{2 K(K-1)(d - 2)}{(d^2 - 2)^2 + 4} = \Omega(\frac{K}{d^2} + \frac{K^2}{d^3})$. $\square$

**Status Remark (On `C5b` Matching and Unproved Output-Test Obstruction).**
1. *1-slot $L_A$ vs. $L_B$ trace mismatch:* In the $\mathrm{SU}(d)$-invariant space of cross-slot tensors $T : B_1 \to B_1 \otimes \mathrm{adj}(B_2)$ (dimension $4$ for $d \ge 3$, and dimension $3$ at $d = 2$), every 1-slot causal operator $L_A$ ($\operatorname{Tr}_{B_O} L_A = 0$) produces $\operatorname{Tr}_{B_O}(T_A) = 0$ identically, whereas an $\mathrm{SU}(d)$-invariant $A_O$-traceless $L_B$ satisfies $\operatorname{Tr}_{B_O}(T_B) = \sigma_B / (d^2 - 1)$ for the **unprojected** switch signal $\sigma_B := \langle S_d|L_B|S_d\rangle$. Under the additional hypothesis $L_B|\Phi^+_B\rangle = 0$ (which enforces $\sigma_B = \sigma_B^{\mathrm{adj}} := \langle S_d^{\mathrm{adj}}|L_B|S_d^{\mathrm{adj}}\rangle$), no 1-slot causal $L_A$ can cancel $T_B$ while preserving unit switch signal. *(Without $L_B|\Phi^+_B\rangle = 0$, the identity fails for $\sigma_B^{\mathrm{adj}}$: there exist Hermitian $\mathrm{SU}(d)$-invariant $A_O$-traceless operators $L_B$ with $\operatorname{Tr}_{B_O}(T_B) = \sigma_B = 0$ yet $\sigma_B^{\mathrm{adj}} = \frac{(d^2 - 1)(d^2 - 2)}{d} \ne 0$.)*
2. *Output-extraction obstruction remains open:* A putative lower-bound obstruction attempting to rule out all output observables $F_{j,k}$ for `C5b` via a static-subspace matrix $W_{\mathrm{adv}} \in \mathrm{Pos}(V_A \oplus V_{S_k}^{\mathrm{adj}})$ carrying $\otimes I_{B_{j,O}}$ is **intentionally omitted** here because $W_{\mathrm{adv}}$ is **not a valid causal comb** (it carries a zero-leakage coherent switch component and violates $\operatorname{Tr}_F(W_{\mathrm{adv}}) = I_{A_O}\otimes W'$). Whether a genuine low-leakage causal comb obstructs output extraction of `C5b` remains open.

<a id="theorem-c"></a>
### 5.3 Theorem C: Exact 5-Line Sherman–Morrison–Woodbury Resolvent Witness

Define on $A_O \otimes (\mathbb C^d)^{\otimes K}$ (acting on the $K$ port inputs $B_{1,I}, \dots, B_{K,I}$):
$$
\rho \;:=\; \sum_{j=1}^K \Pi_{\Phi^+}^{(A_O, B_{j,I})},
\qquad
\varphi_c(x) \;:=\; \frac{x}{x + c} \;=\; 1 - \frac{c}{x + c} \quad (c > 0),
\qquad
M_{\mathrm{res}}^{(c)} \;:=\; \varphi_c(\rho) - \frac{I_{A_O}}{d}\otimes \operatorname{Tr}_{A_O}\!\big[\varphi_c(\rho)\big].
\tag{5.1}
$$

**Theorem C (`ASB-29`: Exact Non-Additive Resolvent Witness — All $d \ge 2$, All $K \ge 1$).**
*For every $d \ge 2$, every $K \ge 1$, and every $c > 0$:*
1. **Exact causality & unit norm:** $\operatorname{Tr}_{A_O}(M_{\mathrm{res}}^{(c)}) = 0$, $\langle\Phi^+_{A_O F_T}|M_{\mathrm{res}}^{(c)}|\Phi^+_{A_O F_T}\rangle = 0$, and $\|M_{\mathrm{res}}^{(c)}\|_{\mathrm{op}} \le 1$.
2. **Exact Woodbury signal identity:** For every $k \in [K]$, put $R_k := (\rho_{-k} + c I)^{-1}$ on $A_O \otimes B_{-k,I}$ (where $\rho_{-k} := \sum_{j \ne k}\Pi_{\Phi^+}^{(A_O, B_{j,I})}$), $\bar r_k := \frac{1}{d}\operatorname{Tr}_{A_O}[R_k]$, and $\overline{r_k^2} := \frac{1}{d}\operatorname{Tr}_{A_O}[R_k^2]$. Then $\bar r_k$ and $\overline{r_k^2}$ commute, $[R_k, I_{A_O}\otimes \bar r_k] = 0$, and
   $$
   \big\langle\Phi^+_{A_O, B_{k,I}}\big|M_{\mathrm{res}}^{(c)}\big|\Phi^+_{A_O, B_{k,I}}\big\rangle
   \;=\; c\,(I + \bar r_k)^{-1}\!\left(\bar r_k^2 - \frac{\overline{r_k^2}}{d^2}\right).
   \tag{5.2}
   $$
   For all $1 \le K \le d^2$ and all $c > 0$, this yields the uniform operator lower bound
   $$
   s_{\min}(d, K; c) \;:=\; \lambda_{\min}\!\Big(\big\langle\Phi^+_{A_O, B_{k,I}}\big|M_{\mathrm{res}}^{(c)}\big|\Phi^+_{A_O, B_{k,I}}\big\rangle\Big)
   \;\ge\; \frac{c}{(1 + c)(2 + c)}\!\left(1 - \frac{1 + c}{c d^2}\right).
   \tag{5.3}
   $$
3. **Exact operator-Jensen variance bound:** For all $1 \le K \le d^2$ and $c \ge 1$,
   $$
   v_{\max}(d, K; c) \;:=\; \left\|\frac{1}{d}\operatorname{Tr}_{A_O}\!\big[(M_{\mathrm{res}}^{(c)})^2\big]\right\|_{\mathrm{op}}
   \;\le\; \frac{c\,K\,d^2}{(K + c\,d^2)^2}
   \;\le\; \min\!\left(\frac{c}{(1 + c)^2},\; \frac{K}{c\,d^2}\right).
   \tag{5.4}
   $$
4. **Optimal scaling across $1 \le K \le d^2$:** Setting $c = 2$ (which uniquely maximizes $\sqrt{c}/(2 + c)$ at $K = d^2$) yields
   $$
   \mathrm{SNR}\big(M_{\mathrm{res}}^{(2)}\big)
   \;:=\; \frac{K\,s_{\min}(d, K; 2)}{\sqrt{v_{\max}(d, K; 2)}}
   \;\ge\; \frac{K + 2 d^2}{6\sqrt{2}\,d^2}\!\left(1 - \frac{3}{2 d^2}\right)\sqrt{K}\,d
   \;\ge\; \frac{1}{3\sqrt{2}}\!\left(1 - \frac{3}{2 d^2}\right)\sqrt{K}\,d
   \qquad (\forall\, d \ge 2,\;\; \forall\, 1 \le K \le d^2).
   \tag{5.5}
   $$
   *At $K = d^2$, the leading factor sharpens to $\frac{1}{2\sqrt{2}} \approx 0.3536$, giving **$\mathrm{SNR}(M_{\mathrm{res}}^{(2)}) \ge \frac{1}{2\sqrt{2}}(1 - \frac{3}{2 d^2})\,d^2$** (breaking Proposition C.1's $O(d^{3/2})$ additive barrier!). For $K > d^2$, setting $c = K/d^2$ saturates at $s_{\min} \ge \frac{1}{2(2c+1)}(1 - \frac{2}{d^2})$, $v_{\max} \le \frac{1}{4}$, and $\mathrm{SNR} \ge \frac{d^2}{3}(1 - \frac{2}{d^2}) = \Omega(d^2)$.*

*Proof.*
(1) $\operatorname{Tr}_{A_O}(M_{\mathrm{res}}^{(c)}) = 0$ is immediate (and implies $\langle\Phi^+_{A_O F_T}|M_{\mathrm{res}}^{(c)}|\Phi^+_{A_O F_T}\rangle = \frac{1}{d}\operatorname{Tr}_{A_O}(M_{\mathrm{res}}^{(c)}) = 0$). Since $0 \preceq \varphi_c(\rho) \preceq I$, we have $0 \preceq \bar\varphi := \frac{1}{d}\operatorname{Tr}_{A_O}[\varphi_c(\rho)] \preceq I$, so $-I \preceq \varphi_c(\rho) - I_{A_O}\otimes\bar\varphi \preceq I$.

(2) Write $\rho = \rho_{-k} + \Pi_k$ with $\Pi_k := \Pi_{\Phi^+}^{(A_O, B_{k,I})}$. Since $R_k$ acts as identity on $B_{k,I}$, $\Pi_k R_k \Pi_k = \Pi_k \otimes \bar r_k$. Moreover, $\bar r_k$ and $\overline{r_k^2}$ are $\mathrm{U}(d)\times S_{K-1}$-invariant on $(\mathbb C^d)^{\otimes(K-1)}$, which is multiplicity-free by Schur–Weyl duality, so both are linear combinations of the isotypic projectors $\Pi_\mu$ ($\mu \vdash_d K - 1$) and therefore commute. Because each $\Pi_\mu$ is in fact a **central idempotent of $S_{K-1}$ alone**, and $\rho_{-k}$ (hence $R_k$) commutes with every permutation $I_{A_O}\otimes P_\pi$ ($\pi \in S_{K-1}$), we also have **$[R_k,\, I_{A_O}\otimes \bar r_k] = 0$**. The Sherman–Morrison–Woodbury identity yields
$$
(\rho_{-k} + c I + \Pi_k)^{-1} \;=\; R_k - R_k \Pi_k (I + \bar r_k)^{-1} R_k.
$$
Evaluating $\varphi_c(\rho) = I - c(\rho + c I)^{-1}$:
- $\langle\Phi^+_{A_O, B_{k,I}}|\varphi_c(\rho)|\Phi^+_{A_O, B_{k,I}}\rangle = I - c\big(\bar r_k - \bar r_k^2(I + \bar r_k)^{-1}\big) = I - c\bar r_k(I + \bar r_k)^{-1}$;
- $\langle\Phi^+_{A_O, B_{k,I}}|(I_{A_O}\otimes \bar\varphi)|\Phi^+_{A_O, B_{k,I}}\rangle = \frac{1}{d^2}\operatorname{Tr}_{A_O, B_{k,I}}[\varphi_c(\rho)] = I - c\big(\bar r_k - \frac{1}{d^2}\overline{r_k^2}(I + \bar r_k)^{-1}\big)$, using $\operatorname{Tr}_{B_{k,I}}(\Pi_k) = \frac{1}{d} I_{A_O}$ and pulling $I_{A_O}\otimes (I + \bar r_k)^{-1}$ past $R_k$ inside $\operatorname{Tr}_{A_O}[\cdot]$ via $[R_k, I_{A_O}\otimes \bar r_k] = 0$.

Subtracting yields (5.2). For (5.3) with $1 \le K \le d^2$:
- *When $c \ge \frac{1}{d^2 - 1}$ (so $1 - \frac{1+c}{c d^2} \ge 0$):* Since $x \mapsto (x + c)^{-1}$ is operator convex on $[0, \infty)$ and $\frac{1}{d}\operatorname{Tr}_{A_O}[\rho_{-k}] = \frac{K - 1}{d^2} I$, operator Jensen's inequality gives $\bar r_k \succeq (\frac{K-1}{d^2} + c)^{-1} I \succ (1 + c)^{-1} I$. Since $0 \preceq R_k \preceq c^{-1} I$, $\overline{r_k^2} \preceq c^{-1}\bar r_k$, hence $\bar r_k^2 - d^{-2}\overline{r_k^2} \succeq \bar r_k^2(1 - \frac{1+c}{c d^2})$. Monotonicity of $t \mapsto \frac{c t^2}{1 + t}$ on $t > 0$ gives (5.3).
- *When $0 < c < \frac{1}{d^2 - 1}$:* The right-hand side of (5.3) is strictly negative, while on each isotypic block $\mu \vdash_d K - 1$ the eigenvalue of $\bar r_k$ is $\alpha_\mu = \sum_\alpha p_\alpha x_\alpha$ and that of $\overline{r_k^2}$ is $\beta_\mu = \sum_\alpha p_\alpha x_\alpha^2$ ($x_\alpha > 0$), where $\alpha$ runs over $\mathrm{U}(d)$-irreps in $U^* \otimes \mathcal V_\mu^d$ with branching probabilities $p_\alpha = \frac{d_\alpha}{d\cdot d_\mu}$. By Frobenius reciprocity, $\mathcal V_\mu^d \hookrightarrow U \otimes \mathcal V_\alpha^d$, so $d_\mu \le d\cdot d_\alpha$ and hence **$p_\alpha \ge \frac{1}{d^2}$**. Therefore $\alpha_\mu^2 = (\sum_\alpha p_\alpha x_\alpha)^2 \ge \sum_\alpha p_\alpha^2 x_\alpha^2 \ge \frac{1}{d^2}\sum_\alpha p_\alpha x_\alpha^2 = \frac{1}{d^2}\beta_\mu$, giving $s_{\min}(d, K; c) \ge 0 > \text{RHS}$ for all $c > 0$.

(3) Since $0 \preceq \varphi_c(\rho) \preceq I$, $\varphi_c(\rho)^2 \preceq \varphi_c(\rho)$, so $\frac{1}{d}\operatorname{Tr}_{A_O}[(M_{\mathrm{res}}^{(c)})^2] = \frac{1}{d}\operatorname{Tr}_{A_O}[\varphi_c(\rho)^2] - \bar\varphi^2 \preceq \bar\varphi - \bar\varphi^2$. By operator concavity of $\varphi_c$, $\bar\varphi \preceq \varphi_c(\frac{1}{d}\operatorname{Tr}_{A_O}[\rho]) = \frac{K}{K + c d^2} I \preceq \frac{1}{2} I$ (as $K \le d^2, c \ge 1$). Since $t \mapsto t - t^2$ increases on $[0, 1/2]$, (5.4) follows.

(4) Substituting $c = 2$ into (5.3)–(5.4) yields $s_{\min} \ge \frac{1}{6}(1 - \frac{3}{2 d^2})$ and $v_{\max} \le \frac{2 K d^2}{(K + 2 d^2)^2}$, giving
$$
\frac{K\,s_{\min}}{\sqrt{v_{\max}}}
\;\ge\; \frac{K\cdot\frac{1}{6}(1 - \frac{3}{2 d^2})}{\sqrt{\frac{2 K d^2}{(K + 2 d^2)^2}}}
\;=\; \frac{K + 2 d^2}{6\sqrt{2}\,d^2}\!\left(1 - \frac{3}{2 d^2}\right)\sqrt{K}\,d
\;\ge\; \frac{1}{3\sqrt{2}}\!\left(1 - \frac{3}{2 d^2}\right)\sqrt{K}\,d,
$$
sharpening monotonically from $\frac{1}{3\sqrt{2}}\sqrt{K}\,d$ ($K \ll d^2$) to $\frac{1}{2\sqrt{2}}\,d^2$ at $K = d^2$ (note $\frac{d}{dc}\frac{\sqrt{c}}{2 + c} = \frac{2 - c}{2\sqrt{c}(2+c)^2} = 0$ at $c = 2$). For $K > d^2$, choosing $c = K/d^2 > 1$ gives $\bar r_k \succeq (2c)^{-1} I$, $s_{\min} \ge \frac{c}{2c(2c+1)}(1 - \frac{2}{d^2}) = \frac{1}{2(2c+1)}(1 - \frac{2}{d^2}) > 0$, and $v_{\max} \le \frac{1}{4}$ (as $t - t^2 \le \frac{1}{4}$ for all $t$), whence $\mathrm{SNR} \ge \frac{K}{2c + 1}(1 - \frac{2}{d^2}) \ge \frac{d^2}{3}(1 - \frac{2}{d^2})$. $\square$

*Exact Schur–Weyl evaluation at $K = d^2$, $c = 2$* (via Studziński's eigenvalues $\gamma_r(\lambda) = (\lambda_r + d - r - 1)/d$ with **0-indexed** $r \in \{0, \dots, d-1\}$; verified in [`checks/verify_milestone2.py`](../checks/verify_milestone2.py)):

| $d$ | $K = d^2$ | $\#(\lambda \vdash_d K)$ | $s_{\min}$ *(limit $1/6 = 0.16667$)* | $v_{\max}$ | $\mathrm{SNR}(M_{\mathrm{res}}^{(2)})$ | $\mathrm{SNR}/d^2$ *(limit $1/\sqrt{3} \approx 0.5774$)* | Worst $\mu \vdash_d K - 1$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| 2 | 4 | 3 | 0.150000 | 0.074074 | 2.2045 | 0.55114 | $(2, 1)$ |
| 3 | 9 | 12 | 0.161111 | 0.083045 | 5.0317 | 0.55907 | $(3, 3, 2)$ |
| 4 | 16 | 64 | 0.163899 | 0.082305 | 9.1408 | 0.57130 | $(4, 4, 4, 3)$ |
| 5 | 25 | 377 | 0.165000 | 0.080690 | 14.5216 | 0.58087 | $(5, 5, 5, 5, 4)$ |
| 6 | 36 | 2432 | 0.165549 | 0.083045 | 20.6810 | 0.57447 | $(6, 6, 6, 6, 6, 5)$ |

*(On the pre-$A$ branch $t = K$ at $(d = 2, K = 3)$, solving $(I + E)T^* = T^{(0)}$ for the $P_{\mathrm{adj}}$-projected resolvent witness via damped Richardson with $\eta = 0.4$ converges in 36 iterations to residual $5.25 \times 10^{-14}$ with `var_fix = 0.0533 == var_raw` and `||M_fix||_op = 0.2667 == ||M_res||_op` to 4 decimal places, while $s_{\min}$ decreases by 43% from $0.1231$ to $0.0695$.)*

<a id="5-4-open-obstacles"></a>
### 5.4 Remark: Open Obstacles to $N = \Theta(d^2/\sqrt{\varepsilon})$ and Higher $Q_\varepsilon(\mathcal S_d)$

Lifting the resolvent witness of Theorem C to a full two-sided adaptive `QC-CC(1, N)` lower bound $N = \Omega(d^2/\sqrt{\varepsilon})$ at $K = \Theta(d^2)$ faces three cleanly isolated open obstacles:

1. **Obstacle A (Cross-term `C5b` cancellation for $K = \Theta(d^2)$):** Our worst-case operator-norm bound $\|E\|_{\mathrm{causal}\to\mathrm{causal}} \le \frac{7 K_1}{\sqrt{d^2 - 1}}$ in (3.12) contracts only for $K_1 = O(d)$. Proving uniform invertibility, positive post-cancellation signal $s_{\min} = \Omega(1)$, and $O(K/d^2)$ variance control of $M_{\mathrm{res}}^{(2)} - \mathcal R_{\mathrm{causal}}^{(t)}(T^*)$ (or constructing a direct non-additive Woodbury annihilator) for $K = c_K d^2$ would immediately establish the optimal lower bound $\delta(R_{1,\mu}^{(1,K)}) = \Omega(K d^2 \mu^2)$ for the $K$-oracle diluted switch (matching `05` Proposition 7.2 for all $1 \le K \le d^2$).
2. **Obstacle B (Birthday collisions $R(\mathbf s) \ne \emptyset$ in single-oracle $B_{\vec y}$):** For $r = c_0 d^2$ and $K = c_K d^2$, almost every multinomial draw $\mathbf s$ contains $\Theta(c_K^2 d^2 / c_0)$ repeated unitaries ($\mathbb P(R(\mathbf s) = \emptyset) \approx e^{-c d^2}$), even though a $1 - O(c_K/c_0)$ fraction of the $K$ active slots remain singletons. Thus one cannot discard $R(\mathbf s) \ne \emptyset$ as in Theorem A and must incorporate repeated-slot subspaces $V_{R_\ell}$ inside the non-additive witness. *(This obstacle is absent for the $K$-oracle diluted switch $R_{1,\mu}^{(1,K)}[A; B_1, \dots, B_K]$.)*
3. **Obstacle C (Logarithmic factor in the $\mathcal E_S^c$ bad event):** In Lemma 3.2, $\mathbb P(\mathcal E_S^c)\,d^{2 K_1} \le 2 e^{2 K_1 \ln d - c_2 d^2}$ requires $K_1 \le c' d^2 / \ln d$ (which already reaches $N = \Omega(d^2/\sqrt{\varepsilon \ln d})$, only $\sqrt{\ln d}$ shy of exact $d^2/\sqrt{\varepsilon}$). Removing $\sqrt{\ln d}$ requires sharpening the $\mathcal E_S^c$ bound beyond deterministic $d|V_j^*\rangle\rangle\langle\langle V_j^*| \preceq d^2 I$ (e.g., via tail integration of $\|G_S\|_{\mathrm{op}}$ or hypercontractivity).
4. **Candidate Extension (Multi-Unitary General `QC-CC(M, N)` — Open):** Combining Theorem A's multi-unitary ensemble ($K_B = c_K d, K_A = 1$) with Theorem B's causal $V_0$ marginal dominance heuristically lowers the $V_0$ variance of $\hat S_B^{(t)}$ to $O(K/d^4 + K^2/d^5) = O(d^{-3})$ (while downward induction cancels cross terms of $\hat S_A^{(t)}$ to $O(K/d^4)$), pointing toward $MN = \Omega(d^{5/2}/\sqrt{\varepsilon})$ for large $M, N$ and $Q_\varepsilon(\mathcal S_d) = \Omega(\min(\varepsilon^{-1/2}, d^{5/4}\varepsilon^{-1/4}))$ — and symmetrically $K_A = K_B = c_K d$ toward $Q_\varepsilon(\mathcal S_d) = \Omega(\min(\varepsilon^{-1/2}, d^{3/2}\varepsilon^{-1/4}))$. Closing this requires a 3-block coupled tagged Neumann hierarchy cancelling $V_0 \times V_{S_k}$, $V_A \times V_{S_k}$, and $V_{B_j} \times V_{S_k}$ simultaneously plus the multi-slot spectral gap.

---

<a id="6-proved-vs-open-status-matrix"></a>
## 6. Proved vs. Open Status Matrix

All exact algebraic identities, symbolic rational derivations over $\mathbb Q(d)$, adversarial adaptive stopping-time comb causality tests, and Schur–Weyl resolvent evaluations are checked in [`checks/verify_milestone2.py`](../checks/verify_milestone2.py) (results recorded in [`evidence/validation_milestone2.json`](../evidence/validation_milestone2.json)).

| Claim | ID | Status | Scope / Key Formula |
| :--- | :---: | :---: | :--- |
| **Theorem A:** Zero-cutoff `QC-CC(1, N)` bound | `ASB-27` | **PROVED** | $N \ge c_*\min(1/\varepsilon,\; d^{3/2}/\sqrt{\varepsilon})$, **all** $d \ge 2$, $\varepsilon \in (0, 1/2)$ |
| **Corollary A.1:** 2-call weak random dilation | `ASB-27` | **PROVED** | Same bound in 2-slot adaptive comb half-diamond (tester) norm, **all** $d \ge 2$, $\varepsilon \in (0, 1/2)$ |
| **Lemma 3.1:** $\mathrm{SU}(d)$ moment dominance | `ASB-27` | **PROVED** | $\vert V^*\rangle\rangle\langle\langle V^*\vert^{\otimes n} \preceq d^{2n}\Lambda_n$, **all** $d \ge 2, n \ge 1$ (incl. $n > d$) |
| **Lemma 3.2:** Zero-$e^{-c_2 d^2}$ leakage | `ASB-27` | **PROVED** | $\mathbb E[\mathbf 1_{\mathrm{good}_0}\operatorname{Tr}\hat W_{\mathbf s,\perp\perp}] \le 4\varepsilon$, **all** $d \ge d_0, \varepsilon \in (0, 1/2)$ |
| **Lemma 3.3:** Tagged causal Neumann contraction | `ASB-27` | **PROVED** | $\Vert\mathcal A_m(\hat R_k^\dagger)\Vert_{\mathrm{op}} \le (d^2-1)^{-1/2}$, $\Vert E\Vert_{\mathrm{causal}} \le \frac{7 K_1}{\sqrt{d^2-1}}$ |
| **Theorem B & Cor. B.1:** General `QC-CC(M, N)` & $Q_\varepsilon(\mathcal S_d)$ | `ASB-28` | **PROVED** | $\frac{1}{MN} \le C(\frac{\sqrt\varepsilon}{d^2} + \frac{\sqrt\varepsilon}{d\sqrt M} + \frac{\sqrt\varepsilon}{d\sqrt N} + \varepsilon)$; $Q_\varepsilon(\mathcal S_d) \ge c\min(\varepsilon^{-1/2}, d\varepsilon^{-1/4})$; $\delta_{\mathrm{full}}(\lambda,\mu) \ge c\,d^4\lambda^2\mu^2$ ($\lambda,\mu \le d^{-2}$) |
| **Lemma 4.1–4.2:** Exact 3-term $F_3(d), c_i(d)$ & $O(d^{-4})$ variance | `ASB-28` | **PROVED** | Closed-form rational formulas over $\mathbb Q(d)$; $\det F_3(d) > 0 \iff d \ge 3$ |
| **Proposition C.1:** Additive 1-slot witness barrier | `ASB-29` | **PROVED** | Full 3-dim walled-Brauer proof: $\mathrm{SNR}(\sum_{j=1}^K L_B^{(j)}) = O(\min(\sqrt{K}\,d, d^{3/2}))$ |
| **Theorem C:** Exact Woodbury resolvent witness | `ASB-29` | **PROVED** | $\mathrm{SNR}(M_{\mathrm{res}}^{(2)}) \ge \frac{1}{3\sqrt 2}(1 - \frac{3}{2d^2})\sqrt{K}\,d$ ($\ge \frac{1}{2\sqrt 2}(1 - \frac{3}{2d^2})d^2$ at $K = d^2$) |
| `C5b` causal-comb output-test obstruction | `ASB-29` | **OPEN** | Omitted as theorem: candidate static-subspace $W_{\mathrm{adv}}$ is non-causal |
| Full `QC-CC(1, N)` $N = \Omega(d^2/\sqrt{\varepsilon})$ | — | **OPEN** | Requires Obstacles A, B, and C ([§5.4](#5-4-open-obstacles)) |
| $K$-oracle $R_{1,\mu}^{(1, d^2)}$ $\varepsilon = \Omega(d^4\mu^2)$ | — | **OPEN** | Requires Obstacle A (and Obstacle C for $\ln d$); no Birthday collisions |
| Multi-unitary $Q_\varepsilon(\mathcal S_d) = \Omega(d^{5/4}\varepsilon^{-1/4})$ / $d^{3/2}\varepsilon^{-1/4}$ | — | **OPEN** | Heuristic scaling; requires 3-block coupled Neumann hierarchy |
