# Zero-Certificate One-Pauli Precision Lower Bound, Diagonal-Slot Qubit SDPs, Unflagged Bernoulli-Factory Barriers, and One-Branch Universal dPBT Upper Bounds

> **Status:** Exploratory, self-contained analytical proofs (with exact zero-residual Gaussian-rational $\mathbb Q[i]$ checks) and certified primal–dual SDP benchmarks (covering **ASB-38**, **ASB-39**, **ASB-40**, and **ASB-41** in [RESULTS.md](../RESULTS.md)), cross-checked by [`checks/verify_milestone2.py`](../checks/verify_milestone2.py) (with summary artifact [`evidence/validation_milestone2.json`](../evidence/validation_milestone2.json)). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.**

---

## Contents

1. [Summary, Rigor Tags, and Conventions](#1-summary-and-conventions)
2. [Zero-Certificate 1-Pauli, 8-Pair Precision Lower Bound (`ASB-38`)](#2-one-pauli-lower-bound)
3. [Exact Diagonal-Slot Compression, $\mathrm{SU}(2)$ Pseudoreality, and Certified Qubit SDPs (`ASB-39`)](#3-diagonal-slot-compression-and-sdps)
4. [Unflagged Two-Stage Bernoulli Factory, Interior Exact Emulation, and $\mathrm{Cl}_1$ Powering Barrier (`ASB-40`)](#4-bernoulli-factory-and-barriers)
5. [One-Branch Asymmetric Universal dPBT and Known-Basis Schur Upper Bounds (`ASB-41`)](#5-one-branch-dpbt-and-schur)
6. [Literature Context, Open Problems, and Verification Reference](#6-literature-and-open-problems)

---

<a id="1-summary-and-conventions"></a>
## 1. Summary, Rigor Tags, and Conventions

This document investigates fixed-dimension qubit precision scaling $Q_\varepsilon(\mathcal S_2) \in [\Omega(\varepsilon^{-1/4}),\, O(\varepsilon^{-1/2})]$ and extends our new one-branch teleportation upper bounds to **all** dimensions $d \ge 2$. While the asymptotic exponent gap between $\varepsilon^{-1/4}$ and $\varepsilon^{-1/2}$ remains open, we establish four proved theorems — sharpening the precision lower-bound constants by **$4.30\times$–$5.63\times$** with zero computer certificate (`nnz = (1, 1, 4)`) and sharpening universal upper-bound query counts for **all $d \ge 2$** by factors of **$1.287\times$** and **$\sqrt{2}\times$** (including **`7/16 = 0.4375 < 1/2`** at $q = 2, d = 2$ inside fixed-split $\mathrm{QC\text{-}CC}(1, 1)$!) — alongside strictly certified finite-grid SDP separations showing alternating schedules `ABAB...` outperform single-slot `B^{q-2}AB` and full adaptive $\mathrm{QC\text{-}CC}(1, q-1)$.

### 1.1 Rigor Tags

- **`PROVED`** — complete self-contained analytical proof (plus exact zero-residual $\mathbb Q[i]$ / `Fraction` or literal Kraus checks where noted).
- **`CERTIFIED SDP`** — mathematically valid primal–dual SDP bracket `[LB, UB]` with independent full-space complex feasibility and eigenvalue projection (`LB` is a strict dual lower bound over **all** of $\mathbb D^2$ and hence $\mathrm{CPTP}_2^2$; `UB` is an exact full half-diamond upper bound on the stated finite test grid $T \subset \mathbb D^2$ via Lemma 1).
- **`EMPIRICAL`** — dense continuum sampling (`cont_max`, 3000–4000 points or Nelder–Mead search in $\mathbb D^2$) or finite-$q$ slope observation; **not** a global analytic supremum over continuous $\mathbb D^2$ or a proved asymptotic exponent.
- **`CONDITIONAL BARRIER` / `OPEN`** — structural obstruction or unresolved conjecture.

### 1.2 Master Result Table

| ID | Result | Headline Statement | Status | Sec. |
| :--- | :--- | :--- | :---: | :---: |
| **ASB-38** | **Thm. 1** (1-Pauli, 8-pair LB) | Zero computer certificate, `nnz = (1, 1, 4)`, $M_{AB} = -YZYII$, $M_{BA} = +YYZII$ on 8 ordered pairs: as $\min(M,N)\to\infty$, $MN\sqrt{\varepsilon} \ge 0.11327445$ (**$4.30\times$** `ASB-14`, **$5.63\times$** `ASB-24`); unconditionally as $\varepsilon\to 0$, $q_{\mathrm{fix}}\varepsilon^{1/4} \ge 0.67312541$, $q_{\mathrm{var}}\varepsilon^{1/4} \ge 0.33656270$; $M=1: N\sqrt{\varepsilon} \ge 0.16707533$ (**$3.87\times$** `ASB-14`, **$5.07\times$** `ASB-24`). Full strictly truncated non-asymptotic rational table for all $\varepsilon \in (0, 1/2)$ | **`PROVED`** *(exact $\mathbb Q[i]$)* | [§2.1–2.2](#21-theorem-1) |
| **ASB-38** | **Cor. 1.1** (3-gate threshold) | $\{I, R_X(\pm\pi/2)\} \times \{I, S, S^\dagger\}$ (no $X, Z$) forbids exact simulation for all finite $(M, N)$: gap $\gamma_0^{(3\times 3)} = 4/9$, $MN\sqrt{\varepsilon} \ge 0.06122823$ ($w_0 = 2/5$), `0.06640662` ($w_0 = \frac{5-\sqrt{17}}{2}$) | **`PROVED`** *(exact $\mathbb Q[i]$)* | [§2.3](#23-corollary-1-1) |
| **ASB-38** | **Cor. 1.2** (all-$d > 2$ transfer) | Single-block pinching gives zero $d$-loss in **half-diamond norm** (4-unitary; 2-unitary for $M=1$); block replication on $|\Phi_d^+\rangle$ gives **pure 2-unitary** mixtures for **even $d$** (zero loss) and **4-unitary** pinched mixtures for **odd $d$** ($\varepsilon < \frac{d-1}{2d}$, penalty $\frac{d}{d-1}$) | **`PROVED`** | [§2.4](#24-corollary-1-2) |
| **ASB-39** | **Prop. 1 & Lem. 1** | Exact iff diagonal-slot compression $2^{2q+3} \to 2^{q+3}$ for fixed-order and adaptive $\mathrm{QC\text{-}CC}(M,N)$ on $X$-Schur $\times$ $Z$-Schur. $\mathrm{SU}(2)$ pseudoreality gives exact pointwise $\frac{1}{2}\|\Delta\|_\diamond = \mathrm{TD}(J_{\mathrm{state}}(\Delta))$ for **$\mathcal S_+$ (2D qubit input $P$)** on every unital qubit pair *(false on 4D full-control $\mathcal S_2$: `1.2803×` counterexample!)* | **`PROVED`** | [§3.1–3.2](#31-xz-schur-family) |
| **ASB-39** | **SDP Study & $H_{XZ}^\perp$ Ablation** | Certified finite-grid separations: `ABAB < BBAB` ($q=4, T=64$), `mix(ABAB,BABA) < QC-CC(1,3)` ($q=4, T=64$), `BABAB < BBBAB` ($q=5, T=49$), `ABABAB < BBBBAB` ($q=6, T=49$; note continuous $\mathbb D^2$ search finds `0.009531 > 0.009472` on $T=49$ primal). Corrected **full-disk $\mathbb D^2$** zero-leakage ablation confirms `~1/q^2` collapse with strict ordering **`ABAB < BBAB < BBBA`** | **`CERTIFIED SDP`** *(slopes: `EMPIRICAL`)* | [§3.3–3.6](#33-fixed-order-sdps) |
| **ASB-40** | **Thm. 2, Prop. 2.1, Cor. 2.2** | Unflagged **two-stage classically adaptive** Bernoulli factory: $N \le \lceil\frac{53.08}{p}\ln\frac{2}{\varepsilon}\rceil + 1$ calls (sharp `46.885/p`). Exact finite-$N$ interior simulation of $\mathcal S_2[A, B_{r e^{i\phi}}]$ in $N = 2\lceil\frac{2(2-r^2)}{(1-r)r^2}\rceil$ calls ($N=4$ optimal Holevo at $r=0.5$). Repaired $\mathrm{Cl}_1$ dyadic sequential powering ($k = \max(1, \lfloor 1/(2x)\rfloor)$, gap $\ge 0.3344$, cross-$x \ge 0.1239$) | **`PROVED`** / **`CONDITIONAL BARRIER`** | [§4](#4-bernoulli-factory-and-barriers) |
| **ASB-41** | **Thms. 3 & 4** (1-branch dPBT & Schur) | Exact coherent port-sharing gives universal full half-diamond savings for **all $d \ge 2$**: `0.603553 e_N` fixed-split $\mathcal S_+$ (`1.287×` fewer queries) and `0.5 e_N` 50/50 variable-split full $\mathcal S_d$ (**$\sqrt{2}\times$** fewer queries); **`7/16 = 0.4375 < 1/2`** at $q=2, d=2$ (lies in **fixed-split `QC-CC(1,1)`**!); beats `ASB-23`'s $\mathcal M_N$ for every $q \ge 2$. Schur $N = (d-1)(M-1)$ ($M \ge 2$) saves $d$ queries | **`PROVED`** | [§5](#5-one-branch-dpbt-and-schur) |

### 1.3 Conventions

Conventions match [05-precision-and-joint-lower-bounds.md](05-precision-and-joint-lower-bounds.md) and [07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md): half trace distance $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$, half diamond distance $\frac{1}{2}\|\mathcal E - \mathcal F\|_\diamond$, normalized Choi state $J_{\mathrm{state}}(\Phi) := (\mathrm{id}_d \otimes \Phi)(|\Phi_d^+\rangle\langle\Phi_d^+|)$, unnormalized Choi matrix $J_{\mathrm{un}}(\Phi) := d\, J_{\mathrm{state}}(\Phi)$, normalized vectorization $|M\rangle_{PT} := d^{-1/2}\sum_{p,t} M_{tp}|p\rangle_P|t\rangle_T$, standard rotation $R_X(\theta) := e^{-i\theta X/2} = H\,\mathrm{diag}(e^{-i\theta/2}, e^{+i\theta/2})\,H$, phase gate $S := \mathrm{diag}(1, i)$, fixed-$|+\rangle$-control switch $\mathcal S_+[A, B](\rho) := \mathcal S_d[A, B](|+\rangle\langle +|_C \otimes \rho)$ (input $P \cong \mathbb C^d$, output $F = C \otimes T \cong \mathbb C^{2d}$), and full-control switch $\mathcal S_d[A, B]$ (input $C \otimes T \cong \mathbb C^{2d}$).

---

<a id="2-one-pauli-lower-bound"></a>
## 2. Zero-Certificate 1-Pauli, 8-Pair Precision Lower Bound (`ASB-38`)

We first derive our self-contained precision lower bound using only **8 ordered pairs** of qubit gates and a pair of single-term Pauli causal witnesses ($M_{AB} = -YZYII$, $M_{BA} = +YYZII$; sparsity `nnz = (1, 1, 4)`), invoking the diagonal-slot compression proved in [Proposition 1](#prop-1) below.

<a id="21-theorem-1"></a>
### 2.1 Theorem 1 (1-Pauli, 8-Pair Precision Lower Bound — `PROVED`)

> **Theorem 1 (Zero-Certificate, 1-Pauli Precision Lower Bound).**
> *Restrict $A$ to $X$-diagonal rank-$\le 2$ mixtures $A_x^{(U)} = (1 - x)\mathrm{id}_2 + x\mathrm{Ad}_U$ and $B$ to $Z$-diagonal rank-$\le 2$ mixtures $B_y^{(V)} = (1 - y)\mathrm{id}_2 + y\mathrm{Ad}_V$ drawn from **only 8 ordered pairs** $(U, V)$:*
> - ***4 Pauli pairs (leakage):*** $\{(I, I),\; (I, Z),\; (X, I),\; (X, Z)\}$;
> - ***4 quadrant pairs (signal):*** $\{(R_X(+\tfrac{\pi}{2}), S),\; (R_X(+\tfrac{\pi}{2}), S^\dagger),\; (R_X(-\tfrac{\pi}{2}), S),\; (R_X(-\tfrac{\pi}{2}), S^\dagger)\}$.
>
> *Let $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ simulate $\mathcal S_+[A, B]$ to trace-distance error $\le \varepsilon \in (0, 1/2)$ on $|\Phi_2^+\rangle$ (a fortiori half-diamond error $\le \varepsilon$) on all such $(A_x^{(U)}, B_y^{(V)})$ with $x, y \in [0, 1]$. (Comparing $(I, I)$ vs. $(X, I)$ gives $\mathrm{TD} = 1 > 2\varepsilon$, forcing $M, N \ge 1$ automatically.) Then:*
> 1. *(Exact impossibility)* $\varepsilon = 0$ is impossible for every finite $(M, N) \in \mathbb Z_{\ge 1}^2$.
> 2. *(General $(M, N)$, non-asymptotic)* For all $M, N \ge 1$ and all $\varepsilon \in (0, 1/2)$,
>    $$\frac{1}{MN} \;\le\; \big(e + 2\sqrt{e} + 2\big)\sqrt{\varepsilon} \;+\; 3e\,\varepsilon \;+\; 16\,MN\,\varepsilon. \tag{1}$$
>    *As $\min(M, N) \to \infty$, the $\sqrt{\varepsilon}$ coefficient sharpens to $(\sqrt{e} + 1)^2 = e + 2\sqrt{e} + 1$.*
> 3. *(Two-sided single-slot $M = 1$, pure unitary $A$)* For all $N \ge 1$ and all $\varepsilon \in (0, 1/2)$,
>    $$\frac{1}{N} \;\le\; \big(\sqrt{e} + 3\big)\sqrt{\varepsilon} \;+\; 6\sqrt{e}\,\varepsilon \;+\; 8\,N\,\varepsilon. \tag{2}$$

**Proof (exact over $\mathbb Q[i]$, zero floating-point arithmetic).**

- **Step 1 (Binomial degree-$(1,1)$ reduction):** Parameterize $U(p_a) := H\,\mathrm{diag}(1, p_a)\,H$ and $V(p_b) := \mathrm{diag}(1, p_b)$ for $p_a, p_b \in \{1, -1, i, -i\}$ (so $p_a = \pm i$ corresponds to $e^{\pm i\pi/4} R_X(\pm\pi/2)$ and $p_b = \pm i$ to $S^{\pm 1}$). By the leaf-padded Bernstein expansion ([05-precision-and-joint-lower-bounds.md](05-precision-and-joint-lower-bounds.md), §2.1),
  $$\mathcal Q\big[A_x^{(U)}, B_y^{(V)}\big] \;=\; \sum_{a=0}^M \sum_{b=0}^N B_{M,a}(x)\, B_{N,b}(y)\, \bar{\mathcal Q}_{a,b}[U, V], \qquad B_{M,a}(x) := \binom{M}{a} x^a (1-x)^{M-a},$$
  where $\bar{\mathcal Q}_{1,1} \in \mathrm{QC\text{-}CC}(1,1)$ uniformly averages over placing $U$ in one of the $M$ $A$-slots, $V$ in one of the $N$ $B$-slots, and $\mathrm{id}_2$ elsewhere. By [Proposition 1](#prop-1) (applied with $A$-slot rotated by $H$), $\bar{\mathcal Q}_{1,1}$ compresses to $W = W_{AB} + W_{BA} \succeq 0$ on the 32-dimensional space $(P, a, b, C, T)$ with $\operatorname{Tr}[W] = 2$, $W_{AB} \succeq 0$ ($A \prec B$), $W_{BA} \succeq 0$ ($B \prec A$), and link product $J_{\mathrm{un}}(\bar{\mathcal Q}_{1,1}[U(p_a), V(p_b)]) = L(p_a, p_b)\, W\, L(p_a, p_b)^\dagger$, where
  $$\big(L(p_a, p_b)\psi\big)_{p,c,t} \;:=\; \sum_{a,b \in \{0,1\}} p_a^a\, p_b^b\, \psi_{p,a,b,c,t}.$$

- **Step 2 (32-element orthonormal basis and exact 9-dimensional kernel $V_{XZ}$):** Work in the orthonormal basis $\mathcal B_{32} := \{\pm_C |B\rangle_{PT} |u_a v_b\rangle_{ab}\}$ of $(P, a, b, C, T)$, with $\pm_C \in \{|+\rangle, |-\rangle\}$, $B \in \{I, X, Z, iY\}$, and $u_a, v_b \in \{|+\rangle, |-\rangle\}$ (every entry of $4\mathcal B_{32}$ is in $\{0, \pm 1, \pm i\}$). Partition $\mathcal B_{32} = V_{XZ} \sqcup V_{XZ}^\perp$ where $\dim V_{XZ} = 9$:
  $$V_{XZ} \;:=\; \mathrm{span}\big\{\,+|I\rangle|++\rangle,\; +|I\rangle|+-\rangle,\; +|I\rangle|-+\rangle,\; +|I\rangle|--\rangle,\; +|X\rangle|-+\rangle,\; +|X\rangle|--\rangle,\; +|Z\rangle|+-\rangle,\; +|Z\rangle|--\rangle,\; -|iY\rangle|--\rangle\,\big\}.$$
  The ideal switch vector $|v_{\mathrm{sw}}\rangle := \frac{1}{\sqrt 2}(+|I\rangle|++\rangle + +|X\rangle|-+\rangle + +|Z\rangle|+-\rangle + -|iY\rangle|--\rangle) \in V_{XZ}$ has $\|v_{\mathrm{sw}}\|^2 = 2$ and satisfies $L(p_a, p_b)|v_{\mathrm{sw}}\rangle = |S_+[U(p_a), V(p_b)]\rangle$ identically.

- **Step 3 (Exact diagonal Pauli leakage operators):** For each of the 4 Pauli pairs $(u, v) \in \{+1, -1\}^2$ (writing $s_u = +$ if $u = 1$ else $-$), $L(u, v) = 2\langle s_u s_v|_{ab} \otimes I_{PCT}$, so $L(u, v)^\dagger L(u, v) = 4|s_u s_v\rangle\langle s_u s_v|_{ab} \otimes I_{PCT}$. Putting $W_{s_u s_v} := \langle s_u s_v|_{ab} W |s_u s_v\rangle_{ab}$, trace preservation $\operatorname{Tr}[J_{\mathrm{un}}(\bar{\mathcal Q}_{1,1}[U(u), V(v)])] = 2$ yields $\operatorname{Tr}[W_{s_u s_v}] = \frac{1}{2}$ for all $(u, v) \in \{+1, -1\}^2$. For any $x, y \in [0, 1]$, the ideal state $J_{\mathrm{state}}(\mathcal S_+[A_x^{(U(u))}, B_y^{(V(v))}])$ is supported strictly inside $\mathcal H_{uv} \subset \mathbb C^8$ spanned by: $\{+|I\rangle\}$ for $(+,+)$; $\{+|I\rangle, +|Z\rangle\}$ for $(+,-)$; $\{+|I\rangle, +|X\rangle\}$ for $(-,+)$; and $\{+|I\rangle, +|X\rangle, +|Z\rangle, -|iY\rangle\}$ for $(-,-)$. Thus $\bigoplus_{u,v} \mathcal H_{uv} \otimes |s_u s_v\rangle = V_{XZ}$ **exactly**. Put $P_\perp^{s_u s_v} := I_8 - \Pi_{\mathcal H_{uv}}$. Since $\bar{\mathcal Q}_{a,b} \succeq 0$ and $\operatorname{Tr}[P_\perp^{s_u s_v} J_{\mathrm{state}}(\mathcal Q[A_x, B_y])] \le \varepsilon$ (with $0^0 := 1$ for edge cases $M = 1$ or $N = 1$):
  - $(+,+)$ at $(x, y) = (0, 0)$: $\bar{\mathcal Q}_{a,b}[I, I]$ is independent of $(a, b)$, giving $c_{++} = 1$;
  - $(+,-)$ at $(x, y) = (0, 1/N)$: $B_{N,1}(1/N) = (1 - 1/N)^{N-1} \ge e^{-1}$, giving $c_{+-} = e$;
  - $(-,+)$ at $(x, y) = (1/M, 0)$: $c_{-+} = e$ (for **$M = 1$**, pure $x = 1$ gives $B_{1,1}(1) = 1 \implies c_{-+} = 1$);
  - $(-,-)$ at $(x, y) = (1/M, 1/N)$: $c_{--} = e^2$ (for **$M = 1$**, $(1, 1/N)$ gives $c_{--} = e$).
  Since $J_{\mathrm{un}} = 2 J_{\mathrm{state}}$, $4\operatorname{Tr}[P_\perp^{s_u s_v} W_{s_u s_v}] \le 2 c_{uv} \varepsilon$, i.e.,
  $$\operatorname{Tr}\!\big[P_\perp^{s_u s_v} W_{s_u s_v}\big] \;\le\; \frac{c_{uv}}{2}\,\varepsilon \qquad \forall\, (u, v) \in \{+1, -1\}^2.$$

- **Step 4 (Single-Pauli causal witnesses & 4-point signal operator):** On wire order $(P, a, b, C, T)$, define
  $$M_{AB} := -Y_P Z_a Y_b I_C I_T, \qquad M_{BA} := +Y_P Y_a Z_b I_C I_T,$$
  $$M_G := \frac{1}{4}\big(X_P Y_a Y_b I_C Z_T + X_P Y_a Y_b X_C Z_T + Z_P Y_a Y_b I_C X_T + Z_P Y_a Y_b X_C X_T\big) = Y_a Y_b \otimes O_{\mathrm{out}},$$
  where $O_{\mathrm{out}} := |+\rangle\langle +|_C \otimes \frac{X_P Z_T + Z_P X_T}{2}$ has spectrum $\{-1, 0^6, +1\}$.
  1. *Causal annihilation:* For any $W_{AB}$ ($A \prec B$), [Proposition 1](#prop-1)(2) ($k = 2$) guarantees $\operatorname{Tr}_{CT}(W_{AB})$ is diagonal in the computational basis on wire $b$. Since $Y_b$ is purely off-diagonal on $b$, $\operatorname{Tr}[M_{AB} W_{AB}] = -\operatorname{Tr}[(Y_P Z_a Y_b)\operatorname{Tr}_{CT}(W_{AB})] = 0$. Symmetrically, $\operatorname{Tr}_{CT}(W_{BA})$ is diagonal on wire $a$, so $\operatorname{Tr}[M_{BA} W_{BA}] = 0$. *(This holds even when $\operatorname{Tr}_{\neg P}(W_{AB})$ is a non-scalar complex matrix, covering all adaptive $\mathrm{QC\text{-}CC}(1,1)$ combs.)*
  2. *4-point signal expansion:* Because $\frac{1}{4}\sum_{s_a, s_b \in \{\pm 1\}} s_a s_b \begin{pmatrix}1 & s_a i\\ -s_a i & 1\end{pmatrix}^\top \otimes \begin{pmatrix}1 & s_b i\\ -s_b i & 1\end{pmatrix}^\top = (-Y_a)\otimes(-Y_b) = Y_a \otimes Y_b$,
     $$M_G \;=\; \frac{1}{4}\sum_{s_a, s_b \in \{\pm 1\}} s_a s_b\, L(s_a i, s_b i)^\dagger O_{\mathrm{out}} L(s_a i, s_b i), \qquad \operatorname{Tr}[M_G |v_{\mathrm{sw}}\rangle\langle v_{\mathrm{sw}}|] = 1.$$
  3. *Exact vanishing on $V_{XZ}$ & disjoint integer matching:* For $D_{AB} := M_G - M_{AB}$ and $D_{BA} := M_G - M_{BA}$, expressing all three operators in $\mathcal B_{32}$ gives **$P_{V_{XZ}} D_{AB} P_{V_{XZ}} = P_{V_{XZ}} D_{BA} P_{V_{XZ}} = 0$** (on $V_{XZ}$, all three equal $|+|X\rangle|-+\rangle\langle +|Z|\langle +-| + \mathrm{h.c.}$). All 15 nonzero unordered basis pairs of $D_{AB}$ and $D_{BA}$ in $\mathcal B_{32}$ form a **vertex-disjoint matching** with exact integer coefficients:

  | Block | Nonzero unordered pairs in $\mathcal B_{32}$ (coeff in $D_{AB}$ / coeff in $D_{BA}$) | Sector pair |
  | :--- | :--- | :---: |
  | $V_{XZ} \times V_{XZ}^\perp$ | $(+|I\rangle|++\rangle,\, +|iY\rangle|--\rangle): +1 / -1$ | $++ \leftrightarrow --$ |
  | $V_{XZ} \times V_{XZ}^\perp$ | $(+|I\rangle|+-\rangle,\, +|iY\rangle|-+\rangle): -1 / -1$ | $+- \leftrightarrow -+$ |
  | $V_{XZ} \times V_{XZ}^\perp$ | $(+|I\rangle|-+\rangle,\, +|iY\rangle|+-\rangle): +1 / +1$ | $-+ \leftrightarrow +-$ |
  | $V_{XZ} \times V_{XZ}^\perp$ | $(+|I\rangle|--\rangle,\, +|iY\rangle|++\rangle): -1 / +1$ | $-- \leftrightarrow ++$ |
  | $V_{XZ} \times V_{XZ}^\perp$ | $(+|Z\rangle|--\rangle,\, +|X\rangle|++\rangle): -2 / 0$ &nbsp;and&nbsp; $(+|X\rangle|--\rangle,\, +|Z\rangle|++\rangle): 0 / -2$ | $-- \leftrightarrow ++$ |
  | $V_{XZ} \times V_{XZ}^\perp$ | $(-|iY\rangle|--\rangle,\, -|I\rangle|++\rangle): +1 / -1$ | $-- \leftrightarrow ++$ |
  | $V_{XZ}^\perp \times V_{XZ}^\perp$ | $(+|X\rangle|+-\rangle,\, +|Z\rangle|-+\rangle): +2 / +2$ | $+- \leftrightarrow -+$ |
  | $V_{XZ}^\perp \times V_{XZ}^\perp$ | $(-|I\rangle|+-\rangle,\, -|iY\rangle|-+\rangle): -1/-1$, $(-|I\rangle|-+\rangle,\, -|iY\rangle|+-\rangle): +1/+1$ | $+- \leftrightarrow -+$ |
  | $V_{XZ}^\perp \times V_{XZ}^\perp$ | $(-|X\rangle|+-\rangle,\, -|Z\rangle|-+\rangle): +1/+1$, $(-|X\rangle|-+\rangle,\, -|Z\rangle|+-\rangle): -1/-1$ | $+- \leftrightarrow -+$ |
  | $V_{XZ}^\perp \times V_{XZ}^\perp$ | $(-|I\rangle|--\rangle,\, -|iY\rangle|++\rangle): -1/+1$, $(-|X\rangle|++\rangle,\, -|Z\rangle|--\rangle): -1/+1$, $(-|X\rangle|--\rangle,\, -|Z\rangle|++\rangle): +1/-1$ | $++ \leftrightarrow --$ |

- **Step 5 (Cauchy–Schwarz on $\operatorname{Tr}[M_G W] = \operatorname{Tr}[D_{AB} W_{AB}] + \operatorname{Tr}[D_{BA} W_{BA}]$):** For any PSD matrix $X$, $2|\operatorname{Re} X_{ij}| \le 2\sqrt{X_{ii} X_{jj}}$; by the triangle inequality and $\sqrt{a_1 b_1} + \sqrt{a_2 b_2} \le \sqrt{(a_1 + a_2)(b_1 + b_2)}$, every shared pair (even with opposite signs in $D_{AB}, D_{BA}$) reduces to $W = W_{AB} + W_{BA}$, and for the two exclusive pairs $(W_{AB})_{ii} \le W_{ii}$, $(W_{BA})_{ii} \le W_{ii}$:
  - First three $V \times V^\perp$ rows ($U_0, U_1, U_2 \le \frac{1}{2}$): $2\sqrt{\frac{1}{2}\cdot\frac{c_{--}\varepsilon}{2}} + 2\sqrt{\frac{1}{2}\cdot\frac{c_{-+}\varepsilon}{2}} + 2\sqrt{\frac{1}{2}\cdot\frac{c_{+-}\varepsilon}{2}} = (\sqrt{c_{--}} + \sqrt{c_{-+}} + \sqrt{c_{+-}})\sqrt{\varepsilon}$.
  - Last three $V \times V^\perp$ rows pair 4 distinct vectors in $W_{--}$ ($U_3 + U_{5,AB} + U_{5,BA} + U_6 \le \operatorname{Tr}[W_{--}] = \frac{1}{2}$) with 4 distinct vectors in $P_\perp^{++} W_{++}$ ($V_3 + V_{5,AB} + V_{5,BA} + V_6 \le \frac{c_{++}\varepsilon}{2} = \frac{\varepsilon}{2}$). By Cauchy–Schwarz,
    $$2\big(\sqrt{U_3 V_3} + 2\sqrt{U_{5,AB} V_{5,AB}} + 2\sqrt{U_{5,BA} V_{5,BA}} + \sqrt{U_6 V_6}\big) \;\le\; 2\sqrt{\tfrac{1}{2}}\sqrt{4\cdot\tfrac{\varepsilon}{2}} \;=\; 2\sqrt{\varepsilon}.$$
    *(Sharp asymptotic $\min(M, N) \to \infty$: at $(X, Z)$ with $x = 1/M, y = 1/N$, the ideal weights of $+|Z\rangle, +|X\rangle, -|iY\rangle$ are $(1-x)y \le 1/N$, $x(1-y) \le 1/M$, and $xy = 1/(MN)$, so $U_{5,AB} \le \frac{e^2}{2}(\frac{1}{N}+\varepsilon)$, $U_{5,BA} \le \frac{e^2}{2}(\frac{1}{M}+\varepsilon)$, and $U_6 \le \frac{e^2}{2}(\frac{1}{MN}+\varepsilon)$, leaving only $2\sqrt{U_3 V_3} \le 1\cdot\sqrt{\varepsilon}$ — sharpening $2\sqrt{\varepsilon} \to \sqrt{\varepsilon}$.)*
  - $V^\perp \times V^\perp$ rows: in $+- \leftrightarrow -+$ all 10 endpoints are distinct with $\max|c| = 2$, giving $\le 4\sqrt{\frac{c_{+-}\varepsilon}{2}\cdot\frac{c_{-+}\varepsilon}{2}} = 2\sqrt{c_{+-}c_{-+}}\,\varepsilon$; in $++ \leftrightarrow --$ all 6 endpoints are distinct with $\max|c| = 1$, giving $\le \sqrt{c_{++}c_{--}}\,\varepsilon$.
  Summing gives $|\operatorname{Tr}[M_G W]| \le (e + 2\sqrt{e} + 2)\sqrt{\varepsilon} + 3e\,\varepsilon$.

  For **$M = 1$** ($x = 1$, pure unitary $A$): at $(X, I)$ with $x = 1$, $+|I\rangle$ has zero ideal weight, so $U_2 \le \frac{\varepsilon}{2}$; at $(X, Z)$ with $(x, y) = (1, 1/N)$, both $+|I\rangle$ and $+|Z\rangle$ have zero ideal weight, so $U_3 + U_{5,AB} \le \frac{e}{2}\varepsilon$. Hence row 3 contributes $\sqrt{e}\,\varepsilon$; grouping $(U_3, U_{5,AB})$ gives $2\sqrt{\frac{e\varepsilon}{2}}\sqrt{4\cdot\frac{\varepsilon}{2}} = 2\sqrt{e}\,\varepsilon$; grouping $(U_{5,BA}, U_6)$ gives $2\sqrt{\varepsilon}$; and $V^\perp \times V^\perp$ gives $3\sqrt{e}\,\varepsilon$. Total: $|\operatorname{Tr}[M_G W]| \le (\sqrt{e} + 3)\sqrt{\varepsilon} + 6\sqrt{e}\,\varepsilon$.

- **Step 6 (Exact Markov inequality — zero lower-order terms):** Define the bidegree-$(M, N)$ polynomial on $[0, 1]^2$
  $$r(x, y) \;:=\; \frac{1}{4}\sum_{s_a, s_b \in \{\pm 1\}} s_a s_b \operatorname{Tr}\!\Big[O_{\mathrm{out}}\,\Big(J_{\mathrm{un}}\big(\mathcal Q[A_x^{(s_a)}, B_y^{(s_b)}]\big) - J_{\mathrm{un}}\big(\mathcal S_+[A_x^{(s_a)}, B_y^{(s_b)}]\big)\Big)\Big].$$
  Because $O_{\mathrm{out}}$ has spectrum in $[-1, 1]$ and $J_{\mathrm{un}} = 2 J_{\mathrm{state}}$ is trace-2, $|r(x, y)| \le 2(\lambda_{\max} - \lambda_{\min})\varepsilon = 4\varepsilon$ for all $(x, y) \in [0, 1]^2$. Since $A_0^{(+)} = A_0^{(-)} = \mathrm{id}_2$ and $B_0^{(+)} = B_0^{(-)} = \mathrm{id}_2$, all $(0, b)$ and $(a, 0)$ terms cancel over $s_a, s_b$, giving ideal polynomial $r_{\mathrm{id}}(x, y) = xy$ and $\partial_x\partial_y r(0, 0) = MN\operatorname{Tr}[M_G W] - 1$. Applying Markov's inequality on $[0, 1]$ ($|p'(t)| \le 2(\deg p)^2 \sup_{[0,1]}|p|$) twice gives $|\partial_x\partial_y r(0, 0)| \le 4 M^2 N^2 (4\varepsilon) = 16 M^2 N^2 \varepsilon$, i.e., $\frac{1}{MN} \le |\operatorname{Tr}[M_G W]| + 16 MN\varepsilon$. At $M = 1$, $r(1, y)$ has degree $N$ in $y$ with $\partial_y r(1, 0) = N\operatorname{Tr}[M_G W] - 1$, giving $|\partial_y r(1, 0)| \le 2 N^2(4\varepsilon) = 8 N^2 \varepsilon$, i.e., $\frac{1}{N} \le |\operatorname{Tr}[M_G W]| + 8 N\varepsilon$. Combining with Step 5 gives (1)–(2) (and $\varepsilon = 0 \implies \frac{1}{MN} \le 0$, contradiction). $\square$

<a id="22-rational-table"></a>
### 2.2 Strictly Truncated Rational Lower-Bound Table

Solving $a_3 X^2 + (a_1 + a_2\sqrt{\varepsilon}) X \ge 1$ using the strict rational upper bounds:
- General $(M, N)$ simple: $a_1 = e + 2\sqrt{e} + 2 \le 8.0157243699$, $a_2 = 3e \le 8.1548454854$, $a_3 = 16$ (asymptotic sharp as $\min(M, N) \to \infty$: $a_1 = (\sqrt{e}+1)^2 \le 7.0157243699$).
- Single-slot $M = 1$: $a_1 = \sqrt{e} + 3 \le 4.6487212708$ (exact `4.648721270700128...`), $a_2 = 6\sqrt{e} \le 9.8923276243$ (exact `9.892327624200769...`), $a_3 = 8$.

**Every single one of the 28 printed 8-digit entries below is strictly truncated (rounded DOWN, `floor(x * 10^8) / 10^8`)** and independently checked at 50-digit precision (`mpmath` / exact `Fraction`):

| Regime (`Theorem 1`, zero computer cert!) | $MN\sqrt{\varepsilon} \ge$ | $q_{\mathrm{fix}}\,\varepsilon^{1/4} \ge$ | $q_{\mathrm{var}}\,\varepsilon^{1/4} \ge$ | $M = 1:\; N\sqrt{\varepsilon} \ge$ |
| :--- | :---: | :---: | :---: | :---: |
| **Asymptotic ($\min(M, N) \to \infty$)**$^*$ | **`0.11327445`** | **`0.67312541`** | **`0.33656270`** | **`0.16707533`** |
| **Asymptotic (simple non-asymp. formula)** | `0.10340963` | `0.64314737` | `0.32157368` | `0.16707533` |
| **All $\varepsilon \in (0, 10^{-6}]$** | `0.10333521` | `0.64291591` | `0.32145795` | `0.16684985` |
| **All $\varepsilon \in (0, 10^{-4}]$** | `0.10266955` | `0.64084180` | `0.32042090` | `0.16484277` |
| **All $\varepsilon \in (0, 10^{-2}]$** | `0.09639866` | `0.62096269` | `0.31048134` | `0.14679329` |
| **All $\varepsilon \in (0, 1/4]$** | `0.07520791` | `0.54848121` | `0.27424060` | `0.09646369` |
| **All $\varepsilon \in (0, 1/2)$** | **`0.06729987`** | **`0.51884438`** | **`0.25942219`** | **`0.08133812`** |
| *Prior `ASB-14` (`proofs/05`, `nnz=(110,110,536)`)* | *0.02634969* | *0.32465* | *0.16233* | *0.04312375* |
| *Prior `ASB-24` (`proofs/07`, `nnz=(6,8,32)`)* | *0.02012284* | *0.28371* | *0.14186* | *0.03297602* |
| **Improvement over `ASB-14` / `ASB-24`** | **`4.30×` / `5.63×`** | **`2.07×` / `2.37×`** | **`2.07×` / `2.37×`** | **`3.87×` / `5.07×`** |

*$^*$Exact 12-digit roots for the sharp asymptotic row: `MN = 0.113274456042...`, `q_fix = 2 sqrt(MN) = 0.673125414887...`, `q_var = sqrt(MN) = 0.336562707444...`, `M=1: 0.167075334434...`. Note the sharp `MN` constant `0.11327445` requires $\min(M, N) \to \infty$ (for fixed $M = 2$, $\varepsilon \to 0$, $1/M$ does not vanish and the simple constant `0.10340963` applies); however, `q_fix` and `q_var` hold **unconditionally** as $\varepsilon \to 0$, because any fixed $M = O(1)$ incurs $q = M + N = \Omega(\varepsilon^{-1/2}) \gg \varepsilon^{-1/4}$. For variable-split mixtures with $m_h + n_h \le q_{\mathrm{var}}$, padding unused slots embeds into $\mathrm{QC\text{-}CC}(q_{\mathrm{var}}, q_{\mathrm{var}})$. At $M = 1$, the gap to standard qubit dPBT $\pi/\sqrt{\varepsilon}$ drops from $72.85\times$ to **$18.80\times$** (**$14.61\times$** to Theorem 3's one-branch dPBT $2.44066/\sqrt{\varepsilon}$), and to qubit known-basis Schur $\frac{\pi}{2\sqrt{\varepsilon}}$ is **$9.40\times$** (**$7.30\times$** vs. Theorem 4's one-branch Schur $1.22033/\sqrt{\varepsilon}$).*

<a id="23-corollary-1-1"></a>
### 2.3 Corollary 1.1: Sharp 3-Gate-Per-Axis Threshold & Spectral Gaps (`PROVED`)

[07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) (§4.3) left open how small a symmetric two-axis gate set suffices for impossibility (given $\{I, X\} \times \{I, S, Z\}$ has zero residual). Even **3 gates per axis — omitting both $X$ and $Z$** — suffices:

> **Corollary 1.1 (3-Gate-Per-Axis Exact Impossibility & Precision Bound).**
> *Restrict $(U, V)$ to the 9-pair set $\{I, R_X(+\pi/2), R_X(-\pi/2)\} \times \{I, S, S^\dagger\}$ with product weights $(w_0, \frac{1 - w_0}{2}, \frac{1 - w_0}{2})$ for $w_0 \in (0, 1)$, and set $\Omega_{\mathrm{dil}}(w_0) := \sum w_a w_b L(p_a, p_b)^\dagger \Pi_{\mathcal H(p_a, p_b)}^\perp L(p_a, p_b)$.*
> 1. ***Exact uniform spectral gaps:*** $\Omega_{\mathrm{dil}}(1/3)$ has exact spectrum $\{0^9,\, (4/9)^8,\, (8/9)^{10},\, (4/3)^1,\, (16/9)^4\}$ (**$\gamma_0^{(3\times 3)} = 4/9$**). For the uniform $4\times 4$ set $\{I, R_X(\pm\pi/2), X\}\times\{I, S^{\pm 1}, Z\}$, the exact spectrum is $\{0^9,\, (1/2)^6,\, (3/4)^1,\, 1^{16}\}$ (**$\gamma_0^{(4\times 4)} = 1/2$**, vs. `ASB-24`'s $7/48$ and `ASB-14`'s $7/108$).
> 2. ***Exact symbolic eigenvectors:*** $\ker\Omega_{\mathrm{dil}}(w_0) = V_{XZ}$ for every $w_0 \in (0, 1)$ (scaling positive weights preserves the kernel of a sum of PSD operators), and the 6 nonzero vectors $D_{AB} e_j$ ($e_j \in V_{XZ}$) are mutually orthogonal exact eigenvectors of $\Omega_{\mathrm{dil}}(w_0)$ with ratios $\|D_{AB} e_j\|^2 / \lambda_j(w_0)$:
>    - $+|I\rangle|++\rangle$: $1/(1 - w_0)^2$; &nbsp; $+|I\rangle|+-\rangle, +|I\rangle|-+\rangle$: $1/(1 - w_0^2)$;
>    - $+|I\rangle|--\rangle, -|iY\rangle|--\rangle$: $1/(1 + w_0)^2$; &nbsp; $+|Z\rangle|--\rangle$: $4/(2 w_0(1 + w_0)) = 2/(w_0(1 + w_0))$
>    *(and symmetrically for $D_{BA}$).*
> 3. ***Certified asymptotic lower bounds ($\varepsilon \to 0$, strictly truncated):*** *Put $c_{V\perp}(w_0)^2 := \|P_{V_{XZ}} D_o \Omega_{\mathrm{dil}}(w_0)^+ D_o P_{V_{XZ}}\|_{\mathrm{op}} = \max_j \|D_o e_j\|^2 / \lambda_j(w_0)$. Using $\operatorname{Tr}[\Omega_{\mathrm{dil}}(w_0) W] \le 2(w_0 + (1 - w_0)e)^2 \varepsilon$ (and $\le 2(w_0 + (1 - w_0)e)\varepsilon$ at $M = 1$), $\operatorname{Tr}[W] = 2$, and the fact that $|\operatorname{Tr}[P_\perp D_o P_\perp W_o]| \le \|D_o\|_{\mathrm{op}}\,\gamma_0(w_0)^{-1}\operatorname{Tr}[\Omega_{\mathrm{dil}}(w_0) W_o] = O_{w_0}(\varepsilon) = o(\sqrt{\varepsilon})$ since $\gamma_0(w_0) > 0$, Cauchy–Schwarz gives $a_1 = 4 c_{V\perp}(w_0)(w_0 + (1 - w_0)e)$ (resp. $4 c_{V\perp}(w_0)\sqrt{w_0 + (1 - w_0)e}$ at $M = 1$):*
>    - *Rational $w_0 = 2/5$ ($c_{V\perp}^2 = 25/7$):* **$MN\sqrt{\varepsilon} \ge 0.06122823 - o(1)$**, **$M = 1: N\sqrt{\varepsilon} \ge 0.08718129 - o(1)$**.
>    - *Balanced optimum $w_0 = \frac{5 - \sqrt{17}}{2} \approx 0.438447$ ($1/(1-w_0)^2 = 2/(w_0(1+w_0)) \approx 3.171165$):* **$MN\sqrt{\varepsilon} \ge 0.06640662 - o(1)$** *(exact `0.0664066232...`)*, **$M = 1: N\sqrt{\varepsilon} \ge 0.09319344 - o(1)$** *(exact `0.0931934459...`)*.
>    *In particular, exact simulation ($\varepsilon = 0$) is impossible for all finite $(M, N)$.*

<a id="24-corollary-1-2"></a>
### 2.4 Corollary 1.2: All-$d > 2$ Dimension Transfer (`PROVED`)

Applying `ASB-14` Step 4 ([05-precision-and-joint-lower-bounds.md](05-precision-and-joint-lower-bounds.md), §3.4) transfers Theorem 1 (and Corollary 1.1) to every Hilbert-space dimension $d \ge 3$, with the following exact metric and Kraus-rank qualifiers:
1. **Single-block pinching embedding (zero $d$-loss in half-diamond norm):** Define $\tilde\Phi(\rho) := J\Phi(J^\dagger\rho J)J^\dagger + \Pi_\perp\rho\Pi_\perp$ for an isometry $J : \mathbb C^2 \to \mathbb C^d$ ($\Pi_\perp = I_d - J J^\dagger$). Because $\widetilde{\mathrm{Ad}_U} = \frac{1}{2}\mathrm{Ad}_{U\oplus I_\perp} + \frac{1}{2}\mathrm{Ad}_{U\oplus(-I_\perp)}$, each lifted channel $A_x, B_y$ is a **4-unitary pinched mixture** (a **2-unitary mixture** for pure $A$ at $M = 1$). Under **half-diamond error $\le \varepsilon$** (or trace-distance error $\le \varepsilon$ on the qubit-subspace probe $J|\Phi_2^+\rangle$), **every constant in §2.2 holds verbatim with zero $d$-loss**. *(Caveat: on the full $d$-dimensional maximally entangled probe $|\Phi_d^+\rangle$, conditioning on $J J^\dagger$ carries probability $2/d$ and inflates $\varepsilon$ by a factor of $d/2$.)*
2. **Block-replication embedding on full $|\Phi_d^+\rangle$:** Set $k := \lfloor d/2 \rfloor$ and $\iota_{\mathrm{all}}(\Phi)(\rho) := (\mathrm{id}_k \otimes \Phi)(P_{2k}\rho P_{2k}) + (I_d - P_{2k})\rho(I_d - P_{2k})$ ($P_{2k}$ projecting onto $\mathbb C^k \otimes \mathbb C^2 \hookrightarrow \mathbb C^d$):
   - **Even $d = 2k$:** $I_d - P_{2k} = 0$, so $\iota_{\mathrm{all}}(A_x), \iota_{\mathrm{all}}(B_y)$ are **pure 2-unitary mixtures** (pure unitaries for $A$ at $M = 1$) with **zero loss** on $|\Phi_d^+\rangle$ (all §2.2 constants hold verbatim for all $\varepsilon \in (0, 1/2)$).
   - **Odd $d = 2k + 1$:** $I_d - P_{2k} \ne 0$ introduces a pinching between $P_{2k}$ and $I_d - P_{2k}$, so $\iota_{\mathrm{all}}(A_x), \iota_{\mathrm{all}}(B_y)$ are **4-unitary pinched mixtures** (**2-unitary** for $A$ at $M = 1$), *not* pure 2-unitary mixtures. Conditioning $|\Phi_d^+\rangle$ on $P_{2k}$ gives effective qubit error $\varepsilon' := \frac{d}{d-1}\varepsilon \le \frac{3}{2}\varepsilon$, so applying Theorem 1 requires **$\varepsilon < \frac{d - 1}{2d}$** (e.g., $\varepsilon < 1/3$ at $d = 3$) and divides the $MN\sqrt{\varepsilon}$ (and $M = 1$) constants by $\sqrt{d/(d-1)} \le \sqrt{3/2}$.

---

<a id="3-diagonal-slot-compression-and-sdps"></a>
## 3. Exact Diagonal-Slot Compression, $\mathrm{SU}(2)$ Pseudoreality, and Certified Qubit SDPs (`ASB-39`)

<a id="31-xz-schur-family"></a>
### 3.1 The $X$-Schur $\times$ $Z$-Schur Family & Exact Tensor Factorization

Restrict $A$ to $X$-diagonal and $B$ to $Z$-diagonal qubit Schur channels, parameterized by $(c_A, c_B) \in \mathbb D^2$ where $\mathbb D := \{z \in \mathbb C : |z| \le 1\}$:

$$A_{c_A}(|+\rangle\langle +|) = |+\rangle\langle +|, \quad A_{c_A}(|-\rangle\langle -|) = |-\rangle\langle -|, \quad A_{c_A}(|+\rangle\langle -|) = c_A\,|+\rangle\langle -|,$$
$$B_{c_B}(|0\rangle\langle 0|) = |0\rangle\langle 0|, \quad B_{c_B}(|1\rangle\langle 1|) = |1\rangle\langle 1|, \quad B_{c_B}(|0\rangle\langle 1|) = c_B\,|0\rangle\langle 1|.$$

Every $A_{c_A}$ is a convex combination of $X$-axis unitaries $U_X(e^{i\theta}) := H\,\mathrm{diag}(1, e^{-i\theta})\,H = e^{-i\theta/2} R_X(-\theta)$ (since $R_X(\theta) = H\,\mathrm{diag}(e^{-i\theta/2}, e^{+i\theta/2})\,H$), and every $B_{c_B}$ is a convex combination of $Z$-axis unitaries $V_Z(e^{i\phi}) := \mathrm{diag}(1, e^{-i\phi})$. Boundary unitaries satisfy $c = 1 \leftrightarrow I$, $c = -1 \leftrightarrow X$ (resp. $Z$), $c = \pm i \leftrightarrow R_X(\mp\pi/2)$ (resp. $S^{\mp 1}$); the origin $c = 0$ gives complete dephasing $A_0 = \Delta_X, B_0 = \Delta_Z$; diluted 2-unitary identity mixtures $(1-x)\mathrm{id}_2 + x\mathrm{Ad}_{U(e^{i\theta})}$ form the chord $c(x) = (1 - x) + x e^{i\theta} \in \mathbb D$.

Independent of $(c_A, c_B) \in \mathbb D^2$, $J_{\mathrm{state}}(\mathcal S_+[A_{c_A}, B_{c_B}])$ on $(P, C, T)$ is supported strictly inside the 4-dimensional real subspace

$$H_{XZ} \;:=\; \mathrm{span}\big\{\,|+\rangle_C|I\rangle_{PT},\; |+\rangle_C\, i|X\rangle_{PT},\; |+\rangle_C\, i|Z\rangle_{PT},\; |-\rangle_C(-i|Y\rangle_{PT})\,\big\} \;\subset\; \mathbb C^8.$$

Ordering this basis as $(00, 10, 01, 11)$, direct expansion yields the exact **tensor-product factorization**

$$J_{\mathrm{state}}\!\big(\mathcal S_+[A_{c_A}, B_{c_B}]\big)\Big|_{H_{XZ}} \;=\; K(c_A) \otimes K(c_B), \qquad K(u + iv) \;:=\; \frac{1}{2}\begin{pmatrix} 1 + u & +v \\ +v & 1 - u \end{pmatrix} \;\succeq\; 0 \tag{3}$$

(note the $+v$ off-diagonal sign under $B_c(|0\rangle\langle 1|) = c|0\rangle\langle 1|$; using the conjugate parameterization $B_c(|0\rangle\langle 1|) = \bar c|0\rangle\langle 1|$ flips $v \mapsto -v$ simultaneously across both $J_{\mathrm{diag}}$ and $K$, leaving all SDPs identical). Its orthogonal complement $H_{XZ}^\perp := \mathrm{span}\{|-\rangle|I\rangle, |-\rangle i|X\rangle, |-\rangle i|Z\rangle, |+\rangle(-i|Y\rangle)\}$ carries zero ideal weight for every $(c_A, c_B) \in \mathbb D^2$.

<a id="prop-1"></a>
### 3.2 Proposition 1 (Diagonal-Slot Compression) & Lemma 1 ($\mathrm{SU}(2)$ Pseudoreality)

> **Proposition 1 (Exact Iff Diagonal-Slot Compression, $2^{2q+3} \to 2^{q+3}$ — `PROVED`).**
> *Let $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ be an arbitrary adaptive quantum comb ($q = M + N$ qubit slots, input $P \cong \mathbb C^2$, output $F = C \otimes T \cong \mathbb C^4$) with branch Choi matrices $\{C_\sigma\}_{\sigma \in \Sigma_{M,N}}$ on $P \otimes \bigotimes_{k=1}^q (I_k \otimes O_k) \otimes F$ (each $2^{2q+3} \times 2^{2q+3}$). Rotate every $A$-slot by $H$ into its diagonal basis, define the isometries $\Pi_k : \mathbb C^2 \to I_k \otimes O_k$, $\Pi_k|s\rangle := |s\rangle_{I_k}|s\rangle_{O_k}$, and $\Pi := I_P \otimes (\bigotimes_{k=1}^q \Pi_k) \otimes I_F$, and put $W_\sigma := \Pi^\dagger C_\sigma \Pi$ (each $2^{q+3} \times 2^{q+3}$).*
> 1. *For all $(c_A, c_B) \in \mathbb D^2$, the link product depends **only** on $\{W_\sigma\}$:*
>    $$J_{\mathrm{un}}\!\big(\mathcal Q[A_{c_A}, B_{c_B}]\big) \;=\; \sum_{\sigma \in \Sigma_{M,N}} \operatorname{Tr}_{s_1\dots s_q}\!\left[\, W_\sigma \Big(I_P \otimes \bigotimes_{k=1}^q J_{\mathrm{diag}}(c_{\sigma_k})^\top \otimes I_F\Big) \right], \qquad J_{\mathrm{diag}}(c) = \begin{pmatrix} 1 & c \\ \bar c & 1 \end{pmatrix}.$$
> 2. *A tuple of Hermitian matrices $\{W_\sigma\}_{\sigma \in \Sigma_{M,N}}$ on $P \otimes (\mathbb C^2)^{\otimes q} \otimes F$ equals $\{\Pi^\dagger C_\sigma \Pi\}$ for a valid $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ **if and only if**:*
>    - *(PSD)* $W_\sigma \succeq 0$ for every $\sigma \in \Sigma_{M,N}$;
>    - *(Causal prefix diagonality)* For every $k \in \{1, \dots, q\}$ and every prefix $\pi \in \{A, B\}^k$, $\sum_{\sigma \succ \pi} \operatorname{Tr}_{s_{k+1}\dots s_q F}(W_\sigma)$ is **diagonal in the computational basis on slot $s_k$**;
>    - *(Normalization)* $\sum_{\sigma \in \Sigma_{M,N}} \operatorname{Tr}_{s_1\dots s_q F}(W_\sigma) = I_P$ (hence $\sum_\sigma \operatorname{Tr}[W_\sigma] = 2$).
>    *For a single fixed schedule $\sigma$ ($\Sigma = \{\sigma\}$), the same holds for a single matrix $W \succeq 0$.*

**Proof.**
- **(1)** Any computational-basis Schur channel $\Phi_c$ has $4\times 4$ Choi matrix $J_{\mathrm{un}}(\Phi_c) = \Pi_k J_{\mathrm{diag}}(c)\Pi_k^\dagger$, so $\operatorname{Tr}_{I_k O_k}[C_\sigma J_{\mathrm{un}}(\Phi_c)^\top] = \operatorname{Tr}_{s_k}[\Pi_k^\dagger C_\sigma \Pi_k\, J_{\mathrm{diag}}(c)^\top]$.
- **(2, $\Rightarrow$)** By the Wechs et al. (PRX Quantum 2, 030320) recursive $\mathrm{QC\text{-}CC}(M, N)$ characterization (peeling $I_{O_j}$ and tracing $I_j$ at each step $j = q, \dots, k+1$), for every prefix $\pi$ of length $k$, the unscaled partial trace satisfies
  $$\sum_{\sigma \succ \pi} \operatorname{Tr}_{I_{k+1}O_{k+1}\dots I_q O_q F}(C_\sigma) \;=\; 2^{q - k}\, M_\pi \otimes I_{O_k}$$
  for some $M_\pi \succeq 0$ on $P I_1 O_1 \dots I_k$ (with the $2^{q-k}$ factor arising from tracing out $O_{k+1}\dots O_q$, each carrying $I_{O_j}$ of trace $2$). Equivalently, contracting by $\Pi_{k+1}\dots \Pi_q$ instead of unscaled partial tracing drops the $2^{q-k}$ factor because $\operatorname{Tr}_{s_j}[\Pi_j^\dagger (X \otimes I_{O_j})\Pi_j] = \operatorname{Tr}_{I_j}[X]$ directly! By downward induction from $k = q$ to $k = 1$, $\sum_{\sigma \succ \pi} \operatorname{Tr}_{s_{k+1}\dots s_q F}(W_\sigma) = \Pi_{1:k}^\dagger (M_\pi \otimes I_{O_k}) \Pi_{1:k}$. Evaluating on $|a\rangle, |b\rangle \in \mathbb C^2$ of slot $s_k$ gives $\langle a|_{I_k} M_\pi |b\rangle_{I_k} \langle a|b\rangle_{O_k} = \delta_{ab}\langle a|_{I_k} M_\pi |a\rangle_{I_k}$ (diagonal on $s_k$), and tracing $s_k$ gives $\operatorname{Tr}_{I_k}[M_\pi]$, terminating at $k = 0$ with $\sum_\sigma \operatorname{Tr}_{s_1\dots s_q F}(W_\sigma) = I_P$. Positivity $W_\sigma \succeq 0$ is immediate.
- **(2, $\Leftarrow$)** For each prefix $\pi$ of length $k \in \{1, \dots, q\}$, pick any fixed descendant $\sigma(\pi) \succ \pi$ and define the PSD off-diagonal padding matrix
  $$\Delta C_\pi \;:=\; \sum_{a_k \in \{0,1\}} \Big(\Pi_{1:k-1} \langle a_k|_{s_k}\Big(\sum_{\sigma \succ \pi} \operatorname{Tr}_{s_{k+1}\dots s_q F} W_\sigma\Big)|a_k\rangle_{s_k} \Pi_{1:k-1}^\dagger\Big) \otimes |a_k\rangle\langle a_k|_{I_k} \otimes |1 - a_k\rangle\langle 1 - a_k|_{O_k} \otimes \tau_{\mathrm{tail}},$$
  where $\tau_{\mathrm{tail}} := \frac{1}{d_F}\big(\bigotimes_{j=k+1}^q \frac{I_{I_j}}{2} \otimes I_{O_j}\big) \otimes I_F$ is a trivial comb tail (peeling each $I_{O_j}$ and tracing $I_{I_j}/2$ multiplies by $1$). Every $\Delta C_\pi \succeq 0$ satisfies $\Pi^\dagger \Delta C_\pi \Pi = 0$ (since $a_k \ne 1 - a_k$ on slot $k$), preserves all later prefix constraints $j > k$ (as $\tau_{\mathrm{tail}}$ ends in $I_{O_j}$), and at level $k$ completes $|a_k\rangle\langle a_k|_{I_k} \otimes |a_k\rangle\langle a_k|_{O_k}$ (which equals the diagonal projection by hypothesis) to $|a_k\rangle\langle a_k|_{I_k} \otimes I_{O_k}$. Thus $C_\sigma := \Pi W_\sigma \Pi^\dagger + \sum_{\pi:\,\sigma(\pi)=\sigma}\Delta C_\pi$ is a valid $\mathrm{QC\text{-}CC}(M, N)$ comb with $\Pi^\dagger C_\sigma \Pi = W_\sigma$. $\square$

*(Symmetries: $\mathbb Z_2 \times \mathbb Z_2$ generated by $g_X = X_P X_T \otimes \bigotimes_{k \in B} X_{s_k}$ [$c_B \mapsto \bar c_B$] and $g_Z = Z_P Z_T \otimes \bigotimes_{k \in A} X_{s_k}$ [$c_A \mapsto \bar c_A$], combined with the real slot basis $\{|+\rangle, i|-\rangle\}$, splits any compressed comb $W$ into **four real symmetric blocks** of size $2^{q+1}\times 2^{q+1}$, reducing test grids to $\operatorname{Im}(c_A), \operatorname{Im}(c_B) \ge 0$ **provided $\mathbb Z_2 \times \mathbb Z_2$ symmetry is explicitly enforced**! For parallel blocks of sizes $(m_1, \dots, m_L)$, $S_{m_1}\times\dots\times S_{m_L}$ Schur–Weyl averaging splits each block into complex Hermitian spin-$j$ blocks of polynomial dimension.)*

> **Lemma 1 (Pointwise Half-Diamond Exactness for Fixed-$|+\rangle_C$ Switch $\mathcal S_+$ — `PROVED`).**
> *Let $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ be any quantum comb simulating the **fixed-$|+\rangle_C$ switch $\mathcal S_+[A, B]$** (**2D qubit input** $P \cong \mathbb C^2$, output $F = C \otimes T \cong \mathbb C^4$). Define the 50/50 anti-unitary twirl $\mathcal Q_{\mathrm{tw}}[A, B] := \frac{1}{2}\mathcal Q[A, B] + \frac{1}{2}\Theta\circ\mathcal Q[\Theta_2\circ A\circ\Theta_2,\, \Theta_2\circ B\circ\Theta_2]\circ\Theta_2$, where $\Theta_2(\rho) := Y \rho^* Y$ and $\Theta(\sigma) := (I_C \otimes Y_T)\sigma^*(I_C \otimes Y_T)$.*
> 1. *$\mathcal Q_{\mathrm{tw}} \in \mathrm{QC\text{-}CC}(M, N)$ is a valid CP comb, and for **every** pair of unital qubit channels $(A, B)$ — in particular every $(A_{c_A}, B_{c_B})$ with $(c_A, c_B) \in \mathbb D^2$ — $\Delta := \mathcal Q_{\mathrm{tw}}[A, B] - \mathcal S_+[A, B]$ satisfies **exact equality***
>    $$\frac{1}{2}\|\Delta\|_\diamond \;=\; \mathrm{TD}\!\big(J_{\mathrm{state}}(\mathcal Q_{\mathrm{tw}}[A, B]),\, J_{\mathrm{state}}(\mathcal S_+[A, B])\big) \;=\; \frac{1}{4}\|J_{\mathrm{un}}(\Delta)\|_1.$$
> 2. *Every real-symmetric compressed comb $W$ in the $(U_{\mathrm{slot}}, U_{PCT})$ basis is automatically $\mathcal J$-invariant; for **complex Hermitian** Schur–Weyl primal solutions, applying Part 1's 50/50 anti-unitary twirl $\mathcal Q_{\mathrm{tw}}$ preserves every primal `UB` (by convexity of $\mathrm{TD}$ and $\mathcal J$-invariance of $\mathcal S_+$). Hence **every primal upper bound in §3 holds in full half-diamond norm for $\mathcal S_+$**.*
>
> ***Scope boundary (necessity of hypotheses):*** *Lemma 1 **FAILS** on the **full-control switch $\mathcal S_2$** (4D input $C \otimes T$): e.g., for the already $\Theta$-invariant comb $\mathcal Q[A, B] = \mathrm{id}_C \otimes (B \circ A)$ on $(R_X(\pi/2), S)$, $\mathrm{TD}(J_{\mathrm{state}}) = 0.661438$ while the half-diamond norm is $\ge 0.846850$ (ratio **`1.2803×`**), because $I_C \otimes Y_T$ fixes $X_C$ and $Z_C$. It likewise fails for non-unital channels (amplitude damping $\gamma = 0.7$: `1.0401×`) and untwirled combs (`1.0105×`).*

**Proof.** Conjugating every branch Choi matrix $C_\sigma$ by the anti-linear involution $(Y_P \otimes Y^{\otimes 2q} \otimes I_C \otimes Y_T)(\cdot)^*(Y_P \otimes Y^{\otimes 2q} \otimes I_C \otimes Y_T)$ preserves complete positivity (complex conjugation preserves eigenvalues of Hermitian matrices) and all Wechs partial-trace identities $I_{O_k}$, so $\mathcal Q_{\mathrm{tw}} \in \mathrm{QC\text{-}CC}(M, N)$. By $\mathrm{SU}(2)$ pseudoreality ($Y U^* Y = U$) and Birkhoff's theorem for qubits (every unital qubit channel is mixed-unitary), $\Theta_2 \circ A \circ \Theta_2 = A$ and $\Theta_2 \circ B \circ \Theta_2 = B$. Combined with $\mathrm{Ad}_Y$-covariance of $\mathcal S_+$, $J := J_{\mathrm{un}}(\Delta)$ obeys $\mathcal J(J) = J$, where $\mathcal J(M) := (Y_P \otimes I_C \otimes Y_T) M^* (Y_P \otimes I_C \otimes Y_T)$. Since $\mathcal J$ is spectrum-preserving and anti-linear, functional calculus gives $\mathcal J(|J|) = |J|$ and $\mathcal J(J_\pm) = J_\pm$. Tracing out $F = C \otimes T$ yields $Y_P (\operatorname{Tr}_F |J|)^* Y_P = \operatorname{Tr}_F |J|$. Expanding $\operatorname{Tr}_F |J| = \alpha I_2 + \vec r\cdot\vec\sigma$ ($\alpha \in \mathbb R, \vec r \in \mathbb R^3$) and using $Y\sigma_k^* Y = -\sigma_k$ ($\forall k \in \{x, y, z\}$) forces $\vec r = 0$, so $\operatorname{Tr}_F |J| = \frac{\|J\|_1}{2} I_2$ (and $\operatorname{Tr}_F J_+ = \operatorname{Tr}_F J_- = \frac{\|J\|_1}{4} I_2$ since $\operatorname{Tr}_F J = 0$). Plugging $Z_0 = Z_1 = \frac{1}{2}|J|$ (or $J_\pm$) into Watrous's dual diamond-norm SDP $\frac{1}{2}\|\Delta\|_\diamond \le \frac{1}{2}\|\operatorname{Tr}_F Z_0\|_{\mathrm{op}}$ gives $\frac{1}{2}\|\Delta\|_\diamond \le \frac{1}{4}\|J\|_1 = \mathrm{TD}(J_{\mathrm{state}}(\Delta))$; the reverse inequality evaluates on $|\Phi_2^+\rangle$. $\square$

<a id="33-fixed-order-sdps"></a>
### 3.3 Certified Fixed-Order Primal–Dual SDP Scaling ($q = 2 \dots 8$)

Using Woodbury-accelerated primal–dual ADMM in the compressed $\mathbb Z_2 \times \mathbb Z_2$-blocked basis (and complex Schur–Weyl parallel-block basis `SW`), every primal iterate $W$ is projected strictly onto the affine comb subspace + PSD cone (`UB`), and every dual iterate $\{Y_t\}$ is strictly projected onto the trace-norm ball + dual comb cone with rigorous shift $\operatorname{Tr}[W]\,\lambda_{\min}(H_{\mathrm{dual}}) = 2\,\lambda_{\min}(H_{\mathrm{dual}})$ (`LB`, independently lifted and verified in the **full unreduced complex computational basis** to residuals $\le 1.8\times 10^{-15}$).

> **Important distinction — Parallel blocks (`SW`) vs. Sequential combs:** On the identical $T = 64$ grid, sequential **`BBA`** (`UB = 0.086088`, `LB = 0.086009`) **strictly beats** parallel-block **`PAR BBA [2,1]`** (`LB = 0.086137`, `UB = 0.086213`). Parallel-block combs are therefore a **strictly weaker** class even for commuting $Z$-Schur channels, so parallel `SW` rows (`B^4 A B`) and sequential rows (`BBBBAB`) are kept **strictly separate** below.

| Schedule *(class)* | $(M, N)$ | $q$ | Turns | Grid $T$ | `LB` (`CERTIFIED`) | `UB` on $T$ (`CERTIFIED`) | `cont_max` (`EMPIRICAL`) | Adversarial `D^2` check |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`AB`** *(seq)* | $(1,1)$ | 2 | 2 | 64 | `0.173255` | `0.173282` | `0.173475` | `0.173586` |
| **`BBA`** *(seq)* | $(1,2)$ | 3 | 2 | 64 | `0.086009` | `0.086077` | `0.086141` | Strictly `< PAR BBA LB` |
| **`PAR BBA [2,1]`** *(SW par)* | $(1,2)$ | 3 | 2 | 64 | **`0.086137`** | `0.086213` | — | Strictly `> BBA UB` (`0.086088`) |
| **`BBBA`** *(seq)* | $(1,3)$ | 4 | 2 | 64 | `0.050714` | `0.051814` | `0.051814` | — |
| **`B^3 A`** *(SW par)* | $(1,3)$ | 4 | 2 | SW | `0.051074` | `0.051563` | `0.051563`$^\dagger$ | — |
| **`BBBBA`** *(seq)* | $(1,4)$ | 5 | 2 | 49 / 64 | `0.033208` | `0.035025` *(T=49)* | `0.037817` *(T=64)* | — |
| **`B^5 A`** *(SW par)* | $(1,5)$ | 6 | 2 | SW | `0.019899` | `0.033217` | `0.041270` | — |
| **`B^7 A`** *(SW par)* | $(1,7)$ | 8 | 2 | SW | `0.002280` | `0.029190` | `0.058995` | — |
| **`BAB`** *(seq)* | $(1,2)$ | 3 | 3 | 64 | `0.056384` | `0.056496` | `0.057871` | `0.058108` |
| **`BBAB`** *(seq)* | $(1,3)$ | 4 | 3 | 64 | `0.028203` | `0.029497` | `0.030389` | `0.030313` |
| **`B^2 A B`** *(SW par)* | $(1,3)$ | 4 | 3 | SW | `0.028413` | `0.029617` | `0.029900` | — |
| **`BBBAB`** *(seq)* | $(1,4)$ | 5 | 3 | 49 | `0.016105` | `0.017910` | `0.019413` *(T=64)* | `0.020102` *(T=49)* |
| **`BBABB`** *(seq)* | $(1,4)$ | 5 | 3 | 64 | `0.018570` | `0.022265` | `0.023077` | — |
| **`BBBBAB`** *(seq)* | $(1,5)$ | 6 | 3 | 49 | **`0.009472`** | `0.012583` | — | `0.048855` *(off-grid spike)* |
| **`B^4 A B`** *(SW par)* | $(1,5)$ | 6 | 3 | SW | **`0.009955`** | — | `0.022262` | Parallel class only |
| **`B^6 A B`** *(SW par)* | $(1,7)$ | 8 | 3 | SW | `0.000679` | `0.013841` | `0.033545` | — |
| **`AABB`** *(PAR)* | $(2,2)$ | 4 | 2 | 64 | `0.069432` | `0.069843` | — | — |
| **`ABBA`** *(SW par)* | $(2,2)$ | 4 | 3 | SW | `0.032678` | `0.033177` | `0.033891` | — |
| **`ABABB`** *(seq)* | $(2,3)$ | 5 | 4 | 64 | `0.016258` | `0.021128` | `0.021207` | — |
| **`A^2 B^2 A`** *(SW par)* | $(3,2)$ | 5 | 3 | SW | `0.017000` | `0.019024` | `0.019189` | — |
| **`A^2 B^2 A^2`** *(SW par)* | $(4,2)$ | 6 | 3 | SW | `0.008892` | `0.014382` | `0.015259` | — |
| **`A^2 B^2 A B`** *(SW par)* | $(3,3)$ | 6 | 4 | SW | `0.005253` | `0.011240` | `0.011248` | — |
| **`A^2 B^3 A^2`** *(SW par)* | $(4,3)$ | 7 | 3 | SW | `0.001392` | `0.014072` | `0.014072` | — |
| **`A^2 B^4 A^2`** *(SW par)* | $(4,4)$ | 8 | 3 | SW | `0.000163` | `0.009710` | `0.009722` | — |
| **`ABAB`** *(seq)* | $(2,2)$ | 4 | **4** | 64 | **`0.023877`** | **`0.024256`** | `0.025272` | **`0.025509`** `< 0.028203` |
| **`BABAB`** *(seq)* | $(2,3)$ | 5 | **5** | 49 | **`0.011060`** | **`0.011832`** | — | `0.018655` *(T=49 off-grid!)* |
| **`BABAB`** *(seq)* | $(2,3)$ | 5 | **5** | 64 | **`0.010949`** | **`0.012475`** | `0.013756` | **`0.012574`** `< 0.016105` |
| **`ABABAB`** *(seq)* | $(3,3)$ | 6 | **6** | 49 | **`0.004433`** | **`0.008198`** | `0.009411` | **`0.009531`** `> 0.009472`! |

*$^\dagger$Reported taking $\max(\mathrm{UB}, \text{dense sample})$ since separate random sampling omitted one grid corner (`0.051562` vs. `0.051563`).*

#### Key Certified Finite-Grid Separations & Discretization Caveats
1. **Alternating strictly beats single-slot on identical finite grids $T$ (`CERTIFIED SDP`):**
   - **$q = 4$ ($T = 64$):** `ABAB` `UB = 0.024256` $<$ `BBAB` `LB = 0.028203` (**14.0% strict drop**; adversarial Nelder–Mead on $\mathbb D^2$ peaks at `0.025509 < 0.028203`).
   - **$q = 5$ ($T = 49$ & $T = 64$):** On $T = 49$, `BABAB` `UB = 0.011832` $<$ `BBBAB` `LB = 0.016105` (**26.5% strict drop**). While the $T = 49$ primal `BABAB` comb spikes off-grid to `0.018655` at `(-0.553, -0.601)` (since $T = 49$ omits negative real interior points), the $T = 64$ primal `BABAB` comb achieves `UB = 0.012475` and adversarial $\mathbb D^2$ max **`0.012574 < 0.016105`**.
   - **$q = 6$ ($T = 49$ — finite-grid only!):** `ABABAB` `UB = 0.008198` $<$ sequential `BBBBAB` `LB = 0.009472` (**13.4% strict drop** on the identical 49-pair grid). **Continuous-$\mathbb D^2$ caveat:** multi-start Nelder–Mead on the $T = 49$ primal `ABABAB` comb finds **`TD(0.474, -0.593) = 0.009531 > 0.009472`**, so the $q = 6$ separation is certified **only on the identical finite grid $T = 49$**, not yet over continuous $\mathbb D^2$. (By telescoping, the exact global Lipschitz bound on any $(M, N)$ comb is $|\mathrm{TD}(c_A, c_B) - \mathrm{TD}(c'_A, c'_B)| \le \frac{M+1}{2}|c_A - c'_A| + \frac{N+1}{2}|c_B - c'_B|$.)
2. **Causal-turn ordering at $q = 6$ (noting overlapping brackets):** Comparing 2-turn `B^5 A` (`[0.01990, 0.03322]`, `cont = 0.04127`), 3-turn `A^2 B^2 A^2` (`[0.00889, 0.01438]`, `cont = 0.01526`) and sequential `BBBBAB` (`[0.00947, 0.01258]` on $T=49$), 4-turn `A^2 B^2 A B` (`[0.00525, 0.01124]`, `cont = 0.01125`), and 6-turn `ABABAB` (`[0.00443, 0.00820]` on $T=49$, `adv = 0.00953`): the brackets **overlap** between `A^2 B^2 A^2` and `A^2 B^2 A B` and between `A^2 B^2 A B` and `ABABAB` (and mix parallel `SW` with sequential $T = 49$). Strictly certified pairwise separations are **`B^5 A > A^2 B^2 A^2`** (`0.01990 > 0.01438`) and **`BBBBAB > ABABAB`** (`0.009472 > 0.008198` on $T = 49$); the full 4-step monotonicity holds in empirical `cont_max`.
3. **Finite-$q$ scaling slopes (`EMPIRICAL` — NOT a proved exponent):**
   - One-sided `B^{q-1} A`: flat $\Theta(1/q^2)$ ($q^2\hat\varepsilon \approx 0.69 \to 0.77 \to 0.82 \to 0.85$).
   - Two-sided single-slot `B^{q-2} A B`: proved $\Omega(1/q^2)$ (Theorem 1), $q^2\hat\varepsilon \approx 0.69 \to 0.51 \to 0.46 \to 0.43 \to 0.40$ ($\sim 2.1\times$ better than one-sided).
   - Alternating `ABAB...` midpoints ($q = 2..6$): `0.1733, 0.0564, 0.0241, 0.0114, 0.0063` (exact local log-log slopes `−2.77, −2.96, −3.33, −3.26`; using 4-decimal rounded midpoints `−2.77, −2.96, −3.35, −3.25`), with $q^2\cdot\mathrm{mid} = 0.69, 0.51, 0.39, 0.29, 0.23$, $q^3\cdot\mathrm{mid} = 1.39, 1.52, 1.54, 1.43, 1.36$, and $(M+1)^2(N+1)^2\cdot\mathrm{mid} = 2.77, 2.03, 1.95, 1.65, 1.62$. Because $q \le 6$ cannot distinguish $\Theta(q^{-3})$ or $\Theta(q^{-4})$ from a transient crossover into $\Theta(q^{-2})$, the asymptotic exponent remains strictly **`OPEN`**.

### 3.4 Adaptive $\mathrm{QC\text{-}CC}(M, N)$ Table (`CERTIFIED SDP`, $T = 64$)

| Comb class ($T = 64$) | Schedules $K$ | $q$ | `LB` | `UB` | Comparison |
| :--- | :---: | :---: | :---: | :---: | :--- |
| **`QC-CC(1, 1)`** | 2 | 2 | `0.146806` | `0.146942` | **15.3% below** fixed `AB` (`0.173255`) |
| **`QC-CC(1, 2)`** | 3 | 3 | `0.053361` | `0.053947` | **4.9% below** fixed `BAB` (`0.056384`) |
| **`QC-CC(1, 3)`** | 4 | 4 | `0.026707` | `0.031644` | All 4 adaptive $(1,3)$ orders |
| **`mix(ABAB, BABA)`** | 2 | 4 | **`0.022556`** | **`0.023231`** | **Strictly beats `QC-CC(1,3)` LB (`0.026707`)** *(adv. $\mathbb D^2$: `0.024760 < 0.026707`)* |
| **`QC-CC(2, 2)`** | 6 | 4 | `0.021728` | `0.025134` | $\lesssim 4\%$ gain over `mix(ABAB, BABA)` |

*(Parallel blocks vs. sequential on $T = 64$: grouping consecutive identical slots changes $\varepsilon^*$ by $< 0.2\%$ — e.g., `PAR BBBA [3,1] = [0.050828, 0.052213]`, `PAR BBAB [2,1,1] = [0.028329, 0.029670]`, `PAR ABBA [1,2,1] = [0.032621, 0.033214]`, `PAR BBBBA [4,1] = [0.032276, 0.038065]`, `PAR BBBAB [3,1,1] = [0.016175, 0.019472]` — even though it is strictly weaker, as shown by `BBA < PAR BBA` above.)*

### 3.5 Corrected Full-Disk $\mathbb D^2$ Zero-Leakage Ablation (`CERTIFIED SDP`)

Inspecting optimal unconstrained primal–dual pairs reveals a clear structural mechanism:
- **Dual support migration:** For one-sided `AB`, `BBA`, dual weight sits on **unitary $\times$ unitary** points (`(i, i): 0.383` for `AB`); for two-sided single-slot `BAB`, `BBAB`, weight shifts to **(unitary $A$, $\Delta_Z$)** (`(i, 0): 0.265` for `BAB`, `0.255` for `BBAB`); for alternating `ABAB`, weight balances **`(0, 0)` (weight `0.200`) plus `(unitary, 0)` and `(0, unitary)`**.
- **Essential $H_{XZ}^\perp$ leakage:** In optimal unconstrained `ABAB`, $\operatorname{Tr}[P_{H_{XZ}^\perp} W] = 0.04781 \approx 2\,\mathrm{TD}(0, 0)$ (`0.04787`), with dominant leakage entry `out[7, 7]` (`|+\rangle(-i|Y\rangle)`) at `0.01415` on $(0, 0)$ and tracking $(1 - r_A^2)(1 - r_B^2)$.

Imposing the zero-leakage constraint **$\operatorname{Tr}[P_{H_{XZ}^\perp} W] = 0$** over the **true full disk $\mathbb D^2$** (with $\mathbb Z_2 \times \mathbb Z_2$ symmetry enforced, independently cross-checked against the unreduced 169-pair full disk without $\mathbb Z_2^2$ symmetry!) yields the following **exact certified full-disk brackets**:

| Schedule | $q$ | Unconstrained mid | **Full-disk $\mathbb D^2$ zero-leakage `[LB, UB]`** | $q^2 \cdot \mathrm{mid}$ | `TD(0, 0)` of opt. zero-leak comb |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **`AB`** | 2 | `0.1733` | **`[0.23189, 0.23195]`** *(exact `[0.231891, 0.231947]`)* | `0.93` | `0.043942` |
| **`BBA`** | 3 | `0.0860` | **`[0.13594, 0.13604]`** *(exact `[0.135944, 0.136043]`)* | `1.22` | `0.010316` |
| **`BAB`** | 3 | `0.0564` | **`[0.14371, 0.14380]`** *(exact `[0.143705, 0.143802]`)* | `1.29` | `0.097808` |
| **`BBBA`** | 4 | `0.0513` | **`[0.08869, 0.08910]`** *(exact `[0.088692, 0.089097]`)* | `1.42` | `0.016906` |
| **`BBAB`** | 4 | `0.0289` | **`[0.08778, 0.08804]`** *(exact `[0.087779, 0.088036]`)* | `1.41` | `0.030632` |
| **`ABAB`** | 4 | `0.0241` | **`[0.08614, 0.08696]`** *(exact `[0.086140, 0.086956]`)* | `1.38` | `0.052479` |
| **`BBBBA`** | 5 | `0.0341` | **`[0.06195, 0.06419]`** *(exact `[0.061946, 0.064187]`)* | `1.58` | — |
| **`BBBAB`** | 5 | `0.0170` | **`[0.05866, 0.06053]`** *(exact `[0.058660, 0.060534]`)* | `1.49` | — |
| **`BABAB`** | 5 | `0.0114` | **`[0.05701, 0.05836]`** *(exact `[0.057006, 0.058359]`)* | `1.44` | — |

Three key facts follow cleanly from the corrected full-disk brackets:
1. **Severe $\sim 1/q^2$ collapse:** Forbidding $H_{XZ}^\perp$ leakage inflates `ABAB` by **$3.6\times$** (`0.0241` $\to$ `0.0865`) and collapses `AB, BAB, ABAB, BABAB` to a flat/growing $q^2\cdot\mathrm{mid} = 0.93, 1.29, 1.38, 1.44$. Any analytic construction beating $O(1/q^2)$ must leak into $H_{XZ}^\perp$.
2. **True $q = 4$ and $q = 5$ ordering:** At $q = 4$, the certified full-disk ordering is **`ABAB < BBAB < BBBA`** (at $q = 5$: `BABAB < BBBAB < BBBBA`; at $q = 3$: `BBA < BAB`). *(Audit note: an earlier draft accidentally omitted $\mathbb Z_2 \times \mathbb Z_2$ symmetry on the upper half-disk, under-reporting all values by 21%–51% and inverting the $q = 4$ ordering.)*
3. **Zero leakage $\ne$ exactness on $(\Delta_X, \Delta_Z)$:** $\operatorname{Tr}[P_{H_{XZ}^\perp} W] = 0$ is equivalent only to *zero output weight outside $H_{XZ}$* on $(\Delta_X, \Delta_Z)$, **not** to exactness on $(\Delta_X, \Delta_Z)$: the optimal zero-leakage combs still have $\mathrm{TD}(0, 0) \in [0.010, 0.098]$ inside $H_{XZ}$ (and even the trivial bypass comb has zero leakage with $\mathrm{TD}(0, 0) = 3/4$).

### 3.6 Restricted Subfamily Survey (`CERTIFIED SDP`)

| Subfamily | Key Certified Brackets | Structural Takeaway |
| :--- | :--- | :--- |
| **Fixed interior radius** $\|c_A\| = \|c_B\| = 0.5$ ($T=36$) | `AB: [0.07817, 0.07823]`, `BBA: [0.03998, 0.04014]`, `BBBA: [0.00752, 0.00776]`, **`BBBBA: [-0.000032, 0.000067]`** | **Exact zero error at $N = 4$**, explained analytically by [Proposition 2.1](#41-proposition-2-1). |
| **Either-unitary** $\{\|c_A\|=1\}\cup\{\|c_B\|=1\}$ ($T=65$) | `BAB: [0.05637, 0.05658]`, `ABAB: [0.02242, 0.02255]`, `BABAB: [0.00947, 0.01685]` | Retains ~93% of `ABAB`'s full-disk error, pushing `TD(0,0)` to `0.0637` (`ABAB`). |
| **4-gate discrete** $\{1, i, -1, 0\}^2$ ($T=16$) | `AB: [0.17324, 0.17324]`, `BAB: [0.05581, 0.05585]`, `BBAB: [0.02107, 0.02148]`, `ABAB: [0.02364, 0.02386]` | Exponentially easy ($2^{-N}$) asymptotically via $Y$-basis gate identification. |
| **4-gate identity mixtures** ($T=64$) | `BBBA: [0.01905, 0.02016]`, `BBAB: [0.02612, 0.02704]`, `ABAB: [0.02364, 0.02404]` | At $q = 4$, `BBBA` overtakes `BBAB` and `ABAB` (finite-gate identification). |
| **Annulus** $r \in \{0.8, 1.0\}$ ($T=100$) | `BBBA: [0.05050, 0.05223]`, `BBAB: [0.01886, 0.02047]`, `ABAB: [0.01634, 0.01720]` | Thin boundary shell retains the bulk of `ABAB`'s advantage. |
| **2-sign ray** $(1-x)I+x R_X(\pm\frac{\pi}{2})\times (1-y)I+y S^{\pm 1}$ ($T=36$) | $(MN)^2[\mathrm{LB},\mathrm{UB}]$: `AB: [0.145, 0.145]`, `BBA: [0.126, 0.129]`, `BAB: [0.118, 0.120]`, `ABAB: [0.085, 0.136]`, `BABAB: [0.048, 0.175]` | $(MN)^2\varepsilon^*$ stays nearly flat ($\sim 0.10$–$0.14$), consistent with Theorem 1's $MN\sqrt{\varepsilon} \ge c$. |
| **Small-ball** $x, y \le \lambda = 0.1$ ($T=25$ & `SW`) | `AB: [0.821, 0.835]λ²`, `BBA: [0.415, 0.482]λ²`, `BAB: [0.334, 0.408]λ²`, `ABAB: [0.099, 0.191]λ²`; `SW`: `A^1 B^4: [0.463, 0.598]λ²` (saturates), `A^2 B^2: [0.188, 0.243]λ²`, `A^2 B^3: [0.132, 0.210]λ²`, `A^3 B^3: [0.026, 0.158]λ²` | `B^N A` decays as $\sim \lambda^2/N$, whereas `A^1 B^N` saturates near $0.5\lambda^2$; growing both blocks tracks $MN\varepsilon/\lambda^2 \approx 0.75$–$1.0$ up to $(2, 3)$. |

---

<a id="4-bernoulli-factory-and-barriers"></a>
## 4. Unflagged Two-Stage Bernoulli Factory, Interior Exact Emulation, and $\mathrm{Cl}_1$ Powering Barrier (`ASB-40`)

[07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) (§5.1, `ASB-25`) proved an exponential $q_B = \lceil\log_2(1/\varepsilon)\rceil$ speedup for *classically flagged* rank-2 mixtures at $y = 1/2$, and an $O(1/q_B)$ rate for unknown $y$. Theorem 2 eliminates **both** the classical flags **and** the $1/q_B$ bottleneck via a **two-stage classically adaptive probe-and-truncate Bernoulli factory** (applying independent single-copy projective measurements with classical feed-forward).

### 4.1 Theorem 2 (Unflagged Two-Stage Classically Adaptive Bernoulli Factory — `PROVED`)

> **Theorem 2 (Unflagged Exponential Probe-and-Truncate Bernoulli Factory).**
> *Let $d \ge 2$, let $U_0, U_1 \in \mathrm{U}(d)$ be any two **known** distinct unitaries (up to global phase) with Hilbert–Schmidt gap $p := 1 - \frac{1}{d^2}|\operatorname{Tr}(U_0^\dagger U_1)|^2 \in (0, 1]$, and let $B_y := (1 - y)\mathrm{Ad}_{U_0} + y\mathrm{Ad}_{U_1}$ with **unknown** $y \in [0, 1]$. For any completely arbitrary unknown $A \in \mathrm{CPTP}_d$ and any $\varepsilon \in (0, 1/2]$, a **two-stage classically adaptive**, zero-flag protocol making $1$ call to $A$ and*
> $$N \;=\; \left\lceil \frac{2}{p\big(\ln(4/3) - 1/4\big)}\ln\!\left(\frac{2}{\varepsilon}\right)\right\rceil + 1 \;\le\; \left\lceil \frac{53.08}{p}\ln\!\left(\frac{2}{\varepsilon}\right)\right\rceil + 1 \tag{4}$$
> *probe calls to $B_y$ (unentangled across distinct calls to $B_y$; each call uses a single bipartite maximally entangled probe $|\Phi_d^+\rangle_{RB}$) simulates the **full-control** quantum switch $\mathcal S_d[A, B_y]$ within half-diamond error $\le \varepsilon$. (With fixed Stage-1 threshold $1/2$ and optimal safe cutoff $y_c \approx 0.73099$ and split $\alpha = m_1/N \approx 0.51904$, the leading constant tightens to **$46.885 / p$**, strictly rounding up the exact value `46.884561.../p`.)*

**Proof.** Define two binary projective measurements on $J_{\mathrm{state}}(B_y) = (\mathrm{id}_d \otimes B_y)(|\Phi_d^+\rangle\langle\Phi_d^+|)$:
- **Probe 0:** $\{E_0 := I_{d^2} - |U_0\rangle\langle U_0|,\, |U_0\rangle\langle U_0|\}$, click probability $\operatorname{Tr}[E_0 J_{\mathrm{state}}(B_y)] = p y$.
- **Probe 1:** $\{E_1 := I_{d^2} - |U_1\rangle\langle U_1|,\, |U_1\rangle\langle U_1|\}$, click probability $\operatorname{Tr}[E_1 J_{\mathrm{state}}(B_y)] = p(1 - y)$.

Set $m_1 := \lfloor N/2 \rfloor$ and $m_2 := N - m_1 = \lceil N/2 \rceil$:
1. **Stage 1:** Run $m_1$ independent copies of Probe 0, obtaining $K_1 \sim \mathrm{Bin}(m_1, p y)$.
2. **Stage 2 (classically adaptive on $K_1$):**
   - If $K_1 \le \frac{1}{2} p m_1$ (Branch 0): run $m_2$ copies of Probe 0 $\to K_2 \sim \mathrm{Bin}(m_2, p y)$, set $\hat w := \min\!\big(1, \frac{K_2}{p m_2}\big) \in [0, 1]$.
   - If $K_1 > \frac{1}{2} p m_1$ (Branch 1): run $m_2$ copies of Probe 1 $\to K'_2 \sim \mathrm{Bin}(m_2, p(1 - y))$, set $\hat w := 1 - \min\!\big(1, \frac{K'_2}{p m_2}\big) \in [0, 1]$.
3. **Switch execution:** With probability $\hat w$, execute exact $\mathcal S_d[A, \mathrm{Ad}_{U_1}]$ (using $1$ call to $A$ and $0$ calls to $B_y$, since $U_1$ is known); with probability $1 - \hat w$, execute exact $\mathcal S_d[A, \mathrm{Ad}_{U_0}]$.

By linearity of $\mathcal S_d[A, \cdot]$, the average channel is $(1 - \mathbb E[\hat w])\mathcal S_d[A, \mathrm{Ad}_{U_0}] + \mathbb E[\hat w]\mathcal S_d[A, \mathrm{Ad}_{U_1}]$, so

$$\frac{1}{2}\|\mathcal Q_{\mathrm{BF}}[A, B_y] - \mathcal S_d[A, B_y]\|_\diamond \;=\; \big|\mathbb E[\hat w] - y\big|\cdot\frac{1}{2}\|\mathcal S_d[A, \mathrm{Ad}_{U_1}] - \mathcal S_d[A, \mathrm{Ad}_{U_0}]\|_\diamond \;\le\; \big|\mathbb E[\hat w] - y\big|.$$

- **Truncation bias (zero $1/p$ prefactor):** On Branch 0, $\mathbb E[\min(1, K_2/(pm_2))] - y = -\mathbb E[\max(0, K_2/(pm_2) - 1)] =: -b_2(y)$ (with $b_2(0) = 0$). Using $\max(0, x - 1) \le e^{t(x - 1)}/(e t)$ ($\forall x \in \mathbb R, t > 0$, from $e^v \ge 1 + v$ at $v = t(x-1)-1$) with $t = m_2 p s$ and $s = \ln(1/y) > 0$ for $y \in (0, 3/4]$:
  $$\mathbb E[e^{s K_2}] \;=\; \big(1 - py + py(1/y)\big)^{m_2} \;=\; \big(1 + p(1 - y)\big)^{m_2} \;\le\; e^{m_2 p(1 - y)},$$
  whence $b_2(y) \le \frac{\exp(-m_2 p(\ln(1/y) - (1-y)))}{e\, m_2 p \ln(1/y)} \le \frac{e^{-m_2 p c_2}}{e\, m_2 p \ln(4/3)}$, where $c_2 := \ln(4/3) - \frac{1}{4} \approx 0.03768207$ ($\frac{2}{c_2} \approx 53.0756 < 53.08$). Symmetrically, Branch 1 has bias $\le b_2(1 - y)$ for $y \in [1/4, 1]$.
- **Linear-$p$ Stage-1 Chernoff bound:** For any $0 < a, b \le 1$ and $p \in (0, 1]$ (with standard conventions $0\ln 0 := 0$ and $D_{\mathrm{KL}}(a \| 1) := +\infty$ for $a < 1$ when $p = 1$), applying $\ln u \ge 1 - 1/u$ to $u = \frac{1 - ap}{1 - bp}$ gives
  $$D_{\mathrm{KL}}(ap \| bp) \;=\; ap\ln\frac{a}{b} + (1 - ap)\ln\frac{1 - ap}{1 - bp} \;\ge\; p\!\left(a\ln\frac{a}{b} + b - a\right).$$
- **Three overlapping-safe regions** (using $|\hat w - y| \le 1$ on the rare wrong branch):
  - $y \in [1/4, 3/4]$: both branches have bias $\le b_2(3/4)$, so $|\mathbb E[\hat w] - y| \le b_2(3/4)$.
  - $y \in (3/4, 1]$: Branch 1 has bias $\le b_2(1/4) < b_2(3/4)$, and $\Pr[K_1 \le \frac{1}{2} p m_1] \le e^{-m_1 D_{\mathrm{KL}}(p/2 \| 3p/4)} \le e^{-m_1 p c_{1,\mathrm{hi}}}$ with $c_{1,\mathrm{hi}} := \frac{1}{2}\ln\frac{2}{3} + \frac{1}{4} \approx 0.047267 > c_2$.
  - $y \in [0, 1/4)$: Branch 0 has bias $\le b_2(1/4) < b_2(3/4)$, and $\Pr[K_1 > \frac{1}{2} p m_1] \le e^{-m_1 p c_{1,\mathrm{lo}}}$ with $c_{1,\mathrm{lo}} := \frac{1}{2}\ln 2 - \frac{1}{4} \approx 0.096574 > c_{1,\mathrm{hi}} > c_2$.

Since $\lfloor(\lceil 2z\rceil + 1)/2\rfloor \ge z$, our choice of $N$ guarantees $m_2 \ge m_1 \ge \frac{1}{p c_2}\ln\frac{2}{\varepsilon}$ and $e\, m_2 p \ln(4/3) \ge \frac{e\ln(4/3)\ln 4}{c_2} \approx 28.77 > 1$. Hence $|\mathbb E[\hat w] - y| \le e^{-m_2 p c_2} + e^{-m_1 p c_{1,\mathrm{hi}}} \le \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon$. $\square$

*(Exact Binomial worst-case bias at $p = 1/2$, $m_1 = \lfloor N/2\rfloor$: `N=10 -> 3.61e-2`, `N=40 -> 2.75e-3`, `N=80 -> 2.57e-4`, `N=160 -> 5.62e-6`, `N=320 -> 7.53e-9`; at $p = 1$, exact bias is $0$ for all $N \ge 2$. Note: by Keane & O'Brien (1994), no exact unbiased classical Bernoulli factory exists for $x \mapsto x/p$ over $[0, p]$ because $f(p) = 1$; Theorem 2 sidesteps this via $\varepsilon$-approximate truncation plus two complementary probes $py$ and $p(1-y)$.)*

<a id="41-proposition-2-1"></a>
### 4.2 Proposition 2.1: Exact Finite-$N$ Fixed-Radius Emulation (`PROVED`)

> **Proposition 2.1 (Exact Zero-Error Interior-Radius Emulation on $\mathcal S_2$).**
> *Let $B = B_{r e^{i\phi}}$ be an unknown qubit $Z$-Schur channel with **known** interior radius $r \in (0, 1)$ and unknown phase $\phi \in [0, 2\pi)$. Then the full-control qubit quantum switch **$\mathcal S_2[A, B]$** can be simulated with **exact zero error ($\varepsilon = 0$)** for all $A \in \mathrm{CPTP}_2$ using $1$ call to $A$ and finite*
> $$N \;=\; 2\left\lceil\frac{2(2 - r^2)}{(1 - r)\, r^2}\right\rceil \;=\; O\!\left(\frac{1}{(1 - r)\, r^2}\right)$$
> *unentangled parallel calls to $B$. Moreover, using optimal covariant Holevo phase estimation on $\rho_\phi^{\otimes N}$, exact $\varepsilon = 0$ simulation is already attained at **$N = 4$** for $r = 0.5$ ($\tilde r = 0.515240 \ge 0.5$, explaining §3.6's `BBBBA` SDP `[-3.2e-5, +6.7e-5]`).*

**Proof (complete non-asymptotic argument).** Let $m := N/2 = \lceil\frac{2(2 - r^2)}{(1 - r)r^2}\rceil$. Sample a classical shift $\theta \sim \mathrm{Unif}[0, 2\pi)$ and a fair coin $b \in \{0, 1\}$. Prepare $N = 2m$ copies of $V_Z(e^{i\theta})|+\rangle$, apply $B_{r e^{i\phi}}$ to each to obtain $\rho_{\psi}^{\otimes 2m}$ where $\psi := \phi + \theta$ (since $V_Z(e^{i\theta})|0\rangle\langle 1|V_Z(e^{i\theta})^\dagger = e^{i\theta}|0\rangle\langle 1|$), and if $b = 1$ apply $X$ to every output (mapping $\rho_\psi \mapsto \rho_{-\psi}$). Set $\psi_b := (-1)^b \psi$. Measure $m$ copies in the $X$ basis ($\xi_j \in \{\pm 1\}$, $\mathbb E[\xi_j] = r\cos\psi_b$) and $m$ copies in the $-Y$ basis ($\eta_j \in \{\pm 1\}$, $\mathbb E[\eta_j] = r\sin\psi_b$). Put $\hat v := (\bar x, \bar y) := (\frac{1}{m}\sum \xi_j, \frac{1}{m}\sum \eta_j)$ with mean $v := r u$, $u := (\cos\psi_b, \sin\psi_b)$. Define $\hat\psi_b := \arg(\bar x + i\bar y)$ if $\hat v \ne 0$ (and $\mathrm{Unif}[0, 2\pi)$ if $\hat v = 0$), and output $\hat\phi := (-1)^b \hat\psi_b - \theta$.

By classical shift-randomization over $\theta$ and flip-randomization over $b$, the distribution of $\hat\phi - \phi \pmod{2\pi}$ is independent of $\phi$ and symmetric about $0$, so $\mathbb E[e^{i\hat\phi}] = \tilde r\, e^{i\phi}$ with **real** $\tilde r = \mathbb E[\cos(\hat\phi - \phi)]$. For every $\hat v \ne 0$, setting $\hat u := \hat v / \|\hat v\|_2$, the triangle and reverse-triangle inequalities give

$$\|\hat u - u\|_2 \;\le\; \big\|\hat u - \hat v/r\big\|_2 + \big\|\hat v/r - u\big\|_2 \;=\; \big|1 - \|\hat v/r\|_2\big| + \big\|\hat v/r - u\big\|_2 \;\le\; 2\big\|\hat v/r - u\big\|_2,$$

so $1 - \cos(\hat\psi_b - \psi_b) = \frac{1}{2}\|\hat u - u\|_2^2 \le \frac{2}{r^2}\|\hat v - v\|_2^2$ (and at $\hat v = 0$, LHS $\le 2 = \frac{2}{r^2}\|0 - v\|_2^2$ holds trivially as well!). Taking expectation using $\mathbb E[\|\hat v - v\|_2^2] = \frac{1 - r^2\cos^2\psi_b}{m} + \frac{1 - r^2\sin^2\psi_b}{m} = \frac{2 - r^2}{m}$ yields

$$1 - \tilde r \;\le\; \frac{2(2 - r^2)}{m\, r^2} \;\le\; 1 - r \qquad\Longrightarrow\qquad \tilde r \;\ge\; r.$$

Conditioned on $\hat\phi$, run the exact known-channel switch $\mathcal S_2[A, B_{(r/\tilde r) e^{i\hat\phi}}]$ (using 1 call to $A$ and 0 extra calls to $B$, since $r/\tilde r \in (0, 1]$ is known and $B_{(r/\tilde r)e^{i\hat\phi}}$ is a known convex mixture of $V_Z(e^{i\hat\phi})$ and $Z V_Z(e^{i\hat\phi})$). By linearity of $\mathcal S_2[A, \cdot]$, the average simulated channel is **identically** $B_{(r/\tilde r)\mathbb E[e^{i\hat\phi}]} = B_{r e^{i\phi}}$, giving $\varepsilon = 0$!

For $r = 0.5$, replacing sample-mean estimation by exact Holevo covariant $\mathrm{U}(1)$ measurement on $\rho_\phi^{\otimes N}$ yields exact certified overlaps $\tilde r = 0.250000$ ($N=1$), $0.353553$ ($N=2$), $0.450881$ ($N=3$; even optimal entangled Dicke probes give `0.451062 < 0.5`), and **`0.51524017 >= 0.5` at $N = 4$**! $\square$

*(Numerical remark: exact Holevo overlaps reach $\tilde r \ge r$ at **$N = 4$** for $r = 0.10, 0.25, 0.50$ [`0.1084, 0.2681, 0.5152`], $N = 5$ at $r = 0.75$ [`0.7757`], and $N = 7$ at $r = 0.90$ [`0.9042`], suggesting $N = O(1/(1-r))$ uniformly as $r \to 0^+$. Unproved remark / conjecture: an analogous finite-$N$ exact-emulation protocol should apply to known-depolarization unitaries $B = (1-p)\mathrm{Ad}_U + p\Omega$ in $N = O(d^2/p)$ calls via covariant unitary estimation plus extra depolarization, though we do not prove that scaling here.)*

<a id="42-corollary-2-2"></a>
### 4.3 Corollary 2.2: Sequential-Powering Barrier for $\mathrm{Cl}_1$ Identity Mixtures (`PROVED` / `CONDITIONAL BARRIER`)

Consider the entire `ASB-14` lower-bound family: $A_x = (1 - x)\mathrm{id}_2 + x\mathrm{Ad}_U$, $B_y = (1 - y)\mathrm{id}_2 + y\mathrm{Ad}_V$ with unknown $U, V \in \mathrm{Cl}_1$ (all 24 projective single-qubit Cliffords: 1 identity, 9 $\pi$-rotations, 6 $\pm\pi/2$-rotations, 8 $\pm 2\pi/3$-rotations) and unknown $x, y \in [0, 1]$, with Bloch matrix $M_U(x) := (1 - x)I_3 + x R_U$.

> **Corollary 2.2 (Repaired Dyadic Sequential Powering + Conditional Barrier).**
> 1. ***Pointwise and cross-$x$ Bloch separation (`PROVED`, numerically verified across all $\binom{23}{2} = 253$ distinct pairs):*** *Choose the power **$k^*(x) := \max\!\big(1, \lfloor \frac{1}{2x} \rfloor\big)$**. Across all $x \in [10^{-3}, 1]$ (and down to $x \to 0^+$), every pair $U \ne V \in \mathrm{Cl}_1 \setminus \{I\}$ stays separated by*
>    $$\min_{U \ne V \in \mathrm{Cl}_1 \setminus \{I\}} \big\|M_U(x)^{k^*(x)} - M_V(x)^{k^*(x)}\big\|_{\mathrm{op}} \;\ge\; 0.334384.$$
>    *(Critical fix over `round(1/x)`: using $k = \max(1, \mathrm{round}(1/x))$ **fails identically** for conjugate $\pm 2\pi/3$ pairs such as $U = HS, V = (HS)^\dagger$ at $x = 2/3$ [$k = 2$], because $\frac{1}{3} + \frac{2}{3} e^{\pm 2\pi i/3} = \pm i/\sqrt{3}$ has square $-1/3$ for both signs, giving $\|M_U(2/3)^2 - M_V(2/3)^2\|_{\mathrm{op}} = 0$! Setting $k^* = \max(1, \lfloor 1/(2x)\rfloor)$ keeps $k^* = 1$ for all $x \ge 1/2$ and keeps the accumulated rotation angle strictly inside $(0, \pi)$ for all $x \in (0, 1]$.)*
>
>    *Moreover, for **unknown** $x$, the **cross-$x$** separation between $(U, x_1)$ and $(V, x_2)$ (allowing $x_1 \ne x_2$ at the same stopping power $k = 2^j$) remains uniformly bounded away from zero:*
>    - *At $k = 1$, $x_1, x_2 \in [0.15, 1]$:* $\min_{U \ne V} \|M_U(x_1) - M_V(x_2)\|_{\mathrm{op}} \ge \mathbf{0.2121}$;
>    - *At $k \in \{2, 4, 8\}$, $k x_1, k x_2 \in [0.1, 0.8]$:* $\min_{U \ne V} \|M_U(x_1)^k - M_V(x_2)^k\|_{\mathrm{op}} \ge \mathbf{0.1239}$;
>    - *In the $x \to 0^+$ continuum limit ($M_U(t/k)^k \to e^{t(R_U - I_3)}$), $t_1, t_2 \in [0.15, 1.2]$:* $\ge \mathbf{0.1694}$.
> 2. ***Dyadic search + Theorem 2 (`PROVED`):*** *Sequentially probe dyadic powers $k = 1, 2, 4, \dots \le k_{\max} := \Theta\!\big(\frac{M}{\ln((\log M)/\varepsilon)}\big)$ using $R = \Theta(\ln((\log M)/\varepsilon))$ single-copy process-tomography repetitions per $k$ (producing estimate $\hat M_k$ with $\|\hat M_k - M_U(x)^k\|_{\mathrm{op}} \le 0.03$), stopping at the first $k$ where $\|\hat M_k - I_3\|_{\mathrm{op}} \ge c_0$ (say $c_0 = 0.25$). Whenever $x \ge \frac{C\ln(M/\varepsilon)}{M}$ (or symmetrically $y \ge \frac{C\ln(N/\varepsilon)}{N}$), stopping lands in the cross-$x$ separated window ($k x \in [0.1, 0.8]$ for $k \ge 2$, or $x \ge 0.15$ for $k = 1$), uniquely identifies $U \in \mathrm{Cl}_1 \setminus \{I\}$ via nearest-neighbor matching to $\{M_W(t)^k\}$ with failure probability $\le \varepsilon/4$ at total cost $\le 2 R k = O(\frac{1}{x}\ln\frac{\log M}{\varepsilon})$, and hands off to Theorem 2 ($p_U \in \{1/2, 3/4, 1\}$) to achieve full half-diamond error $\le \varepsilon$. On the residual corner $x \le \tilde O(1/M), y \le \tilde O(1/N)$, trivial $B_y \circ A_x$ has error $\le xy = \tilde O(\frac{1}{MN})$, giving $q = O(\frac{\log(1/\varepsilon)}{\sqrt{\varepsilon}})$.*
> 3. ***Conditional barrier (`CONDITIONAL BARRIER`):*** *All hardness of the entire `ASB-14` $\mathrm{Cl}_1$ family concentrates in the tiny corner $x \le \tilde O(1/M), y \le \tilde O(1/N)$. If there exists an $(M, N)$ comb achieving error $O(\frac{\lambda\mu}{MN})$ on $x \le \lambda, y \le \mu$ (cf. §3.6 small-ball SDPs), then the entire `ASB-14` $\mathrm{Cl}_1$ family is simulable in $\tilde O(\varepsilon^{-1/4})$ queries — so any proof targeting $Q_\varepsilon(\mathcal S_2) = \Omega(\varepsilon^{-1/2})$ should use **continuous** parameters (e.g., $\mathbb D^2$ or an annulus).*

---

<a id="5-one-branch-dpbt-and-schur"></a>
## 5. One-Branch Asymmetric Universal dPBT and Known-Basis Schur Upper Bounds (`ASB-41`)

Prior universal dPBT simulators (`ASB-23`, [07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) Prop. 2.1) and known-basis Schur simulators (`ASB-24`, Thm. 4.1) compile $\mathcal S_d[A, B]$ as $\mathcal S_d[A, B \circ T_N]$, pushing **both** control branches $|0\rangle_C$ and $|1\rangle_C$ through the teleportation noise $T_N$ and paying error $e_N := 1 - F_{\mathrm{ent}}(T_N)$. Below we execute **exact, noiseless $A \circ B$** on branch $|1\rangle_C$ while coherently sharing the **exact same $N$ parallel calls to $B$** — improving universal switch simulation for **every $d \ge 2$**, **every $N \ge 1$**, and **every $(A, B) \in \mathrm{CPTP}_d^2$** (including arbitrary rank-$d^2$ non-unital channels).

<a id="51-theorem-3"></a>
### 5.1 Theorem 3: One-Branch Asymmetric Universal dPBT Teleportation (`PROVED`)

> **Theorem 3 (One-Branch Universal dPBT Switch Simulator — All $d \ge 2$).**
> *Let $d \ge 2$, $N \ge 1$, and let $(\Psi_N, \{E_i\}_{i=1}^N)$ be **any** $S_N$- and $\mathrm{U}(d)$-covariant deterministic port-based teleportation (dPBT) protocol on $N$ port pairs $(A_i, B_i)_{i=1}^N$ ($\dim = d$) with entanglement fidelity $F_d(N) \in (0, 1]$ and infidelity $e_N := 1 - F_d(N)$ (for optimal qubit dPBT, $F_2^*(N) = \cos^2\frac{\pi}{N+2}$, $e_N = \sin^2\frac{\pi}{N+2}$).*
> 1. *(Exact fixed-split $(1, N)$ circuit `B^N -> A`)* *There exists an explicit fixed-order quantum comb $\mathcal Q_N^{(B)}$ making $N$ parallel calls to $B$ followed by $1$ call to $A$ whose exact action on every $(A, B) \in \mathrm{CPTP}_d^2$ (Kraus operators $\{K_\alpha\}, \{L_\beta\}$) and every input $\rho_{CT} = \sum_{a,b\in\{0,1\}} |a\rangle\langle b|_C \otimes \rho_{ab}$ is*
>    $$\mathcal Q_N^{(B)}[A, B](\rho_{CT}) \;=\; \begin{pmatrix} (B \circ \mathcal E_{\mathrm{PBT}} \circ A)(\rho_{00}) & \sqrt{F_d(N)}\,\sum_{\alpha,\beta} L_\beta K_\alpha\,\rho_{01}\, L_\beta^\dagger K_\alpha^\dagger \\ \sqrt{F_d(N)}\,\sum_{\alpha,\beta} K_\alpha L_\beta\,\rho_{10}\, K_\alpha^\dagger L_\beta^\dagger & (A \circ B)(\rho_{11}) \end{pmatrix}, \tag{5}$$
>    *where $\mathcal E_{\mathrm{PBT}} = p_N \mathrm{id}_d + (1 - p_N)\Omega$ with $1 - p_N = \frac{d^2}{d^2 - 1} e_N > 0$ (valid even if $F_d(N) < d^{-2}$, i.e., $p_N < 0$).*
> 2. *(Exact full half-diamond error on fixed-$|+\rangle_C$ switch $\mathcal S_+$ — fixed split $(1, N)$)*
>    $$\sup_{A, B \in \mathrm{CPTP}_d} \frac{1}{2}\big\|\mathcal Q_N^{(B)}[A, B] - \mathcal S_+[A, B]\big\|_\diamond \;=\; f_+(e_N) \;:=\; \frac{e_N}{4} + \frac{1}{2}\sqrt{\frac{e_N^2}{4} + \big(1 - \sqrt{1 - e_N}\big)^2} \;=\; \frac{1 + \sqrt{2}}{4}\, e_N + O(e_N^2). \tag{6}$$
>    *(Error ratio $\frac{1+\sqrt{2}}{4} \approx \mathbf{0.603553}$; query multiplier $\sqrt{\frac{1+\sqrt{2}}{4}} \approx 0.776887$, i.e., **$1.287\times$ fewer queries**. On arbitrary control $\mathcal S_d$, $\mathcal Q_N^{(B)}$ has exact error $e_N$, attained at $|0\rangle_C$.)*
> 3. *(Exact full half-diamond error on **full-control** $\mathcal S_d$ — 50/50 variable-split mixture)* *Put $\bar{\mathcal Q}_N := \frac{1}{2}\mathcal Q_N^{(B)} + \frac{1}{2}\mathcal Q_N^{(A)}$ (flip a fair coin to run `B^N -> A` or `A^N -> B`; every run uses $q = N + 1$ queries; **at $q = 2$ ($N = 1$), both branches have split $(1, 1)$, so $\bar{\mathcal Q}_1$ lies inside fixed-split $\mathrm{QC\text{-}CC}(1, 1)$!**). Then*
>    $$\sup_{A, B \in \mathrm{CPTP}_d} \frac{1}{2}\big\|\bar{\mathcal Q}_N[A, B] - \mathcal S_d[A, B]\big\|_\diamond \;=\; f_{\mathrm{mix}}(e_N) \;:=\; \frac{1}{2}\!\left(1 - \sqrt{1 - e_N} + \frac{e_N}{2}\right) \;=\; \frac{1}{2}\, e_N + \frac{1}{16}\, e_N^2 + O(e_N^3). \tag{7}$$
>    *(Exact **$0.500000\times$** asymptotic error $\implies$ **$\sqrt{2}\times$ fewer queries** for **all $d \ge 2$**! At $q = 2$ ($N = 1$), $e_1 = 1 - d^{-2}$ gives exact error $\frac{3}{4} - \frac{1}{2d} - \frac{1}{4d^2}$, equaling **`7/16 = 0.4375 < 1/2`** at $d = 2$!)*

**Proof.**

- **Part 1 (Schur's-lemma port-sharing construction):** By $\mathrm{U}(d)$-covariance of dPBT, $(U^{*\otimes N}_{A^N} \otimes U^{\otimes N}_{B^N})|\Psi_N\rangle = |\Psi_N\rangle$ (total $\mathrm{U}(1)$ charge $0$, so no phase character), and $U_X \otimes U^{*\otimes N}_{A^N}$ commutes with $E_i$ (hence with $\sqrt{E_i}$). For each $i \in \{1, \dots, N\}$ and $j, m \in \{0, \dots, d-1\}$, define $|\phi^{(i)}_{j,m}\rangle_{XA^N B_{-i}} := \sqrt{E_i}_{XA^N}|j\rangle_X \otimes \langle m|_{B_i}|\Psi_N\rangle_{A^N B^N}$ and
  $$|v_i\rangle_{XA^N B_{-i}} \;:=\; \frac{1}{d}\sum_{m=0}^{d-1} |\phi^{(i)}_{m,m}\rangle, \qquad |\xi_i\rangle_{XA^N B_{-i}} \;:=\; \frac{|v_i\rangle}{\|v_i\|}.$$
  By definition of entanglement fidelity and $S_N$-symmetry, $\sum_{i=1}^N \|v_i\|^2 = F_d(N) > 0$, so $\|v_i\| = \sqrt{F_d(N)/N} > 0$ (even when $N < d^2$ and $E_i$ has a nontrivial kernel!). Under $W_U := U_X \otimes U^{*\otimes N}_{A^N} \otimes U^{\otimes(N-1)}_{B_{-i}}$, we have $W_U|\phi^{(i)}_{j,m}\rangle = \sum_{j',m'} U_{j',j} U^*_{m',m}|\phi^{(i)}_{j',m'}\rangle$; summing $j = m$ shows $W_U|v_i\rangle = |v_i\rangle$, hence $W_U|\xi_i\rangle = |\xi_i\rangle$. Thus the $d\times d$ overlap matrix $G^{(i)}_{jm} := \langle\xi_i|\phi^{(i)}_{j,m}\rangle$ satisfies $G^{(i)} = U^\top G^{(i)} U^*$ for all $U \in \mathrm{U}(d)$. By Schur's lemma, $G^{(i)} = c_i I_d$; taking the trace gives $d c_i = d\langle\xi_i|v_i\rangle = d\|v_i\| \implies G^{(i)}_{jm} = \delta_{jm}\sqrt{F_d(N)/N}$.

  Execute the causal comb $\mathcal Q_N^{(B)}$ (`B^N -> A`) on registers $(C, T, M_T, I, X, A^N, B^N)$ (with $I$ spanned by $\{|1\rangle, \dots, |N\rangle\}$):
  1. **Pre-processing isometry $V_0$:**
     - $|0\rangle_C|\psi\rangle_T \mapsto |0\rangle_C|\psi\rangle_{M_T}|\Psi_N\rangle_{A^N B^N}|1\rangle_I|0\rangle_X$;
     - $|1\rangle_C|\psi\rangle_T \mapsto |1\rangle_C \frac{1}{\sqrt N}\sum_{i=1}^N |i\rangle_I |\psi\rangle_{B_i} |\xi_i\rangle_{XA^N B_{-i}} |0\rangle_{M_T}$ *(fixed and independent of $A, B, |\psi\rangle$)*.
  2. **Parallel call $B^{\otimes N}$** on $B_1\dots B_N \to B'_1\dots B'_N$.
  3. **Middle unitary $V_1$:** if $C = 0$, route $M_T \to A_{\mathrm{in}}$; if $C = 1$, controlled on $I = i$, swap $B'_i \leftrightarrow M_T$ (feeding $B'_i$ into $A_{\mathrm{in}}$ and placing $|0\rangle$ in slot $B'_i$).
  4. **Call $A$** on $A_{\mathrm{in}} \to A_{\mathrm{out}}$.
  5. **Post-processing isometry $V_2$:** if $C = 0$, swap $A_{\mathrm{out}} \leftrightarrow X$ (placing $A_{\mathrm{out}}$ into $X$ and $|0\rangle$ into the $T_{\mathrm{out}}$ wire), apply the Naimark isometry $|1\rangle_I|\phi\rangle_{XA^N} \mapsto \sum_{i=1}^N |i\rangle_I \otimes \sqrt{E_i}_{XA^N}|\phi\rangle_{XA^N}$, and controlled on $I = i$ swap $B'_i \leftrightarrow T_{\mathrm{out}}$ (leaving $|0\rangle$ in slot $B'_i$); if $C = 1$, route $A_{\mathrm{out}} \to T_{\mathrm{out}}$ (slot $B'_i$ already holds $|0\rangle$).
  6. **Trace out** $(I, X, A^N, B'^N)$.

  For Kraus tuple $(\alpha, \vec\beta)$, index $i \in [N]$, and environment basis state $|e\rangle_{XA^N B_{-i}}$, the Kraus blocks are $M^{(0)}_{i,\alpha,\vec\beta,e} = \sum_{j,m} L_{\beta_i}|m\rangle\langle j|K_\alpha\,\langle e|(I_{XA^N}\otimes L_{\beta_{-i}})|\phi^{(i)}_{j,m}\rangle$ and $M^{(1)}_{i,\alpha,\vec\beta,e} = \frac{1}{\sqrt N} K_\alpha L_{\beta_i}\,\langle e|(I_{XA^N}\otimes L_{\beta_{-i}})|\xi_i\rangle$. Because $B$ is trace-preserving, $\sum_{\beta_{-i}} L_{\beta_{-i}}^\dagger L_{\beta_{-i}} = I_{B_{-i}}$ cancels $L_{\beta_{-i}}$ identically in every block: $(0,0)$ yields $B \circ \mathcal E_{\mathrm{PBT}} \circ A$, $(1,1)$ yields $\frac{1}{N}\sum_{i=1}^N \langle\xi_i|\xi_i\rangle (A \circ B) = A \circ B$, and $(0,1)$ yields $\frac{1}{\sqrt N}\sum_{i=1}^N \sum_{j,m} G^{(i)}_{jm} \sum_{\alpha,\beta_i} L_{\beta_i}|m\rangle\langle j|K_\alpha\,\rho_{01}\,L_{\beta_i}^\dagger K_\alpha^\dagger = \sqrt{F_d(N)}\sum_{\alpha,\beta} L_\beta K_\alpha\,\rho_{01}\,L_\beta^\dagger K_\alpha^\dagger$.

- **Parts 2 & 3 (Exact full half-diamond proof via Cauchy–Schwarz PSD split):** Let $V_A : T \to T E_A$ and $V_B : T \to T E_B$ be Stinespring isometries of $A, B$, and define the dilated difference map $\widetilde\Delta_N^{(B)}$ passing $E_A, E_B$ around the other gate and $\mathcal E_{\mathrm{PBT}}$ (so $\Delta_N^{(B)}[A, B] = \operatorname{Tr}_{E_A E_B}\circ\widetilde\Delta_N^{(B)}$; tracing out $E_A E_B$ cannot increase trace norm). Take any pure input $|\chi\rangle_{CTR} = c|0\rangle|\psi_0\rangle + s|1\rangle|\psi_1\rangle$ ($c, s \ge 0, c^2 + s^2 = 1$). Let $V_A|\psi_0\rangle = \sum_{k=0}^{d-1}\sqrt{s_k}|u_k\rangle_T|f_k\rangle_{E_A R}$ be a Schmidt decomposition ($s = (s_0,\dots,s_{d-1}) \in \Delta_d$, completing $\{|f_k\rangle\}$ to an orthonormal set whenever some $s_k = 0$), $|w_1\rangle := (V_A \otimes I)(V_B \otimes I)|\psi_1\rangle$, and $t := 1 - \sqrt{1 - e_N}$. Since $V_B$ is isometric, $\{V_B|u_j\rangle|f_k\rangle\}_{j,k\in[d]}$ are orthonormal:
  - In block $(0,0)$, the $d(d-1)$ terms $j \ne k$ form a diagonal PSD matrix of trace $c^2(1 - p_N)\frac{d-1}{d}$.
  - On $\mathrm{span}\{|0\rangle V_B|u_k\rangle|f_k\rangle\}_{k\in[d]} \oplus \mathrm{span}\{|1\rangle|w_1\rangle\}$, the remaining $(d+1)\times(d+1)$ block is
    $$M(s) \;=\; \begin{pmatrix} c^2(1 - p_N)\big(\frac{1}{d}\mathrm{diag}(s) - |\sqrt s\rangle\langle\sqrt s|\big) & -cs\, t\, |\sqrt s\rangle \\ -cs\, t\, \langle\sqrt s| & 0 \end{pmatrix}.$$
  By Cauchy–Schwarz ($|\sum_{k=0}^{d-1} 1\cdot\sqrt{s_k} x_k|^2 \le d\sum_{k=0}^{d-1} s_k |x_k|^2$ for all $x \in \mathbb C^d$),
  $$R(s) \;:=\; \frac{1}{d}\mathrm{diag}(s) - \frac{1}{d^2}|\sqrt s\rangle\langle\sqrt s| \;\succeq\; 0, \qquad \operatorname{Tr}[R(s)] \;=\; \frac{d - 1}{d^2}.$$
  Substituting $\frac{1}{d}\mathrm{diag}(s) = \frac{1}{d^2}|\sqrt s\rangle\langle\sqrt s| + R(s)$ and $(1 - p_N)(1 - d^{-2}) = e_N$ splits $M(s)$ into $c^2(1 - p_N) R(s) \oplus 0 \succeq 0$ plus the exact $2\times 2$ block $\begin{pmatrix}-c^2 e_N & -cs\, t\\ -cs\, t & 0\end{pmatrix}$. By the triangle inequality and $(1 - p_N)(\frac{d-1}{d} + \frac{d-1}{d^2}) = e_N$,
  $$\frac{1}{2}\big\|\Delta_N^{(B)}(|\chi\rangle\langle\chi|)\big\|_1 \;\le\; \frac{1}{2}\!\left(c^2 e_N + \sqrt{c^4 e_N^2 + 4 c^2 s^2 t^2}\right).$$
  At $c^2 = s^2 = \frac{1}{2}$ this equals $f_+(e_N)$, with exact equality at $A = B = \mathrm{id}_d, |\psi_0\rangle = |\psi_1\rangle = |\Phi_d^+\rangle$ (where $s = \frac{1}{d}\mathbf 1$ makes $R(s) \perp |\sqrt s\rangle$). For arbitrary $c^2 \in [0, 1]$, since $t \le e_N$, $(2e_N - c^2 e_N)^2 - (c^4 e_N^2 + 4 c^2(1 - c^2)t^2) = 4(1 - c^2)(e_N^2 - c^2 t^2) \ge 0$, proving $\le e_N$.

  For **Part 3** ($\bar{\mathcal Q}_N$), applying $R(s_0) \succeq 0$ on $C = 0$ and $R(s_1) \succeq 0$ on $C = 1$ gives
  $$\frac{1}{2}\big\|\bar\Delta_N(|\chi\rangle\langle\chi|)\big\|_1 \;\le\; \frac{1}{2}\!\left(\frac{c^2 + s^2}{2}\, e_N + \left\|\begin{pmatrix}-\frac{c^2}{2} e_N & -cs\, t\\ -cs\, t & -\frac{s^2}{2} e_N\end{pmatrix}\right\|_1\right).$$
  This $2\times 2$ matrix has trace $-\frac{e_N}{2}$ and determinant $c^2 s^2(\frac{e_N^2}{4} - t^2) \le 0$ (since $(1 - e_N/2)^2 \ge 1 - e_N \implies t \ge \frac{e_N}{2}$ for all $e_N \in [0, 1]$). Its eigenvalues have opposite signs, so its trace norm is $\sqrt{\frac{e_N^2}{4} + 4 c^2 s^2(t^2 - \frac{e_N^2}{4})} \le t$ (maximized at $4c^2 s^2 = 1$, i.e., $|+\rangle_C$). Hence $\frac{1}{2}\|\bar\Delta_N\|_\diamond \le \frac{1}{2}(t + \frac{e_N}{2}) = f_{\mathrm{mix}}(e_N)$, with exact equality at $A = B = \mathrm{id}_d, |+\rangle_C|\Phi_d^+\rangle_{TR}$. $\square$

*(Verified via literal full-Hilbert-space unitary/isometry circuit reconstruction $(V_0, B^{\otimes N}, V_1, A, V_2)$ to $\le 8.38\times 10^{-16}$ at $d=2, N=1,2$ and $d=3, N=1$, brute-force Kraus summation to $\le 3.12\times 10^{-15}$ up to $d=2, N=3$ and $d=3, N=2$, and Watrous diamond-norm SDPs on maximally non-unital channels.)*

#### Universal Full-$\mathrm{CPTP}_d^2$ Comparison Table

*(Scope note: $\mathcal M_N$ of `proofs/07` Thm. 3.2 is fixed-split $(1, N)$ on full control $\mathcal S_2$; $\mathcal Q_N^{(B)}$ is fixed-split $(1, N)$ on fixed $|+\rangle_C$ ($\mathcal S_+$); $\bar{\mathcal Q}_N$ is a 50/50 variable-split $(1, N)/(N, 1)$ mixture on **full control $\mathcal S_d$** — and at **$q = 2$ ($N = 1$)**, $\bar{\mathcal Q}_1$ is **fixed-split $\mathrm{QC\text{-}CC}(1, 1)$**!)*

| $q = N+1$ | $N$ | Std `dPBT` ($e_N$) | $\mathcal M_N$ (`proofs/07` Table 3.1) | **$\mathcal Q_N^{(B)}$ on $\mathcal S_+$** *(fixed split)* | **$\bar{\mathcal Q}_N$ on full $\mathcal S_2$** *(50/50)* |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **2** | 1 | `0.750000` | `0.500000` *(trivial)* | `0.500000` | **`0.437500` (`= 7/16 < 1/2`, fixed-split!)** |
| **3** | 2 | `0.500000` | `0.31998` | **`0.317540`** | **`0.271447`** *(−15.2% vs. $\mathcal M_2$)* |
| **4** | 3 | `0.345492` | `0.25336` | **`0.215132`** *(−15.1%)* | **`0.181864`** *(−28.2% vs. $\mathcal M_3$)* |
| **5** | 4 | `0.250000` | `0.19972` | **`0.154116`** *(−22.8%)* | **`0.129487`** *(−35.2% vs. $\mathcal M_4$)* |
| **6** | 5 | `0.188255` | `0.15900` | **`0.115378`** *(−27.4%)* | **`0.096579`** *($< 0.10$ at $q = 6$!)* |
| **10** | 9 | `0.079373` | — | **`0.048198`** | **`0.040097`** |
| **20** | 19 | `0.022214` | — | **`0.013429`** | **`0.011138`** |
| **Asymp. $d=2$** | $N\sqrt{\varepsilon}\to$ | $\pi \approx 3.14159$ | $\pi \approx 3.14159$ | **`2.44066`** | **`2.22144`** ($\pi/\sqrt{2}$) |
| **Asymp. `n_sharp` (all $d$)** | $N\sqrt{\varepsilon}/d^2\to$ | $\frac{3\pi}{2} \approx 4.712$ | — | **`3.661`** | **`3.332`** ($\frac{3\pi}{2\sqrt{2}}$) |
| **Asymp. gap-box (all $d$)** | $N\sqrt{\varepsilon}/d^2\to$ | $2.065$ | — | **`1.604`** | **`1.460`** ($\sqrt{\frac{27}{125}}\,\pi$) |

<a id="52-theorem-4"></a>
### 5.2 Theorem 4: Sharpened & One-Branch Known-Basis Schur Teleportation (`PROVED`)

> **Theorem 4 (Sharpened & One-Branch Known-Basis Schur Simulator — All $d \ge 2$).**
> *Let $B(|j\rangle\langle k|) = c_{jk}|j\rangle\langle k|$ be an unknown computational-basis Schur multiplier channel on $\mathbb C^d$ ($C \succeq 0, c_{jj} = 1$), let $A \in \mathrm{CPTP}_d$ be completely arbitrary, and let **$M \ge 2$** be an integer.*
> 1. *(Removing $n_j \ge 1$ in `proofs/07` Thm. 4.1 — saving $d$ queries)* *In $V_{\mathrm{Schur}}$, mapping $n_j(x) = 0$ to $|j\rangle_X \otimes |\mathrm{fail}, j, x\rangle$ acts **exactly** on diagonal entries $|j\rangle\langle j|$ (since $B(|j\rangle\langle j|) = |j\rangle\langle j|$ requires no port!). Taking product sine weights $g_k := \frac{2}{M+1}\sin^2\frac{(k+1)\pi}{M+1}$ ($k = 0, \dots, M-1$, $\sum_{k=0}^{M-1} g_k = 1$, exact overlap $t_0 := \sum_{k=0}^{M-2}\sqrt{g_k g_{k+1}} = \cos\frac{\pi}{M+1}$, $\epsilon_g := 1 - t_0$) on $n_a \in \{0, \dots, M-1\}$ ($a \le d - 2$) sets **$N = (d - 1)(M - 1) \ge d - 1 \ge 1$** instead of $(d - 1)M + 1$, saving **$d$ queries for every $d \ge 2$**. At $d = 2$: $N = M - 1$, symmetric error $e_s(N) = \frac{1}{2}(1 - \cos\frac{\pi}{N+2}) = \sin^2\frac{\pi}{2(N+2)} \sim \frac{\pi^2}{4(N+2)^2}$, cutting $q(\varepsilon = 0.01)$ from `18` (`proofs/07` Thm. 4.1) to `17` (denominator $M \to M+1$) to **`15`** (removing $n_j \ge 1$), and unlocking $N = 1, 2$.*
> 2. *(One-branch asymmetric Schur `B^N -> A`)* *Symmetrize $\bar q_{\vec n} := \frac{1}{d!}\sum_{\pi \in S_d} q_{\pi(\vec n)}$ (by concavity of $\sqrt{ab}$, off-diagonal overlap $t \ge 1 - \frac{2(d-1)}{d}\epsilon_g$). On $|1\rangle_C$, feed target $T$ into a uniformly random port $i \in [N]$ and prepare the $(N-1)$-port state $|\psi_{N-1}\rangle$ with type weights $r_{\vec m} \propto \big(\sum_{j=0}^{d-1}\sqrt{\bar q_{\vec m + e_j}}\big)^2$ on $B_{-i}$. Both branches share port $B_i$ identically, yielding $(1,1) = A \circ B$, $(0,0) = B \circ \bar T_N \circ A$ ($\bar T_N = t\,\mathrm{id}_d + (1 - t)\Delta_Z$), and $(0,1) = \gamma\,\mathcal S_{01}[A, B]$ with*
>    $$\gamma \;=\; \sqrt{\frac{(1 - p_0) + (d - 1)t}{d}} \;=\; \sqrt{1 - e_s - \frac{p_0}{d}}, \qquad e_s := \frac{d - 1}{d}(1 - t), \qquad p_0 := \Pr_{\bar q}[n_0 = 0] = O(M^{-3}).$$
>    *Setting $t_s := 1 - \gamma \ge 1 - \sqrt{1 - e_s} \ge \frac{e_s}{2}$, the exact full half-diamond norms are:*
>    - ***Fixed-split $(1, N)$ on $\mathcal S_+$ (arbitrary $A \in \mathrm{CPTP}_d$):*** $\frac{e_s}{4} + \frac{1}{2}\sqrt{\frac{e_s^2}{4} + t_s^2} = \frac{1+\sqrt{2}}{4} e_s + O(M^{-3})$ (at $d = 2$: $N\sqrt{\varepsilon} \to \frac{\pi}{2}\sqrt{\frac{1+\sqrt{2}}{4}} \approx \mathbf{1.22033}$, $q(\varepsilon = 0.01) = \mathbf{12}$; all $d$: $\sim 2.441\, d/\sqrt{\varepsilon}$).
>    - ***50/50 variable-split on full $\mathcal S_d$ (both $A, B$ known-basis Schur, possibly in different bases):*** $\frac{1}{2}(t_s + \frac{e_s}{2}) = \frac{1}{2} e_s + O(M^{-3})$ (at $d = 2$: $N\sqrt{\varepsilon} \to \frac{\pi}{2\sqrt{2}} \approx \mathbf{1.11072}$, $q(\varepsilon = 0.01) = \mathbf{11}$; all $d$: $\sim \frac{\pi}{\sqrt 2} d/\sqrt{\varepsilon} \approx 2.221\, d/\sqrt{\varepsilon}$).

**Proof note (non-Schmidt computational-basis expansion).** In the Stinespring proof of Part 2, expand $V_A|\psi_0\rangle = \sum_{k=0}^{d-1} |k\rangle_T |\tilde f_k\rangle_{E_A R}$ in the **computational basis** $\{|k\rangle_T\}$ (rather than a Schmidt basis!), writing $s_k := \|\tilde f_k\|^2$ ($\sum_k s_k = 1$) and $|\hat f_k\rangle := |\tilde f_k\rangle / \sqrt{s_k}$ (arbitrary unit vector if $s_k = 0$). Because $B$ is a computational-basis Schur channel, its Stinespring isometry has the form $V_B|k\rangle_T = |k\rangle_T |\beta_k\rangle_{E_B}$, so the vectors $\{V_B|k\rangle_T |\hat f_k\rangle_{E_A R}\}_{k=0}^{d-1}$ remain **strictly orthonormal** solely from $\langle j|k\rangle_T = \delta_{jk}$, even though $\{|\hat f_k\rangle\}$ need not be orthogonal! Applying $\Delta_Z(|\sqrt s\rangle\langle\sqrt s|) - \frac{1}{d}|\sqrt s\rangle\langle\sqrt s| = d\cdot R(s) \succeq 0$ (trace $\frac{d-1}{d}$) reproduces the exact same $2\times 2$ reduction as Theorem 3, with equality attained at $A = B = \mathrm{id}_d, |+\rangle_C|\Phi_d^+\rangle_{TR}$. (Verified by brute-force Choi Kraus summation at $d = 2, N = 1..4$ to $< 10^{-13}$ and $d = 3, M = 2, N = 2$ to `7.82e-16`.) $\square$

*(Baseline note: in the table below, the `proofs/07 Thm. 4.1` column uses the **actual** formula of [07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) §2.2 & §4.2, namely $e_s^{\mathrm{p07}}(N) = \frac{1}{2}\frac{M - 1}{M}(1 - \cos\frac{\pi}{M})$ with $M = N - 1 \ge 2$, using $g_k = \frac{2}{M}\sin^2\frac{(k+1)\pi}{M}$. Note also `proofs/07` line 224 quoted $\pi/\sqrt{\varepsilon}$ at $d = 2$, whereas its own formula $N \sim \frac{\pi(d-1)^2}{d\sqrt{\varepsilon}}$ already gives $\frac{\pi}{2\sqrt{\varepsilon}} \approx 1.57080/\sqrt{\varepsilon}$.)*

| Qubit Schur $q$ | $N$ | `proofs/07` Thm. 4.1 *(denom $M = N-1$)* | `sym n>=0` ($e_s$) | **1-br $\mathcal S_+$** *(arb. $A$)* | **50/50 full $\mathcal S_2$** *(both Schur)* | SDP `B^N A` LB (§3.3) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **2** | 1 | N/A | `0.250000` | `0.221726` | `0.208947` | `0.173255` |
| **3** | 2 | N/A | `0.146447` | `0.118478` | `0.109835` | `0.086009` |
| **4** | 3 | `0.250000` | `0.095492` | `0.073052` | `0.066869` | `0.051074` |
| **5** | 4 | `0.166667` | `0.066987` | `0.049325` | `0.044691` | `0.033208` |
| **6** | 5 | `0.109835` | `0.049516` | `0.035461` | `0.031861` | `0.019899` |
| **11** | 10 | `0.026803` | `0.017037` | `0.011365` | **`0.009946`** *($< 0.01$!)* | — |
| **12** | 11 | `0.022025` | `0.014529` | **`0.009617`** *($< 0.01$!)* | `0.008389` | — |
| **15** | 14 | `0.013411` | **`0.009607`** *($< 0.01$!)* | `0.006249` | `0.005407` | — |
| **17** | 16 | `0.010198` | `0.007596` | `0.004900` | `0.004222` | — |
| **18** | 17 | **`0.009007`** *($< 0.01$!)* | `0.006819` | `0.004383` | `0.003770` | — |

*(Remark: at $N = 2$ ($q = 3$), mixing symmetric $n \ge 0$ Schur with $C_{u3}^{\Phi^+}$ of `ASB-23` [error $\frac{1-r^2}{4}$] lowers full-control error for arbitrary $A \in \mathrm{CPTP}_2$ from `0.14645` to `0.10971` at $\alpha = 0.28108$.)*

---

<a id="6-literature-and-open-problems"></a>
## 6. Literature Context, Open Problems, and Verification Reference

### 6.1 Literature Notes
- **One-branch asymmetric dPBT (`ASB-41`, Thm. 3):** Extends covariant dPBT (Ishizaka & Hiroshima PRL 2008 / PRA 2009; Christandl et al. CMP 2021, [arXiv:1809.10751](https://arxiv.org/abs/1809.10751); Yang–Renner–Chiribella PRL 2020, [arXiv:2007.10363](https://arxiv.org/abs/2007.10363); Yoshida–Soeda–Murao [arXiv:2408.11902](https://arxiv.org/abs/2408.11902) & [arXiv:2512.21260](https://arxiv.org/abs/2512.21260)) by coherently sharing port calls between the noiseless $|1\rangle_C$ branch and teleported $|0\rangle_C$ branch, breaking $1/2$ down to $7/16 = 0.4375$ on all of $\mathrm{CPTP}_2^2$ at $q = 2$.
- **Unflagged two-stage Bernoulli factory (`ASB-40`, Thm. 2):** Contrasts with classical exact Bernoulli factory impossibility at $f(p) = 1$ (Keane & O'Brien 1994) and coherent quoin-manipulation quantum Bernoulli factories (Dale, Jennings & Rudolph, Nat. Commun. 2015); here independent single-copy projective probes with two-stage classical feed-forward and truncation suffice.
- **1-Pauli causal witnesses (`ASB-38`, Thm. 1):** Standard causal witnesses (Araújo et al. NJP 2015; Branciard et al. Sci. Rep. 2016) live in the unreduced 128D process-matrix space; compressing to 32D diagonal slots via Wechs et al. (PRX Quantum 2, 030320) yields the minimal single-Pauli pair $(-YZYII, +YYZII)$.

### 6.2 Open Problems (`OPEN`)
1. **True asymptotic exponent of alternating `(AB)^k` on $X$-Schur $\times$ $Z$-Schur (`q^{-2}` vs. `q^{-3}` vs. `q^{-4}`):** Either construct an explicit alternating circuit with controlled $H_{XZ}^\perp$ leakage $\propto (1 - r_A^2)(1 - r_B^2)$ beating $O(k^{-2})$, or prove a continuous-$\mathbb D^2$ matrix-polynomial lower bound on $\{(0,0)\} \cup (\partial\mathbb D\times\{0\}) \cup (\{0\}\times\partial\mathbb D)$.
2. **Continuous-$\mathbb D^2$ certificate at $q = 6$ & tighter $q = 7, 8$ SDPs:** Tighten `ABABAB` (`[0.00443, 0.00820]` on $T=49$) on a denser grid and resolve `BABABAB`, `ABABABAB` (4 real blocks of size $512\times 512$).
3. **Small-ball exponent $\varepsilon^*(M, N; \lambda)/\lambda^2$:** Determine whether `ABAB...` achieves $\Theta(\lambda^2/(MN))$ on $x, y \le \lambda$ (which by Cor. 2.2 would put the entire `ASB-14` $\mathrm{Cl}_1$ family in $\tilde O(\varepsilon^{-1/4})$!).
4. **Optimality of $7/16$ at $q = 2$ and hybridizing Theorem 3 with $C_{u3}^{\Phi^+}$:** Test whether $7/16 = 0.4375$ is the exact minimax half-diamond error of $\mathrm{QC\text{-}CC}(1,1)$ on $\mathrm{CPTP}_2^2$, and mix $\bar{\mathcal Q}_N$ with $\frac{1}{2}(C_{u3}^{(B)} + C_{u3}^{(A)})$ to push $q = 3, 4, 5$ even lower.

### 6.3 Verification Reference

All symbolic $\mathbb Q[i]$ identities, strictly truncated `Fraction` lower-bound entries, literal Kraus/isometry checks for Theorems 3–4, corrected full-disk zero-leakage brackets, Bernoulli-factory checks, and repaired $\mathrm{Cl}_1$ powering checks for **ASB-38** through **ASB-41** are consolidated in [`checks/verify_milestone2.py`](../checks/verify_milestone2.py) (recording summary output in [`evidence/validation_milestone2.json`](../evidence/validation_milestone2.json)).
