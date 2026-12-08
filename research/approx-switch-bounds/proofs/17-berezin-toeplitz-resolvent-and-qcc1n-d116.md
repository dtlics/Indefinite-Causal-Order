# Berezin–Toeplitz Separability of the PBT Resolvent, Deterministic SWAP-Compression, and Single-Oracle $\mathrm{QC\text{-}CC}(1, N)$ Lower Bounds up to $d^{11/6}/\sqrt{\varepsilon}$

> **Status & Disclaimer:** Exploratory, self-contained analytical proofs covering **ASB-62**, **ASB-63**, **ASB-64**, and **ASB-65** (see [`RESULTS.md`](../RESULTS.md)), cross-checked symbolically over $\mathbb Q(d)$, via exact rational arithmetic, to high precision, and on live dynamic-order quantum combs by [`checks/verify_milestone4.py`](../checks/verify_milestone4.py). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.** All proofs incorporate every first-pass adversarial audit repair and independent second-pass micro-correction (including strict directional rounding for every reported numerical constant), and strictly tighten the single-oracle $\mathrm{QC\text{-}CC}(1, N)$ lower bounds and resolvent partial-transpose constants of [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) (`ASB-42`–`ASB-44`).

---

## Contents

1. [Overview, Headline Progression, and Continuous $(d, \varepsilon)$ Phase Diagram](#1-overview-and-phase-diagram)
2. [Preliminaries, Normalization Conventions, and Upstream Schur–Weyl Tools](#2-preliminaries)
3. [Engine 1: Berezin–Toeplitz Upper Symbol, Separability, Choi–Hölder & Meckes LSI (**ASB-62**)](#3-engine-1-berezin-toeplitz)
4. [Engine 2: Deterministic SWAP-Compression & Quadratic $V_{S_1}\times V_{S_1}$ Bound (**ASB-63**)](#4-engine-2-swap-compression)
5. [Engine 3: Undamped Hybrid-Norm Causal Banach Contraction & Sharper Damped Contraction (**ASB-63**)](#5-engine-3-undamped-contraction)
6. [Single-Oracle $\mathrm{QC\text{-}CC}(1, N)$: Theorems 3–4 and Corollaries 3.1 & 4.1 (**ASB-64**, **ASB-65**)](#6-single-oracle-qcc1n)
7. [Hard-Family Unitarity & Either-Unitary Cross-Compatibility (**ASB-65**)](#7-either-unitary-compatibility)
8. [Refuted Avenues Toward $\theta = 1$, Latent `12` Note, and Exact Open Frontier (**ASB-65**)](#8-refutations-and-open-frontier)
9. [Certified Constant Table and Proved vs. Open Status Matrix](#9-constants-and-status-matrix)

---

<a id="1-overview-and-phase-diagram"></a>
## 1. Overview, Headline Progression, and Continuous $(d, \varepsilon)$ Phase Diagram

In [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) (`ASB-42`–`ASB-44`), exact Kerov–Young partial-transpose positivity of the port-based teleportation (PBT) resolvent $R_t(c) := (\rho_{[t]} + cI)^{-1}$ yielded exact $\Theta(d^2/\sqrt{\varepsilon})$ query complexity for the $K$-oracle diluted switch $R_{1,\mu}^{(1, K)}$ and lifted single-oracle two-sided adaptive $\mathrm{QC\text{-}CC}(1, N)$ simulation of the $d$-dimensional quantum switch $\mathcal S_d[A, B]$ to $N = \Omega(\min(1/\varepsilon,\, d^{9/5}/\sqrt{\varepsilon}))$ (turning on at $\varepsilon \le d^{-18/5}$) and cap-free $N = \Omega(\delta^2 d^{5/3}/\sqrt{\varepsilon})$ ($\delta := \frac{1}{2} - \varepsilon$).

We introduce **three new, self-contained, elementary mathematical engines** (plus a bonus 3-line Choi–Hölder inequality) that **simultaneously**:

1. **Sharpen the small-$\varepsilon$ single-oracle exponent** from $d^{9/5}/\sqrt{\varepsilon}$ (`1.800`) to **$d^{11/6}/\sqrt{\varepsilon}$ (`1.8333`)**, closing two-thirds of the gap from $d^{3/2}/\sqrt{\varepsilon}$ ([`08`](08-zero-cutoff-joint-and-resolvent-bounds.md), `ASB-27`) to the $O(d^2/\sqrt{\varepsilon})$ weak probabilistic PBT (`pPBT`) upper bound ([`02`](02-optimized-pbt-upper-bound.md), `ASB-06`, and [`05`](05-precision-and-joint-lower-bounds.md), `ASB-18`);
2. **Pull the $d^{9/5}/\sqrt{\varepsilon}$ onset $4.5\times$ closer to constant error**, turning on at $\varepsilon \le d^{-4/5}$ ($a = 0.80$) instead of $\varepsilon \le d^{-18/5}$ ($a = 3.60$);
3. **Upgrade the cap-free all-$\varepsilon$ lower bound** ($\forall\, d \ge 2$, $\forall\, \varepsilon \in (0, \frac{1}{2})$) from $\Omega(\delta^2 d^{5/3}/\sqrt{\varepsilon})$ (`1.667`) to **$\Omega(\delta^2 d^{7/4}/\sqrt{\varepsilon})$ (`1.750`, optimal quadratic $\delta^2$)**, remaining **100% log-free, cutoff-free, and Bisio-free** by stitching with Corollary 4b of [`14-depth2-exact-d2-and-log-free-unrestricted.md`](14-depth2-exact-d2-and-log-free-unrestricted.md) (`ASB-52`);
4. **Simplify the collision proof:** our quadratic $V_{S_1}\times V_{S_1}$ bound ([Lemma 4.2](#lemma-4-2)) **completely eliminates the 1-slot `C5a` counterterm $\Delta_{\mathrm{und}}^{(t)}$** ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.4) and the cross-block lemma ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.2(4)), while replacing the damped synthesis with an **undamped** hybrid-norm causal Banach contraction ([Proposition 5.1](#proposition-5-1)) whose $A_O$-variances never invoke $\operatorname{Tr}_{A_O}[R\Pi R]$.

> [!IMPORTANT]
> **Honest Verdict on Exact $\Theta(d^2/\sqrt{\varepsilon})$:**
> - **$K$-oracle dynamic-order $\mathrm{QC\text{-}CC}(1, K)$** ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Theorem 2, tightened in [§5.2](#5-2-damped-contraction)): **EXACT $\Theta(d^2/\sqrt{\varepsilon})$ — `PROVED`.**
> - **Single-oracle $\mathrm{QC\text{-}CC}(1, N)$:** Improved to **$N = \Omega(\min(1/\varepsilon,\, d^{11/6}/\sqrt{\varepsilon}))$** and cap-free **$N = \Omega(\delta^2 d^{7/4}/\sqrt{\varepsilon})$ — `PROVED`.** Closing the remaining `0.167` exponent ($\frac{11}{6} \to \frac{15}{8} \to 2$) remains **`OPEN`**; five natural avenues toward $\theta = 1$ are rigorously **`REFUTED`** in [§8.1–§8.5](#8-refutations-and-open-frontier), and the exact remaining obstacle toward $\theta = \frac{3}{4}$ (`d^{15/8}/\sqrt{\varepsilon}`) is isolated in [§8.7](#8-7-open-frontier).

*(Disclaimer: We never use or cite the unproved/non-causal remark recorded as open in [`08-zero-cutoff-joint-and-resolvent-bounds.md`](08-zero-cutoff-joint-and-resolvent-bounds.md) §6.)*

### 1.1 Headline Results (`ASB-62`–`ASB-65`)

| ID | Result | Scope & Key Technical Advance | Bound / Statement (100% Log-Free, Cutoff-Free & Bisio-Free) | Section |
| :---: | :--- | :--- | :--- | :---: |
| **ASB-62** | **Thm. 1**, **Cor. 1.1**, **Thm. 1.2**, **Lem. 3.1** | All $d \ge 2, t \ge 0, c > 0$ (Thm. 1, Cor. 1.1, Thm. 1.2); $d \ge 3$ (Lem. 3.1). Exact Berezin–Toeplitz symbol, separability, SVD Choi–Hölder, Meckes LSI ($\mathcal E_{\mathrm{BT}}$, zero $3^{K_1/2}$). | $R_t(c)$ **separable** across $A_O \mid B_{[t],I}$; $0 \prec R_t(c)^{T_{A_O}} \preceq \frac{1+1/c}{c} I$; $-\frac{1}{c} I \preceq \varphi_c^{T_{A_O}} \preceq I$; $\Vert\mathcal P_R(\varphi_c)\Vert_{\mathrm{op}}, \Vert\mathcal P_R(\varphi_c)^{T_{A_O}}\Vert_{\mathrm{op}} \le \frac{1+1/c}{2}\sup_{\vert\beta\rangle}\Vert\mathcal P_R(\vert\beta\rangle\langle\beta\vert)\Vert_1 \le \Lambda$ | [§3](#3-engine-1-berezin-toeplitz) |
| **ASB-63** | **Lems. 4.1–4.2**, **Prop. 5.1**, **§5.2** | Deterministic isometric `SWAP`-compression, exact trivial-slot identity, quadratic $V_{S_1}\times V_{S_1}$ bound (zero `C5a`), undamped Banach contraction ($d \ge 40$) & sharper damped contraction. | $\Vert T_1\Vert_{\mathrm{op}}, \Vert T_2\Vert_{\mathrm{op}} \le 1$; $\Vert E^{\mathrm{und}}\Vert_{\star\to\star} \le 5.5\sqrt{z} + \frac{3.4}{d} < \frac{1}{2}$ (and $\le 6(\sqrt{z}+\frac{1}{d}) \le 0.4787 < \frac{1}{2}$ for $z \le 3\times 10^{-3}$); damped $\le 0.3766 / 0.4005$ (tri) or $0.3916 / 0.4223$ (CS) | [§4](#4-engine-2-swap-compression), [§5](#5-engine-3-undamped-contraction) |
| **ASB-64** | **Lems. 6.1–6.2**, **Thm. 3**, **Cor. 3.1** | Single-oracle `QC-CC(1, N)` via `subset-T` ($\theta \in [\frac{1}{2}, \frac{3}{5}]$, $d \ge 2$, $\varepsilon \in (0, \varepsilon_0]$) + all-$\varepsilon$ cap-free stitching with [`14`](14-depth2-exact-d2-and-log-free-unrestricted.md) `ASB-52` Cor. 4b. | $N \ge c_*\min(\frac{d^{2-\theta}}{\varepsilon}, \frac{d^{(3+\theta)/2}}{\sqrt{\varepsilon}})$: $\min(\frac{d^{3/2}}{\varepsilon}, \frac{d^{7/4}}{\sqrt{\varepsilon}})$ ($\theta=\frac{1}{2}$), $d^{9/5}/\sqrt{\varepsilon}$ onset at $\varepsilon \le d^{-4/5}$ ($\theta=\frac{3}{5}$); **cap-free** $\forall\,\varepsilon\in(0,\frac{1}{2})$: **$N \ge c'_*\delta^2 d^{7/4}/\sqrt{\varepsilon}$** | [§6](#6-single-oracle-qcc1n) |
| **ASB-65** | **Thm. 4**, **Cor. 4.1**, **§7–§8** | Uniform Bernstein ($\theta \in [\frac{1}{2}, \frac{2}{3}]$), Yoshida et al. `arXiv:2512.21260v2` Fig. 8, pure-unitary-$A$ compatibility with [`20`](20-all-d-either-unitary-and-corner-bounds.md), refuted avenues & open frontier. | $N \ge c_*\min(\frac{d^{2-3\theta}}{\varepsilon}, \frac{d^{(3+\theta)/2}}{\sqrt{\varepsilon}})$; at $\theta=\frac{2}{3}$: **$N \ge c_*\min(\frac{1}{\varepsilon}, \frac{d^{11/6}}{\sqrt{\varepsilon}})$** (onset $\varepsilon \le d^{-11/3}$); 5-piece continuous $n(a)$; **Avenues 2a–2e `REFUTED`** | [§6](#6-single-oracle-qcc1n), [§7](#7-either-unitary-compatibility), [§8](#8-refutations-and-open-frontier) |

### 1.2 Progression Relative to Prior Bounds

| Regime / Quantity | [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) (`ASB-27`) | [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) (`ASB-42`–`44`) | **This Document (`ASB-62`–`65`)** | Upper Bound (`pPBT`, [`02`](02-optimized-pbt-upper-bound.md)) |
| :--- | :---: | :---: | :---: | :---: |
| PBT resolvent PT $R_t(c)^{T_{A_O}}$ | — | $\preceq \frac{e^{1/c}}{c} I$ (`0.8244` at $c=2$) | **Separable & $\preceq \frac{1+1/c}{c} I$** (`0.75` at $c=2$; `110` vs `220,265` at $c=0.1$) | exact $1/c$ as $t\to 0$ |
| $K$-oracle dynamic-order $\mathrm{QC\text{-}CC}(1, K)$ | $\Omega(K d^2 \mu^2)$ ($K \lesssim d$) | $\Omega(\min(K\mu, K d^2\mu^2))$ (`0.4053/0.4363`) | **Exact $\Theta(d^2/\sqrt{\varepsilon})$** (tighter damped `0.3766/0.4005` tri, `0.3916/0.4223` CS) | $O(\min(K\mu, K d^2\mu^2))$ |
| Single-oracle **cap-free** ($\forall\,\varepsilon\in(0,\frac{1}{2})$) | $\Omega(\delta^4 d^{3/2}/\sqrt{\varepsilon})$ *(Bisio)* | $\Omega(\delta^2 d^{5/3}/\sqrt{\varepsilon})$ (`1.667`, BF) | **$\Omega(\delta^2 d^{7/4}/\sqrt{\varepsilon})$ (`1.750`, BF)** | $O(d^2/\sqrt{\varepsilon})$ |
| Single-oracle `subset-T` ($\theta = \frac{1}{2}$) | — | $\Omega(\min(d/\varepsilon,\, d^{7/4}/\sqrt{\varepsilon}))$ | **$\Omega(\min(d^{3/2}/\varepsilon,\, d^{7/4}/\sqrt{\varepsilon}))$** | $O(d^2/\sqrt{\varepsilon})$ |
| Single-oracle $d^{9/5}/\sqrt{\varepsilon}$ onset | — | $\varepsilon \le d^{-18/5}$ ($a \ge 3.60$) | **$\varepsilon \le d^{-4/5}$ ($a \ge 0.80$, $4.5\times$ sharper)** | $a \ge 0$ |
| Single-oracle small-$\varepsilon$ best | $\Omega(\min(\frac{1}{\varepsilon}, \frac{d^{3/2}}{\sqrt{\varepsilon}}))$ (`1.500`) | $\Omega(\min(\frac{1}{\varepsilon}, \frac{d^{9/5}}{\sqrt{\varepsilon}}))$ (`1.800`) | **$\Omega(\min(\frac{1}{\varepsilon}, \frac{d^{11/6}}{\sqrt{\varepsilon}}))$ (`1.8333`)** | $O(d^2/\sqrt{\varepsilon})$ |
| Yoshida et al. `arXiv:2512.21260v2` Fig. 8 | `1.500` | `1.800` / cap-free `1.667` | **Inherits all above (`1.8333`, cap-free $\delta^2 d^{7/4}/\sqrt{\varepsilon}$)** | $O(d^2/\sqrt{\varepsilon})$ |

### 1.3 Complete Continuous Phase Diagram $n(a)$ for $\varepsilon = d^{-a}$ ($a \ge 0$)

For $\varepsilon = d^{-a}$ ($a \ge 0$, $N = \Omega(d^{n(a)})$), every crossing point is continuous and exact over $\mathbb Q$. All regimes are **100% log-free, cutoff-free, and Bisio-free**:

| Precision Range $a = \log_d(1/\varepsilon)$ | Lower Bound $N = \Omega(\cdot)$ | Exponent $n(a)$ | Left $\to$ Right Endpoints | Source / Choice of $\theta$ | Gap to $2 + \frac{a}{2}$ |
| :--- | :---: | :---: | :---: | :--- | :---: |
| $a \in [0,\, \frac{1}{2}]$ (`0.00 -> 0.50`) | $\delta^2 d^2$ | $2$ | $2 \to 2$ | [`14`](14-depth2-exact-d2-and-log-free-unrestricted.md) Cor. 4b (`ASB-52`) | $0 \to 0.250$ |
| $a \in [\frac{1}{2},\, \frac{4}{5}]$ (`0.50 -> 0.80`) | $d^{5/3}\varepsilon^{-2/3}$ | $\frac{5}{3} + \frac{2}{3} a$ | $2 \to \frac{11}{5}$ (`2.20`) | **Theorem 3** (`subset-T`), $\theta = \frac{1+a}{3} \in [\frac{1}{2}, \frac{3}{5}]$ | $0.250 \to 0.200$ |
| $a \in [\frac{4}{5},\, \frac{16}{5}]$ (`0.80 -> 3.20`) | $d^{9/5}/\sqrt{\varepsilon}$ | $\frac{9}{5} + \frac{1}{2} a$ | $\frac{11}{5} \to \frac{17}{5}$ (`3.40`) | **Theorem 3** (`subset-T`), $\theta = \frac{3}{5}$ | **`0.200` flat** |
| $a \in [\frac{16}{5},\, \frac{11}{3}]$ (`3.20 -> 3.667`) | $d^{11/7}\varepsilon^{-4/7}$ | $\frac{11}{7} + \frac{4}{7} a$ | $\frac{17}{5} \to \frac{11}{3}$ (`3.667`) | **Theorem 4** (`bernstein`), $\theta = \frac{1+a}{7} \in [\frac{3}{5}, \frac{2}{3}]$ | $0.200 \to 0.167$ |
| $a \in [\frac{11}{3},\, \infty)$ (`3.667 -> inf`) | $d^{11/6}/\sqrt{\varepsilon}$ | $\frac{11}{6} + \frac{1}{2} a$ | $\frac{11}{3} \to \infty$ | **Theorem 4** (`bernstein`), $\theta = \frac{2}{3}$ | **`0.167` flat** |
| **Uniform cap-free** ($\forall\,\varepsilon\in(0,\frac{1}{2})$) | **$\delta^2 d^{7/4}/\sqrt{\varepsilon}$** | **$\ge \frac{7}{4} + \frac{1}{2} a$** | tight at $a = \frac{1}{2}$ | **Corollary 3.1** (Thm. 3 $\theta=\frac{1}{2}$ + `ASB-52`) | $\le 0.250$ |

*Check of continuity:* at $a = \frac{1}{2}$, $\frac{5}{3} + \frac{1}{3} = 2$; at $a = \frac{4}{5}$, $\frac{5}{3} + \frac{8}{15} = \frac{11}{5} = \frac{9}{5} + \frac{2}{5}$; at $a = \frac{16}{5}$, $\frac{9}{5} + \frac{8}{5} = \frac{17}{5} = \frac{11}{7} + \frac{64}{35}$; at $a = \frac{11}{3}$, $\frac{11}{7} + \frac{44}{21} = \frac{11}{3} = \frac{11}{6} + \frac{11}{6}$. Sample gains over [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md): at $a = 1$, $d^{2.20} \to d^{2.30}$ (`23/10`); at $a = 2$, $d^{2.75} \to d^{2.80}$ (`14/5`); for all $a \ge \frac{11}{3}$, $d^{1.80 + a/2} \to d^{1.8333 + a/2}$.

---

<a id="2-preliminaries"></a>
## 2. Preliminaries, Normalization Conventions, and Upstream Schur–Weyl Tools

We adopt the exact unit-normalized Choi and comb conventions of [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) §2:

- **Dimensions and maximally entangled states:** For $d \ge 2$, put $d_a := d^2 - 1$, $|\Phi_d^+\rangle := \frac{1}{\sqrt{d}}\sum_{a=0}^{d-1}|a, a\rangle$, $\Pi_{\Phi^+} := |\Phi_d^+\rangle\langle\Phi_d^+|$, and $P_{\mathrm{adj}} := I_{d^2} - \Pi_{\Phi^+}$. For a $d$-dimensional register $X$, let $\mathcal P_X(H) := \frac{1}{d}\operatorname{Tr}_X(H)\otimes I_X$.
- **Matrix vectorization (fixed throughout):** For any $M \in \mathcal L(\mathbb C^d)$, define its Choi ket and row-major vectorization by
  $$|M\rangle \;:=\; \sqrt{d}\,(I \otimes M)|\Phi_d^+\rangle \;=\; \sum_{i,o=0}^{d-1} M_{o,i}\,|i, o\rangle \;=\; \mathrm{vec}_{\mathrm{row}}(M^T), \qquad |M\rangle_{\mathrm{row}} \;:=\; \sum_{i,o=0}^{d-1} M_{i,o}\,|i, o\rangle \;=\; |M^T\rangle.$$
  In particular, $|M^*\rangle_{\mathrm{row}} = |M^\dagger\rangle$, and $\langle M | N \rangle = \operatorname{Tr}(M^\dagger N) = \langle M, N\rangle_{\mathrm{HS}}$ (Hilbert–Schmidt inner product, conjugate-linear in the first argument). For $V \in \mathrm{SU}(d)$, write $\mathring V := V - \frac{\operatorname{Tr} V}{d} I_d$, $|V^*\rangle\rangle := \sqrt{d}(I\otimes V^*)|\Phi_d^+\rangle = |V^*\rangle$ (note $\||V^*\rangle\rangle\|_2 = \sqrt{d}$), and whenever $\mathring V \ne 0$, set $\hat v := \mathring V / \sqrt{\frac{1}{d}\operatorname{Tr}(\mathring V^\dagger \mathring V)}$ (so $\|\hat v\|_F = \sqrt{d}$ and $\||\hat v\rangle/\sqrt{d}\|_2 = 1$).
- **Orthonormal bases of traceless subspaces:** Every orthonormal basis $\{e_u\}_{u=1}^{d_a}$ of $\mathfrak{sl}(d)$ or $\{q_u\}_{u=1}^{m_{\mathcal U}}$ of a traceless subspace $\mathcal U \subseteq \mathfrak{sl}(d)$ is normalized to **unit Hilbert–Schmidt norm** $\operatorname{Tr}(q_u^\dagger q_v) = \delta_{uv}$. The orthogonal projector onto $\mathcal U$ is $\mathcal P_{\mathcal U}(M) = \sum_{u=1}^{m_{\mathcal U}}\operatorname{Tr}(q_u^\dagger M)\, q_u$, and both $\{|q_u\rangle\}$ and $\{|q_u\rangle_{\mathrm{row}} = |q_u^T\rangle\}$ are orthonormal sets of unit vectors in $\mathbb C^d \otimes \mathbb C^d$. For the full basis $\mathcal U = \mathfrak{sl}(d)$, $\sum_{u=1}^{d_a} e_u e_u^\dagger = \frac{d_a}{d} I_d$.
- **One-sided $A_O$-variances:** For $H \in \mathcal L(\mathcal H_{A_O}\otimes \mathcal H_B)$, define
  $$v_{\max}^{\mathrm{L}}(H) \;:=\; \left\|\frac{1}{d}\operatorname{Tr}_{A_O}[H^\dagger H]\right\|_{\mathrm{op}}, \qquad v_{\max}^{\mathrm{R}}(H) \;:=\; \left\|\frac{1}{d}\operatorname{Tr}_{A_O}[H H^\dagger]\right\|_{\mathrm{op}}.$$
  Writing $H = \sum_{a=0}^{d-1}|a\rangle_{A_O}\otimes H_a$, we have $\sqrt{v_{\max}^{\mathrm{L}}(H)} = \sup_{\|\psi\|=1}(\frac{1}{d}\sum_a\|H_a|\psi\rangle\|^2)^{1/2}$, so both $H \mapsto \sqrt{v_{\max}^{\mathrm{L}}(H)}$ and $H \mapsto \sqrt{v_{\max}^{\mathrm{R}}(H)}$ satisfy the **triangle inequality**, with $v_{\max}^{\mathrm{R}}(H^\dagger) = v_{\max}^{\mathrm{L}}(H) \le \|H\|_{\mathrm{op}}^2$. When $H = H^\dagger$, set $v_{\max}(H) := v_{\max}^{\mathrm{L}}(H) = v_{\max}^{\mathrm{R}}(H)$. For any operator $X$, write $|X| := \sqrt{X^\dagger X}$ (hence $|X^\dagger| = \sqrt{X X^\dagger}$).
- **Single-probe full-control error, $N \ge 1$ guard, and $X$-basis twirl:** A dynamic-order adaptive causal comb $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ ($1$ call to $A$, $N$ calls to $B$) has *single-probe full-control error* $\le \varepsilon$ if
  $$\mathrm{TD}\!\Big(J_{\mathrm{state}}\big(\mathcal Q[A, B]\big),\; J_{\mathrm{state}}\big(\mathcal S_d[A, B]\big)\Big) \;\le\; \varepsilon, \qquad \mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1,$$
  for all pure unitaries $A = \mathrm{Ad}_U$ ($U \in \mathrm{SU}(d)$) and all mixed-unitary channels $B$, where $J_{\mathrm{state}}(\Phi) := (\mathrm{id}_{P_C P_T}\otimes \Phi)(\Pi_{\Phi^+}^{(P_C C)}\otimes \Pi_{\Phi^+}^{(P_T T)})$. Note that $\varepsilon < \frac{1}{2}$ forces **$N \ge 1$**: at $N = 0$, $\mathcal Q[\mathrm{id}, B]$ is independent of $B$, whereas for a traceless unitary $V \in \mathrm{SU}(d)$ (take the clock matrix $Z_d := \operatorname{diag}(1, \omega, \dots, \omega^{d-1})$ with $\omega := e^{2\pi i/d}$ for odd $d$, or $e^{i\pi/d} Z_d \in \mathrm{SU}(d)$ for even $d$), $\mathrm{TD}(J_{\mathrm{state}}(\mathcal S_d[\mathrm{id}, \mathrm{id}]),\, J_{\mathrm{state}}(\mathcal S_d[\mathrm{id}, \mathrm{Ad}_V])) = 1$, forcing worst-case error $\ge \frac{1}{2}$. Moreover, because $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ calls $A$ **only once**, both $\mathcal Q[A, B]$ and $\mathcal S_d[A, B]$ are linear in $A$; by convexity of trace distance, error $\le \varepsilon$ on all pure unitaries $A = \mathrm{Ad}_U$ automatically implies error $\le \varepsilon$ on every mixed-unitary channel $A$ (including the 2-unitary pinched mixture used for bounded odd $3 \le d < d_0$ in [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) Theorem A). Applying the lossless controlled-$Z$ $X$-basis twirl ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) §2) yields $\mathrm{TD}(\rho_{\mathrm{act}}, \rho_{\mathrm{sw}}) \le \varepsilon$ on the probe $|\Phi^+_{P_C C}\rangle|\Phi^+_{P_T T}\rangle$, with target states
  $$|\psi_A\rangle := |\Phi^+_{P_C F_C}\rangle|U\rangle_{P_T F_T}, \qquad |\psi_{\mathring V_j}\rangle := \frac{1}{\sqrt 2}\big(|00\rangle_{P_C F_C}|\mathring V_j U\rangle_{P_T F_T} + |11\rangle_{P_C F_C}|U\mathring V_j\rangle_{P_T F_T}\big) \perp |\psi_A\rangle.$$

We recall the two upstream Schur–Weyl and Gram concentration lemmas from [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) §2 (`ASB-42`):

- **Lemma 2.1 ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 2.1):** For $\tilde\Lambda_n := \mathbb E_{V \sim \mathrm{Haar}(\mathrm{SU}(d))}[(d|V^*\rangle\rangle\langle\langle V^*|)^{\otimes n}]$:
  1. $\tilde\Lambda_n \succeq \Pi_{\operatorname{ran}(\Lambda_n)}$ for all $d \ge 2, n \ge 1$.
  2. $\tilde\Lambda_1 = I_{d^2}$, $\|\tilde\Lambda_2\|_{\mathrm{op}} = \frac{2d}{d-1} \le 3$ for all **$d \ge 3$**, and $\|\tilde\Lambda_{2m}\|_{\mathrm{op}} \le (4m)^{2m}$ whenever $2m \le d/2$.
  3. For $d \ge 3$, a finite index set $S = S_1 \sqcup R$ with multiplicities $n_j = 1$ ($j \in S_1$, $|S_1| = K_1$) and $2 \le n_\ell \le d/4$ ($\ell \in R$), $\Phi(\mathbf n) := \sum_{\ell \in R} 2 n_\ell\ln(4 n_\ell)$, $|\Phi_{V_S}\rangle := \bigotimes_{j\in S}(\sqrt{d}|V_j^*\rangle\rangle)^{\otimes n_j}$, every measurable event $\mathcal B(V_S)$, and every PSD operator $\hat Y \succeq 0$ independent of $V_S$:
     $$\mathbb E_{V_S}\!\Big[\mathbf 1_{\mathcal B(V_S)}\langle\Phi_{V_S}|\hat Y|\Phi_{V_S}\rangle\Big] \;\le\; \sqrt{\mathbb P(\mathcal B)}\; 3^{K_1/2}\, e^{\Phi(\mathbf n)/2}\,\mathbb E_{V_S}\!\Big[\langle\Phi_{V_S}|\hat Y|\Phi_{V_S}\rangle\Big]. \tag{2.1}$$

- **Lemma 2.2 ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 2.2):** For $d \ge 3$, $V_1, \dots, V_r \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(\mathrm{SU}(d))$, $(G_V^\circ)_{j,k} := \frac{1}{d}\operatorname{Tr}(\mathring V_j^\dagger \mathring V_k)$, and $(H_V^\circ)_{j,k} := \frac{1}{d}\operatorname{Tr}(\mathring V_j \mathring V_k)$, the exact Gram matrix of $\{\frac{\mathring V_j^*}{\sqrt{d}}, \frac{\mathring V_j^T}{\sqrt{d}}\}_{j=1}^r$ under $\langle A, B\rangle_{\mathrm{HS}} = \operatorname{Tr}(A^\dagger B)$ is $\begin{pmatrix}(G_V^\circ)^* & H_V^\circ \\ (H_V^\circ)^* & G_V^\circ\end{pmatrix}$. For every $\eta \in (0, \frac{1}{2}]$, there exist constants $c_0(\eta) \in (0, 1)$, $c_2(\eta) > 0$, and $d_{\mathrm{Lem2.2}}(\eta) \ge 3$ such that for all $d \ge d_{\mathrm{Lem2.2}}(\eta)$ and $1 \le r \le c_0(\eta) d^2$, the event
  $$\mathcal E_{\mathrm{all}}(\eta) \;:=\; \Big\{\|G_V^\circ - I_r\|_{\mathrm{op}} \le \eta,\;\; \|H_V^\circ\|_{\mathrm{op}} \le \eta,\;\; \max_{j \in [r]} \frac{|\operatorname{Tr} V_j|}{d} \le \frac{1}{2}\Big\}$$
  obeys $\mathbb P(\mathcal E_{\mathrm{all}}(\eta)^c) \le 4 e^{-c_2(\eta) d^2}$. At $\eta = \frac{1}{4}$, for every $R \subseteq [r]$, the $2|R|$ normalized vectors $w_\gamma \in \{\frac{\hat v_\ell^*}{\sqrt{d}}, \frac{\hat v_\ell^T}{\sqrt{d}}\}_{\ell\in R}$ are linearly independent with Gram matrix $G_R^{\mathrm{sym}} \in [\frac{1}{2} I_{2|R|},\, 2 I_{2|R|}]$ (so $m_R := \dim \mathcal U_R^{\mathrm{sym},0} = 2|R|$ with **equality** on $\mathcal E_R$), $\|\hat v_\ell\|_{\mathrm{op}} \le \sqrt{3}$, and every unit-HS orthonormal basis $\{q_u\}_{u=1}^{2|R|}$ of the Hermitian-symmetric traceless subspace $\mathcal U_R^{\mathrm{sym},0} := \operatorname{span}\{\hat v_\ell^*, \hat v_\ell^T : \ell \in R\}$ obeys
  $$\left\|\sum_{u=1}^{2|R|} q_u q_u^\dagger\right\|_{\mathrm{op}} \;\le\; \frac{12|R|}{d}, \qquad \left\|\sum_{u=1}^{2|R|} q_u^T q_u^*\right\|_{\mathrm{op}} \;\le\; \frac{12|R|}{d}. \tag{2.2}$$
  Consequently ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (4.14)), for every $Z \in \mathcal L(\mathcal H_{A_O}\otimes \mathcal H_B)$, letting $\mathcal P_R$ be the orthogonal projector onto $\mathcal U_R^{\mathrm{sym},0}$ acting on $A_O$,
  $$\|\mathcal P_R(Z)\|_{\mathrm{op}} \;\le\; \sqrt{12|R|\, v_{\max}^{\mathrm{L}}(Z)}, \qquad \|\mathcal P_R(Z)\|_{\mathrm{op}} \;\le\; \sqrt{12|R|\, v_{\max}^{\mathrm{R}}(Z)}. \tag{2.3}$$

---

<a id="3-engine-1-berezin-toeplitz"></a>
## 3. Engine 1: Berezin–Toeplitz Upper Symbol, Separability, Choi–Hölder & Meckes LSI (**ASB-62**)

Let $\rho_{[t]} := \sum_{j=1}^t \Pi_{\Phi^+}^{(A_O, B_{j,I})}$ on $\mathbb C^d_{A_O} \otimes (\mathbb C^d)^{\otimes t}$ ($d \ge 2$, $t \ge 0$, with $\rho_{[0]} := 0$). For every $c > 0$, define
$$R_t(c) \;:=\; (\rho_{[t]} + c I)^{-1}, \qquad \varphi_c(\rho_{[t]}) \;:=\; I - c\, R_t(c) \;=\; \rho_{[t]}(\rho_{[t]} + c I)^{-1}.$$
By Schur–Weyl duality, $(\mathbb C^d)^{\otimes t} = \bigoplus_{\mu \vdash t,\, \ell(\mu) \le d} \mathcal Q_\mu \otimes \mathcal P_\mu$, where $\mathcal Q_\mu$ is the irreducible $\mathrm{U}(d)$-module of highest weight $\mu = (\mu_0 \ge \mu_1 \ge \dots \ge \mu_{d-1} \ge 0)$ and dimension $s_\mu(1^d)$, with unit highest-weight vector $|\mathrm{hw}_\mu\rangle \in \mathcal Q_\mu$ annihilated by all strictly upper-triangular $\mathfrak{gl}(d)$ raising operators $E_{a, b} := \sum_{j=1}^t |a\rangle\langle b|_{B_{j,I}}$ ($0 \le a < b \le d - 1$).

<a id="theorem-1"></a>
### Theorem 1 (Exact Berezin–Toeplitz Upper Symbol of $R_t(c)$) — **ASB-62** [`PROVED`]

*For all integers $d \ge 2$ and $t \ge 0$, every real $c > 0$, and every partition $\mu = (\mu_0 \ge \dots \ge \mu_{d-1} \ge 0) \vdash t$, define the strictly decreasing shifted coordinates $\ell_k := \mu_k + d - 1 - k$ ($k \in \{0, \dots, d-1\}$, so $\ell_0 > \ell_1 > \dots > \ell_{d-1} \ge 0$) and the diagonal matrix $D_\mu(c) := \operatorname{diag}(x_0, \dots, x_{d-1})$ by*
$$x_r \;:=\; \frac{d}{\ell_r + dc}\prod_{k=0}^{r-1}\frac{\ell_k + dc + 1}{\ell_k + dc} \qquad (r = 0, 1, \dots, d-1). \tag{3.1}$$
*Then on every irreducible copy $\mathbb C^d_{A_O} \otimes \mathcal Q_\mu$ (with normalized Haar measure $dW$ on $\mathrm{U}(d)$):*
$$R_t(c)\big|_{\mathbb C^d_{A_O}\otimes \mathcal Q_\mu} \;=\; s_\mu(1^d)\int_{\mathrm{U}(d)} dW\; \big(W^* D_\mu(c) W^T\big)_{A_O} \otimes \Big(W^{\otimes t}|\mathrm{hw}_\mu\rangle\langle\mathrm{hw}_\mu|(W^\dagger)^{\otimes t}\Big)_{\mathcal Q_\mu}. \tag{3.2}$$
*Moreover, the symbol eigenvalues $x_r$ are strictly positive, strictly increasing, and uniformly bounded:*
$$0 \;<\; x_0 \;<\; x_1 \;<\; \dots \;<\; x_{d-1} \;\le\; \frac{d(1 + c)}{c(1 + dc)} \;=\; \frac{1 + 1/c}{c + 1/d} \;<\; \frac{1 + 1/c}{c}, \tag{3.3}$$
*with equality $x_{d-1} = \frac{1+1/c}{c+1/d}$ attained at $t = 0$ ($\mu = 0^d$).*

*Proof.* We give a complete seven-step elementary proof.

1. **Diagonal $T_{A_O}$ invariance:** Since $(|0\rangle\langle 0|)^T = |0\rangle\langle 0|$,
   $$\langle 0, \mathrm{hw}_\mu | R_t(c) | 0, \mathrm{hw}_\mu \rangle \;=\; \langle 0, \mathrm{hw}_\mu | R_t(c)^{T_{A_O}} | 0, \mathrm{hw}_\mu \rangle.$$

2. **Evaluation at $r = 0$ via Kerov–Young residue formula:** Under the diagonal action $U_{A_O} \otimes U^{\otimes t}$, the vector $|0\rangle_{A_O} \otimes |\mathrm{hw}_\mu\rangle$ has weight $\mu + e_0$ and is annihilated by all raising operators $E_{a,b}^{(A_O)} + E_{a,b}$ ($a < b$), so it is the highest-weight vector of the irreducible branching summand $\mathcal Q_{\mu \to \mu + e_0}$. At $t = 0$ ($\mu = 0^d$, $\ell_k = d - 1 - k$), $\frac{d}{d-1+dc}\prod_{k=1}^{d-1}\frac{d-k+dc}{d-1-k+dc} = \frac{1}{c}$ directly matches $R_0(c) = \frac{1}{c} I$. For $t \ge 1$, apply [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Theorem 1 eq. (3.1) to the addable corner $j = 0$ ($\nu_0 = \mu + e_0$) with spectral parameter $u := d(1 + c)$. Notice $u + (\mu_k - k) = \ell_k + dc + 1$ and $u + (\mu_k - k - 1) = \ell_k + dc$. Whenever two adjacent rows satisfy $\mu_k = \mu_{k+1}$, we have $\ell_{k+1} + 1 = \ell_k$, so the numerator factor $\ell_{k+1} + dc + 1$ cancels the denominator factor $\ell_k + dc$ identically; meanwhile the virtual row $k = d$ ($\mu_d := 0$, $\ell_d := -1$) contributes the factor $u - d = dc$ in the numerator, canceling the leading $\frac{1}{c}$ to leave $d$. Thus, uniformly for both $\mu_{d-1} = 0$ and $\mu_{d-1} > 0$,
   $$\langle 0, \mathrm{hw}_\mu | R_t(c) | 0, \mathrm{hw}_\mu \rangle \;=\; \frac{d}{\ell_0 + dc}\prod_{k=1}^{d-1}\frac{\ell_k + dc + 1}{\ell_k + dc}. \tag{3.4}$$

3. **Spectral residues for $p(0, i)$:** Under the mixed action $U_{A_O}^* \otimes U^{\otimes t}$, $\mathbb C^d_{A_O} \otimes \mathcal Q_\mu = \bigoplus_{i \in \mathrm{valid}(\mu)} \mathcal Q_{\mu - e_i}$ is multiplicity-free, where $\mathrm{valid}(\mu) := \{i \in \{0, \dots, d-1\} : i = d - 1 \text{ or } \mu_i > \mu_{i+1}\}$. *(When $\mu_{d-1} = 0$, $i = d - 1$ labels the negative-signature $\mathrm{U}(d)$-irrep $(\mu_0, \dots, \mu_{d-2}, -1) \subset \ker\rho_{[t]}$, which has eigenvalue $0 = \ell_{d-1}$.)* On each $\mathcal Q_{\mu - e_i}$, $d\rho_{[t]}$ acts as the scalar $\ell_i = d + (\mu_i - i - 1)$ ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) §3 Step 1), so $R_t(c) = \sum_{i \in \mathrm{valid}(\mu)} \frac{d}{\ell_i + dc}\, P_{\mu - e_i}$. Both sides of (3.4) are rational functions of $w := -dc$ with simple poles confined to $\{\ell_i : i \in \mathrm{valid}(\mu)\}$ (any $i \notin \mathrm{valid}(\mu)$ has $\mu_i = \mu_{i+1} \implies \ell_{i+1} + 1 = \ell_i$, giving a canceling zero in the numerator). Multiplying by $(\ell_i + dc)/d$ and evaluating at $dc = -\ell_i$ yields
   $$p(0, i) \;:=\; \langle 0, \mathrm{hw}_\mu | P_{\mu - e_i} | 0, \mathrm{hw}_\mu \rangle \;=\; \frac{1}{\ell_0 - \ell_i + 1}\prod_{\substack{k=0 \\ k \ne i}}^{d-1}\frac{\ell_k - \ell_i + 1}{\ell_k - \ell_i} \qquad (i \in \mathrm{valid}(\mu)).$$

4. **Subalgebra induction for general $r \in \{0, \dots, d-1\}$:** Observe $d\rho_{[t]} = \sum_{a,b=0}^{d-1} |a\rangle\langle b|_{A_O} \otimes E_{a,b}$. Put $\mathfrak{gl}(d - r) := \operatorname{span}\{E_{c,e} : r \le c, e \le d - 1\}$ and $\mathfrak{n}_r := \operatorname{span}\{E_{a,b} : 0 \le a < r \le b \le d - 1\}$. For any $E_{a,b} \in \mathfrak{n}_r$ and $E_{c,e} \in \mathfrak{gl}(d - r)$, since $a < r \le e$ we have $\delta_{e,a} = 0$, hence
   $$[E_{a,b}, E_{c,e}] \;=\; \delta_{b,c}\, E_{a,e} \;\in\; \mathfrak{n}_r.$$
   Every generator in $\mathfrak{n}_r$ is strictly upper-triangular and therefore annihilates $|\mathrm{hw}_\mu\rangle$. By induction on word length and complete reducibility of $\mathcal Q_\mu$ under the compact subgroup $\mathrm{U}(d - r)$, $\mathfrak{n}_r$ annihilates the entire irreducible $\mathrm{U}(d-r)$-submodule $\mathcal Q_{\mu^{(r)}} := \mathcal U(\mathfrak{gl}(d-r))|\mathrm{hw}_\mu\rangle$ of highest weight $\mu^{(r)} := (\mu_r, \dots, \mu_{d-1})$. Consequently, the subspace $\mathcal H_{\ge r} := \operatorname{span}\{|b\rangle_{A_O} : b \ge r\} \otimes \mathcal Q_{\mu^{(r)}}$ is strictly invariant under $d\rho_{[t]}$, and
   $$d\rho_{[t]}\big|_{\mathcal H_{\ge r}} \;=\; \sum_{a,b=r}^{d-1}|a\rangle\langle b|_{A_O}\otimes E_{a,b}\big|_{\mathcal Q_{\mu^{(r)}}}$$
   has identical shifted coordinates $\ell_{k-r}^{(d-r)} = \mu_k + (d - r) - 1 - (k - r) = \ell_k$ ($k \ge r$). Since $\ell_0 > \dots > \ell_{d-1} \ge 0$ are pairwise distinct, $P_{\mu - e_i}|_{\mathcal H_{\ge r}}$ coincides with $P_{\mu^{(r)} - e_{i-r}}^{(d-r)}$ for $i \ge r$ and vanishes identically for $i < r$. Applying Step 3 in dimension $d - r$ — including degenerate empty tails $\mu_r = \dots = \mu_{d-1} = 0$ (where $t' = 0$, $\mathrm{valid}(\mu^{(r)}) = \{d-r-1\}$, and $p(r, d-1) = \frac{1}{d-r}\prod_{k=r}^{d-2}\frac{d-k}{d-1-k} = 1$) and the $1$-dimensional case $r = d - 1$ (where $d\rho_{[t]}|d-1, \mathrm{hw}_\mu\rangle = \mu_{d-1}|d-1, \mathrm{hw}_\mu\rangle = \ell_{d-1}|d-1, \mathrm{hw}_\mu\rangle$ gives $p(d-1, d-1) = 1$) — yields
   $$p(r, i) \;:=\; \langle r, \mathrm{hw}_\mu | P_{\mu - e_i} | r, \mathrm{hw}_\mu \rangle \;=\; \begin{cases} \dfrac{1}{\ell_r - \ell_i + 1}\displaystyle\prod_{\substack{k=r \\ k \ne i}}^{d-1}\frac{\ell_k - \ell_i + 1}{\ell_k - \ell_i}, & i \ge r,\; i \in \mathrm{valid}(\mu),\\[12pt] 0, & i < r. \end{cases}$$

5. **Schur's lemma & stick-breaking matrix:** Let $A$ denote the RHS of (3.2). Under conjugation by $U_{A_O}^* \otimes U^{\otimes t}$, the integrand transforms by $W \mapsto UW$ (noting $U^*(W^* D_\mu W^T)U^T = (UW)^* D_\mu (UW)^T$), so left-invariance of Haar measure implies $[A, U_{A_O}^* \otimes U^{\otimes t}] = 0$. By multiplicity-freeness and Schur's lemma, $A = \sum_{i \in \mathrm{valid}(\mu)} \alpha_i P_{\mu - e_i}$. Using $W^*_{A_O}\otimes W^{\otimes t}$-invariance of $P_{\mu - e_i}$ and the Weyl dimension ratio $s_\mu(1^d)/s_{\mu - e_i}(1^d) = \prod_{k \ne i}\frac{\ell_k - \ell_i}{\ell_k - \ell_i + 1}$ (valid for all $\mathrm{U}(d)$ signatures, including $\mu_{d-1} - 1 = -1$ since $\ell'_{d-1} = \ell_{d-1} - 1$), every factor with $k \ge r$ cancels identically:
   $$\alpha_i \;=\; \frac{\operatorname{Tr}[P_{\mu - e_i} A]}{s_{\mu - e_i}(1^d)} \;=\; \frac{s_\mu(1^d)}{s_{\mu - e_i}(1^d)}\sum_{r=0}^i p(r, i)\, x_r \;=\; \sum_{r=0}^i M_{i, r}\, x_r, \qquad M_{i, r} \;:=\; \frac{1}{\ell_r - \ell_i + 1}\prod_{k=0}^{r-1}\frac{\ell_k - \ell_i}{\ell_k - \ell_i + 1}.$$

6. **Exact telescoping:** For fixed $i \in \mathrm{valid}(\mu)$ and $r \in \{0, \dots, i + 1\}$, put
   $$S_r \;:=\; \frac{d}{\ell_i + dc}\prod_{k=0}^{r-1}\frac{(\ell_k - \ell_i)(\ell_k + dc + 1)}{(\ell_k - \ell_i + 1)(\ell_k + dc)}.$$
   Since $\ell_k > \ell_i$ for all $k < i$ and $dc > 0$, every denominator is strictly positive; $S_0 = \frac{d}{\ell_i + dc}$ and $S_{i+1} = 0$ (from the $k = i$ factor $\ell_i - \ell_i = 0$). For every $0 \le r \le i$, the exact polynomial identity
   $$(\ell_r - \ell_i + 1)(\ell_r + dc) - (\ell_r - \ell_i)(\ell_r + dc + 1) \;=\; \ell_i + dc$$
   cancels the leading factor $(\ell_i + dc)^{-1}$ identically, giving $S_r - S_{r+1} = M_{i,r} x_r$. Summing over $r = 0, \dots, i$ yields $\alpha_i = S_0 - S_{i+1} = \frac{d}{\ell_i + dc}$, proving (3.2).

7. **Monotonicity & uniform upper bound:** By (3.1), $x_r > 0$ and $x_{r+1}/x_r = \frac{\ell_r + dc + 1}{\ell_{r+1} + dc} > 1$ because $\ell_r > \ell_{r+1}$. Since $\ell_k \ge d - 1 - k$ for all $k$ and $z \mapsto \frac{z+1}{z}$ is decreasing on $(0, \infty)$,
   $$x_{d-1} \;\le\; \frac{d}{dc}\prod_{k=0}^{d-2}\frac{d - k + dc}{d - 1 - k + dc} \;=\; \frac{1}{c}\cdot\frac{d + dc}{1 + dc} \;=\; \frac{1 + 1/c}{c + 1/d} \;<\; \frac{1 + 1/c}{c},$$
   with equality at $\mu = 0^d$ ($\ell_k = d - 1 - k$). $\square$

<a id="corollary-1-1"></a>
### Corollary 1.1 (Exact Separability, Sharper PPT, and Optimal $\mathcal P_R$ Norm) — **ASB-62** [`PROVED`]

*For all $d \ge 2$, $t \ge 0$, $c > 0$, and every Hermitian-symmetric traceless subspace $\mathcal U_R^{\mathrm{sym},0} \subset \mathfrak{sl}(d)$ with Hilbert–Schmidt orthogonal projector $\mathcal P_R$ acting on $A_O$:*

1. **$R_t(c)$ is separable across $A_O \mid B_{[t],I}$**, and obeys the uniform partial-transpose bounds (strictly improving [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Theorem 1's $e^{1/c}/c$ for every $c > 0$; e.g. $0.75$ vs. $0.8244$ at $c = 2$, and $110$ vs. $220{,}265$ at $c = 0.1$):
   $$0 \;\prec\; R_t(c)^{T_{A_O}} \;\preceq\; \frac{1 + 1/c}{c}\, I, \qquad -\frac{1}{c}\, I \;\preceq\; \varphi_c(\rho_{[t]})^{T_{A_O}} \;\preceq\; I. \tag{3.5}$$
2. **Uniform $\mathcal P_R$ operator-norm and partial-transpose bound (factor $\frac{1}{2}$):**
   $$\big\|\mathcal P_R(\varphi_c(\rho_{[t]}))\big\|_{\mathrm{op}},\;\; \big\|\mathcal P_R(\varphi_c(\rho_{[t]}))^{T_{A_O}}\big\|_{\mathrm{op}} \;\le\; \frac{1 + 1/c}{2}\,\sup_{|\beta\rangle \in S^{2d-1}}\big\|\mathcal P_R(|\beta\rangle\langle\beta|)\big\|_1. \tag{3.6}$$
   *(At $c = 2$, the prefactor is $\frac{3}{4}$. Compared against the lower bound of [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Proposition 4, $\frac{t}{t + 2(c+1)d^2}\cdot\frac{1}{2}\sup_{|\beta\rangle}\|\mathcal P_R(|\beta\rangle\langle\beta|)\|_1$, (3.6) matches up to the factor $1 + 1/c$ as $t/d^2 \to \infty$ and up to $O(1)$ for $t = \Theta(d^2)$.)*

*Proof.*
(1) By (3.2) and Carathéodory's theorem on the compact manifold $\mathrm{U}(d)$, each block $R_t(c)|_{\mathbb C^d_{A_O}\otimes \mathcal Q_\mu}$ is a finite convex combination of PSD tensor products $s_\mu(1^d)(W^* D_\mu(c) W^T)\otimes \sigma_W$, where $\sigma_W := W^{\otimes t}|\mathrm{hw}_\mu\rangle\langle\mathrm{hw}_\mu|(W^\dagger)^{\otimes t} \succeq 0$; summing over $\bigoplus_\mu \mathcal Q_\mu \otimes \mathcal P_\mu$ preserves separability across $A_O \mid B_{[t],I}$. Taking $T_{A_O}$ maps $W^* D_\mu(c) W^T \mapsto W D_\mu(c) W^\dagger$, which shares the exact eigenvalues $0 < x_0 < \dots < x_{d-1} < \frac{1+1/c}{c}$. Since Schur's lemma gives $s_\mu(1^d)\int_{\mathrm{U}(d)} \sigma_W\, dW = I_{\mathcal Q_\mu}$, we get $0 \prec R_t(c)^{T_{A_O}} \prec \frac{1+1/c}{c} I$. Substituting $\varphi_c(\rho_{[t]}) = I - c R_t(c)$ gives $-\frac{1}{c} I \prec \varphi_c(\rho_{[t]})^{T_{A_O}} \prec I$.

(2) On each copy of $\mathcal Q_\mu$, shift $D_\mu(c)$ by its midpoint $\bar x_\mu := \frac{x_0 + x_{d-1}}{2}$, setting $H_W := W^*(D_\mu(c) - \bar x_\mu I_d) W^T$. Then $H_W = H_W^\dagger$ and $\|H_W\|_{\mathrm{op}} = \frac{x_{d-1} - x_0}{2} < \frac{1+1/c}{2c}$ (halving the norm!). Because $\mathcal U_R^{\mathrm{sym},0} \subset \mathfrak{sl}(d)$ is traceless ($\mathcal P_R(I_d) = 0$),
$$\mathcal P_R(\varphi_c(\rho_{[t]}))\big|_{\mathcal Q_\mu} \;=\; -c\,\mathcal P_R(R_t(c))\big|_{\mathcal Q_\mu} \;=\; s_\mu(1^d)\int_{\mathrm{U}(d)} dW\; \big(-c\,\mathcal P_R(H_W)\big) \otimes \sigma_W.$$
Because $\mathcal U_R^{\mathrm{sym},0}$ is Hermitian-symmetric, $\mathcal P_R(H_W)$ is Hermitian and $\mathcal P_R$ is self-adjoint under $\langle\cdot, \cdot\rangle_{\mathrm{HS}}$. For every unit vector $|\beta\rangle \in S^{2d-1}$, matrix Hölder yields
$$\big|\langle\beta|\mathcal P_R(H_W)|\beta\rangle\big| \;=\; \big|\operatorname{Tr}\!\big(\mathcal P_R(|\beta\rangle\langle\beta|)\, H_W\big)\big| \;\le\; \big\|\mathcal P_R(|\beta\rangle\langle\beta|)\big\|_1\,\|H_W\|_{\mathrm{op}}.$$
Denoting the RHS of (3.6) by $\Lambda_0$, we obtain $-\Lambda_0 I_d \preceq -c\,\mathcal P_R(H_W) \preceq \Lambda_0 I_d$. The transpose $-c\,\mathcal P_R(H_W)^T$ is Hermitian with the identical spectrum, so also $-\Lambda_0 I_d \preceq -c\,\mathcal P_R(H_W)^T \preceq \Lambda_0 I_d$. Tensoring with $\sigma_W \succeq 0$ and integrating against $s_\mu(1^d)\, dW$ proves (3.6) on every $\mathcal Q_\mu$, hence globally. $\square$

<a id="theorem-1-2"></a>
### Theorem 1.2 (Choi–Hölder Inequality for Linear Maps on $A_O$) — **ASB-62** [`PROVED`]

*Let $\mathcal D : \mathcal L(\mathcal H_{A_O}) \to \mathcal L(\mathcal H_{A_O})$ be any linear map with Choi operator $d E_R := d(\mathcal D\otimes \mathrm{id}_{A'})(\Pi_{\Phi^+}^{(A_O A')})$ — in particular $\mathcal D := \mathcal P_R - \frac{m_R}{d_a}(I - \mathcal P_{A_O})$ with $E_R = \mathcal P_R(\Pi_{\Phi^+}) - \frac{m_R}{d_a}(\Pi_{\Phi^+} - \frac{I_{d^2}}{d^2})$. Then for every (possibly non-Hermitian) operator $H \in \mathcal L(\mathcal H_{A_O}\otimes \mathcal H_B)$,*
$$\big\|(\mathcal D \otimes \mathrm{id}_B)(H)\big\|_{\mathrm{op}} \;\le\; d\,\|E_R\|_{\mathrm{op}}\,\sqrt{\big\|\operatorname{Tr}_{A_O}(|H^\dagger|)\big\|_{\mathrm{op}}\,\big\|\operatorname{Tr}_{A_O}(|H|)\big\|_{\mathrm{op}}}. \tag{3.7}$$
*(When $H = H^\dagger$, the RHS simplifies to $d\,\|E_R\|_{\mathrm{op}}\,\|\operatorname{Tr}_{A_O}(|H|)\|_{\mathrm{op}}$. For $\theta < \frac{1}{2}$ this yields $O(d^{2\theta-1}) \ll 1$, whereas for $\theta \ge \frac{1}{2}$ Corollary 1.1's $O(d^{\theta-1/2})$ strictly dominates.)*

*Proof (3-line SVD calculation).* Write a singular value decomposition $H = \sum_k s_k |u_k\rangle\langle v_k|$ ($s_k > 0$), expanding in the computational basis of $\mathcal H_{A_O}$ as $|u_k\rangle = \sum_a |a\rangle|u_{k,a}\rangle$ and $|v_k\rangle = \sum_b |b\rangle|v_{k,b}\rangle$. For any unit vectors $|\alpha\rangle = \sum_x |x\rangle|\alpha_x\rangle$ and $|\beta\rangle = \sum_y |y\rangle|\beta_y\rangle$ in $\mathcal H_{A_O}\otimes \mathcal H_B$, define $|p_k\rangle := \sqrt{s_k}\sum_{x,a}\langle u_{k,a}|\alpha_x\rangle\,|x, a\rangle$ and $|q_k\rangle := \sqrt{s_k}\sum_{y,b}\langle v_{k,b}|\beta_y\rangle\,|y, b\rangle$ in $\mathbb C^d \otimes \mathbb C^d$. Since $\mathcal D(|a\rangle\langle b|) = d\sum_{x,y}\langle x, a|E_R|y, b\rangle\,|x\rangle\langle y|$, we have the exact identity
$$\langle\alpha|(\mathcal D\otimes \mathrm{id}_B)(H)|\beta\rangle \;=\; d\sum_k s_k\sum_{x,y,a,b}\langle x,a|E_R|y,b\rangle\,\langle\alpha_x|u_{k,a}\rangle\langle v_{k,b}|\beta_y\rangle \;=\; d\sum_k \langle p_k|E_R|q_k\rangle.$$
Applying Cauchy–Schwarz over $k$ yields $|\langle\alpha|(\mathcal D\otimes\mathrm{id}_B)(H)|\beta\rangle| \le d\,\|E_R\|_{\mathrm{op}}(\sum_k \|p_k\|_2^2)^{1/2}(\sum_k \|q_k\|_2^2)^{1/2}$, where
$$\sum_k \|p_k\|_2^2 = \sum_{x,a}\langle\alpha_x|\Big(\sum_k s_k |u_{k,a}\rangle\langle u_{k,a}|\Big)|\alpha_x\rangle = \langle\alpha|\big(I_{A_O}\otimes \operatorname{Tr}_{A_O}(|H^\dagger|)\big)|\alpha\rangle,$$
and identically $\sum_k \|q_k\|_2^2 = \langle\beta|(I_{A_O}\otimes \operatorname{Tr}_{A_O}(|H|))|\beta\rangle$. Taking the supremum over unit $|\alpha\rangle, |\beta\rangle$ gives (3.7). $\square$

<a id="lemma-3-1"></a>
### Lemma 3.1 (Log-Free Meckes LSI Bound on $\mathcal E_{\mathrm{BT}}(V_R)$, Zero $3^{K_1/2}$ Penalty) — **ASB-62** [`PROVED`]

*Fix universal constants $C_R = C_\Phi' := 20{,}000$, conservative log-Sobolev concentration constant $c_M := \frac{1}{24}$, and $C_1 := 52$. *(Under the bi-invariant Hilbert–Schmidt metric $g_{\mathrm{HS}}(X, Y) = \operatorname{Re}\operatorname{Tr}(X^\dagger Y)$ on $\mathfrak{su}(d)$, $\mathrm{Ric} = \frac{d}{2} g_{\mathrm{HS}}$ gives Bakry–Émery constant $C_{\mathrm{LSI}} = \frac{4}{d}$ and exact concentration constant $\frac{1}{4}$ on $\mathrm{SU}(d)^m$ via Meckes 2019 Thm. 5.16 / Cor. 5.17, vs. $\frac{1}{12}$ on $\mathrm{U}(d)$ and $\frac{1}{24}$ on $\mathrm{SO}(d)$; our choice $c_M = \frac{1}{24}$ is $6\times$ more conservative.)* For any real $m_{\max} > 0$, put $\Phi_{\max} := m_{\max}$, let $R$ be an index set with $0 \le |R| \le m_{\max}$ and $V_R = (V_\ell)_{\ell\in R} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(\mathrm{SU}(d))$ ($d \ge 3$), and define*
$$f_{\alpha,\beta}(V_R) \;:=\; \left(\sum_{\ell\in R}\big|\langle\alpha|\mathring V_\ell|\beta\rangle\big|^2\right)^{\!1/2}, \qquad M(V_R) \;:=\; \sup_{|\alpha\rangle, |\beta\rangle \in S^{2d-1}} f_{\alpha,\beta}(V_R),$$
$$\mathcal E_{\mathrm{BT}}(V_R) \;:=\; \left\{M(V_R) \;\le\; 2\!\left(\sqrt{\frac{m_{\max}}{d}} + C_1\sqrt{\frac{m_{\max} + d}{d}}\right)\right\}. \tag{3.8}$$
*Then:*
1. **Concentration:** $\mathbb P(\mathcal E_{\mathrm{BT}}(V_R)^c) \le 2\,\exp(-2\Phi_{\max} - 100 d)$. *(If $|R| = 0$, $M = 0$ and $\mathbb P(\mathcal E_{\mathrm{BT}}^c) = 0$.)*
2. **Operator-norm bound on $\mathcal E_R \cap \mathcal E_{\mathrm{BT}}$:** For every $t \ge 0$, at $c = 2$:
   $$\big\|\mathcal P_R(\varphi_2(\rho_{[t]}))\big\|_{\mathrm{op}},\;\; \big\|\mathcal P_R(\varphi_2(\rho_{[t]}))^{T_{A_O}}\big\|_{\mathrm{op}} \;\le\; \Lambda \;:=\; 184\sqrt{\frac{m_{\max}}{d}} + 181. \tag{3.9}$$
3. **Multiplicative tail elimination without $3^{K_1/2}$:** For any string $\mathbf s$ with $|R(\mathbf s)| \le m_{\max}$, $\max_{\ell\in R} n_\ell \le d/4$, and $\Phi(\mathbf s) \le \Phi_{\max}$, conditioning on fixed $(U, V_{S_1})$ and applying Lemma 2.1(3) to $V_R$ alone ($K_1^{(R)} = 0$) yields
   $$\mathbb E_{U,\vec V}\!\Big[\mathbf 1_{\mathcal E_{\mathrm{BT}}(V_R)^c}\operatorname{Tr}\!\big((I - |\psi_A(U)\rangle\langle\psi_A(U)|)\rho_{\mathbf s}\big)\Big] \;\le\; \sqrt{2}\, e^{-50 d}\,\mathbb E_{U,\vec V}\!\Big[\operatorname{Tr}\!\big((I - |\psi_A(U)\rangle\langle\psi_A(U)|)\rho_{\mathbf s}\big)\Big]. \tag{3.10}$$

*Proof.*
(1) Assume $|R| \ge 1$. For fixed unit $|\alpha\rangle, |\beta\rangle \in S^{2d-1}$ and $V_R, W_R \in \mathrm{SU}(d)^{|R|}$, Minkowski's inequality in $\ell_2^{|R|}$ and the fact that $X \mapsto \mathring X$ is an orthogonal HS projection ($\|\mathring X\|_F \le \|X\|_F$) give
$$|f_{\alpha,\beta}(V_R) - f_{\alpha,\beta}(W_R)| \;\le\; \left(\sum_{\ell\in R}\big|\langle\alpha|(\mathring V_\ell - \mathring W_\ell)|\beta\rangle\big|^2\right)^{\!1/2} \;\le\; \left(\sum_{\ell\in R}\|V_\ell - W_\ell\|_F^2\right)^{\!1/2},$$
so $f_{\alpha,\beta}$ is $1$-Lipschitz in the Frobenius product metric (and hence $1$-Lipschitz in the geodesic metric, since chordal distance obeys $d_F \le d_{\mathrm{geod}}$). Because $V \mapsto e^{i\phi} V$ preserves $|\langle\alpha|\mathring V|\beta\rangle|^2$, first-moment Haar integration agrees on $\mathrm{SU}(d)$ and $\mathrm{U}(d)$: $\mathbb E[|\langle\alpha|V|\beta\rangle|^2] = \frac{1}{d}$, $\mathbb E[\langle\alpha|V|\beta\rangle\operatorname{Tr}(V^\dagger)] = \frac{1}{d}\langle\alpha|\beta\rangle$, and $\mathbb E[|\operatorname{Tr} V|^2] = 1$, hence
$$\mathbb E\big[|\langle\alpha|\mathring V|\beta\rangle|^2\big] \;=\; \frac{1}{d} - \frac{|\langle\alpha|\beta\rangle|^2}{d^2} \;\le\; \frac{1}{d}.$$
Jensen's inequality yields $\mathbb E[f_{\alpha,\beta}] \le \sqrt{|R|/d} \le \sqrt{m_{\max}/d}$. Taking $s := C_1\sqrt{(m_{\max} + d)/d}$, Herbst's log-Sobolev concentration on $\mathrm{SU}(d)^{|R|}$ (with conservative $c_M = \frac{1}{24} < \frac{1}{4}$) gives $\mathbb P(f_{\alpha,\beta} > \sqrt{m_{\max}/d} + s) \le 2\exp(-c_M d s^2) = 2\exp(-c_M C_1^2(m_{\max} + d))$.

Choose a $\frac{1}{4}$-net $\mathcal N \subset S^{2d-1} \subset \mathbb R^{2d}$ of size $|\mathcal N| \le 9^{2d}$ (packing balls of radius $\frac{1}{8}$ inside radius $\frac{9}{8}$). Given arbitrary unit $|\alpha\rangle, |\beta\rangle$, pick $|\alpha_0\rangle, |\beta_0\rangle \in \mathcal N$ with $\|\alpha - \alpha_0\|_2, \|\beta - \beta_0\|_2 \le \frac{1}{4}$. Subadditivity of $f_{\cdot,\cdot}$ in each argument yields $f_{\alpha,\beta} \le f_{\alpha_0,\beta_0} + \frac{1}{4} M + \frac{1}{4} M$, so $M(V_R) \le 2\max_{\alpha_0,\beta_0 \in \mathcal N} f_{\alpha_0,\beta_0}(V_R)$. A union bound over $|\mathcal N|^2 \le 9^{4d} = e^{4d\ln 9}$ — noting $c_M C_1^2 = \frac{2704}{24} = 112.6666\ldots > 2$ and $\frac{2704}{24} - 4\ln 9 = 103.8777\ldots > 100$ — gives $\mathbb P(\mathcal E_{\mathrm{BT}}^c) \le 2 e^{-2 m_{\max} - 100 d}$.

(2) On $\mathcal E_R$, Lemma 2.2 yields $G_R^{\mathrm{sym}} \succeq \frac{1}{2} I_{2|R|}$ and $(1 - |\operatorname{Tr} V_\ell|^2/d^2)^{-1} \le \frac{4}{3}$. Enumerate the normalized generators as $w_\gamma \in \{\frac{\hat v_\ell^*}{\sqrt{d}}, \frac{\hat v_\ell^T}{\sqrt{d}}\}_{\ell\in R}$ and define
$$z_\gamma \;:=\; \langle w_\gamma, |\beta\rangle\langle\beta|\rangle_{\mathrm{HS}} \;=\; \operatorname{Tr}\!\big(w_\gamma^\dagger |\beta\rangle\langle\beta|\big) \;=\; \langle\beta|w_\gamma^\dagger|\beta\rangle.$$
*(Equivalently, setting $\tilde z_\gamma := \langle\beta|w_\gamma|\beta\rangle$, one has $z = \tilde z^*$ and $\|\mathcal P_R(|\beta\rangle\langle\beta|)\|_F^2 = (\tilde z^*)^\dagger (G_R^{\mathrm{sym}})^{-1} \tilde z^* = \tilde z^\top (G_R^{\mathrm{sym}})^{-1} \tilde z^*$; the conjugation on $\tilde z$ is essential when $G_R^{\mathrm{sym}}$ is complex Hermitian.)* Since $|\langle\beta|(\hat v_\ell^*)^\dagger|\beta\rangle| = |\langle\beta|\hat v_\ell^T|\beta\rangle| = |\langle\beta^*|\hat v_\ell|\beta^*\rangle|$ and $|\langle\beta|(\hat v_\ell^T)^\dagger|\beta\rangle| = |\langle\beta|\hat v_\ell^*|\beta\rangle| = |\langle\beta^*|\hat v_\ell|\beta^*\rangle|$,
$$\|\mathcal P_R(|\beta\rangle\langle\beta|)\|_F^2 \;=\; z^\dagger (G_R^{\mathrm{sym}})^{-1} z \;\le\; 2\|z\|_2^2 \;=\; \frac{4}{d}\sum_{\ell\in R}\big|\langle\beta^*|\hat v_\ell|\beta^*\rangle\big|^2 \;\le\; \frac{16}{3 d}\, M(V_R)^2.$$
By Cauchy–Schwarz, $\|\mathcal P_R(|\beta\rangle\langle\beta|)\|_1 \le \sqrt{d}\,\|\mathcal P_R(|\beta\rangle\langle\beta|)\|_F \le \frac{4}{\sqrt{3}}\, M(V_R)$. Applying Corollary 1.1(2) at $c = 2$ (prefactor $\frac{3}{4}$) and $\sqrt{m_{\max} + d} \le \sqrt{m_{\max}} + \sqrt{d}$ yields coefficients $\frac{3}{4}\cdot\frac{4}{\sqrt{3}}\cdot 2(1 + C_1) = 106\sqrt{3} = 183.5973\ldots \le 184$ and $\frac{3}{4}\cdot\frac{4}{\sqrt{3}}\cdot 2 C_1 = 104\sqrt{3} = 180.1332\ldots \le 181$ (strict upper ceilings), proving (3.9).

(3) Condition on fixed $(U, V_{S_1})$. Inserting $A = \mathrm{Ad}_U$, $\mathrm{Ad}_{V_j}$ ($j \in S_1$), and $\mathrm{id}_d$ (for $s_i = 0$) into the comb $\mathcal Q$ produces a valid adaptive comb acting solely on the collision registers $B_R$. Contract its output with the PSD, $V_R$-independent POVM effect $I - |\psi_A(U)\rangle\langle\psi_A(U)|$. Applying Lemma 2.1(3) (eq. (2.1)) to $V_R$ alone has $S'_1 = \emptyset$ ($K_1^{(R)} = 0$, so $3^{0/2} = 1$), yielding factor $\sqrt{\mathbb P(\mathcal E_{\mathrm{BT}}^c)}\, e^{\Phi(\mathbf s)/2} \le \sqrt{2}\, e^{-\Phi_{\max} - 50 d + \Phi(\mathbf s)/2} \le \sqrt{2}\, e^{-50 d}$. Averaging over $(U, V_{S_1})$ gives (3.10). $\square$

---

<a id="4-engine-2-swap-compression"></a>
## 4. Engine 2: Deterministic SWAP-Compression & Quadratic $V_{S_1}\times V_{S_1}$ Bound (**ASB-63**)

Recall from [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) §4.2 the adjoint-slot isometry $\tilde{\mathbf S}_{0,k} : \mathcal H_{B_{-k}} \to \mathcal H_{A_O F_T B_{[K_1]}}$, $|\xi\rangle \mapsto |\Phi_{\mathrm{adj}, k}\rangle_{A_O F_T, B_k}|\xi\rangle_{B_{-k}}$, where
$$|\Phi_{\mathrm{adj}, k}\rangle \;:=\; \frac{1}{\sqrt{d_a}}\Big(d\,|\Phi^+_{A_O B_{k,I}}\rangle|\Phi^+_{F_T B_{k,O}}\rangle - |\Phi^+_{A_O F_T}\rangle|\Phi^+_{B_k}\rangle\Big) \;=\; \frac{1}{\sqrt{d_a}}\sum_{u=1}^{d_a} |e_u^*\rangle_{A_O F_T}\,|e_u\rangle_{B_k}$$
for any unit-HS orthonormal basis $\{e_u\}_{u=1}^{d_a}$ of $\mathfrak{sl}(d)$. *(Index verification under $|M\rangle = \sum_{i,o} M_{o,i}|i, o\rangle$: $\sum_{u=1}^{d_a}(e_u^*)_{f,a}(e_u)_{o,i} = \sum_u (e_u^\dagger)_{a,f}(e_u)_{o,i} = \delta_{a,i}\delta_{f,o} - \frac{1}{d}\delta_{a,f}\delta_{i,o}$, matching $\frac{1}{\sqrt{d_a}}(d|\Phi^+_{A_O B_{k,I}}\rangle|\Phi^+_{F_T B_{k,O}}\rangle - |\Phi^+_{A_O F_T}\rangle|\Phi^+_{B_k}\rangle)$ identically!)* Also note $\tilde{\mathbf S}_{0,k} = (I_{A_O F_T}\otimes P_{\mathrm{adj}}^{B_k})\tilde{\mathbf S}_{0,k}^{(1)}$ where $\tilde{\mathbf S}_{0,k}^{(1)}|\xi\rangle := \frac{d}{\sqrt{d_a}}|\Phi^+_{A_O B_{k,I}}\rangle|\Phi^+_{F_T B_{k,O}}\rangle|\xi\rangle$. The `C5b` extraction map and right inverse are
$$\mathcal A_m(H) \;:=\; \langle\Phi^+_{A_O F_T}|(H\otimes I_{F_T})\tilde{\mathbf S}_{0,m}, \qquad R_k(X_k) \;:=\; d\operatorname{Tr}_{F_T}\!\Big[|\Phi^+_{A_O F_T}\rangle\, X_k\,\langle\Phi_{\mathrm{adj}, k}|\Big],$$
for $X_k : \mathcal H_{B_{-k}} \to \mathcal H_{B_{[K_1]}}$. Observe $\mathcal P_{A_O}(R_k(X_k)) = 0$ identically because $\langle\Phi_{\mathrm{adj}, k}|(|\Phi^+_{A_O F_T}\rangle\otimes I_{B_k}) = 0$.

<a id="lemma-4-1"></a>
### Lemma 4.1 (Exact Deterministic `SWAP`-Compression) — **ASB-63** [`PROVED`]

*Let $\mathcal U \subseteq \mathfrak{sl}(d)$ be **any** traceless subspace of dimension $1 \le m_{\mathcal U} \le d_a$ (not necessarily Hermitian-symmetric or transpose-invariant) with unit-HS orthonormal basis $\{q_u\}_{u=1}^{m_{\mathcal U}}$, orthogonal projector $\mathcal P_{\mathcal U}(M) = \sum_{u=1}^{m_{\mathcal U}}\operatorname{Tr}(q_u^\dagger M)\, q_u$, and $S_q := \sum_{u=1}^{m_{\mathcal U}} q_u q_u^\dagger$. Define the compression operator*
$$F_{\mathcal U, k} \;:=\; \sum_{u=1}^{m_{\mathcal U}} q_u^{(A_O)} \otimes \langle q_u|_{B_k} \;:\; \mathcal H_{A_O B_{[K_1]}} \longrightarrow \mathcal H_{A_O B_{-k}},$$
*where $|q_u\rangle_{B_k} = \sqrt{d}(I\otimes q_u)|\Phi_d^+\rangle = \sum_{i,o}(q_u)_{o,i}|i, o\rangle$. Then deterministically (with zero randomness):*

1. **Exact factorization:** $\mathcal P_{\mathcal U}(R_k(X_k)) = \sqrt{\frac{d}{d_a}}\,(I_{A_O}\otimes X_k)\, F_{\mathcal U, k}$.
2. **Exact isometric `SWAP` compressions:**
   - For every $k \ne m$, $\|F_{\mathcal U, k} F_{\mathcal U, m}^\dagger\|_{\mathrm{op}} = \|T_1\|_{\mathrm{op}} \le 1$, where $T_1 \in \mathcal L(\mathbb C^d \otimes \mathbb C^{m_{\mathcal U}})$ has entries
     $$(T_1)_{(a, v), (b, u)} \;=\; (q_u q_v^\dagger)_{a, b} \;=\; \Big(\langle a, q_v^*|_{\mathrm{row}}\,(\mathrm{SWAP}_{A_O, B_I}\otimes I_{B_O})\,|b, q_u^*\rangle_{\mathrm{row}}\Big)^*,$$
     with row-major unit vector $|q_u^*\rangle_{\mathrm{row}} = \sum_{i,o}(q_u^*)_{i,o}|i, o\rangle = |q_u^\dagger\rangle$.
   - For every $k$, $\|(F_{\mathcal U, k}^\dagger F_{\mathcal U, k})^{T_{A_O}}\|_{\mathrm{op}} = \|T_2\|_{\mathrm{op}} \le 1$, where $T_2 \in \mathcal L(\mathbb C^d \otimes \mathbb C^{m_{\mathcal U}})$ has entries
     $$(T_2)_{(a, u), (b, v)} \;=\; (q_u^\dagger q_v)_{b, a} \;=\; \langle a, q_u|_{\mathrm{row}}\,(I_{B_I}\otimes \mathrm{SWAP}_{A_O, B_O})\,|b, q_v\rangle_{\mathrm{row}},$$
     with row-major unit vector $|q_u\rangle_{\mathrm{row}} = \sum_{i,o}(q_u)_{i,o}|i, o\rangle = |q_u^T\rangle$.
3. **Global operator-norm bound:** For every subset $S \subseteq [K_1]$ and every operator tuple $\mathbf X = [X_k]_{k \in S}$ ($\|\mathbf X\|_{\mathrm{row}} := \|\sum_{k\in S} X_k X_k^\dagger\|_{\mathrm{op}}^{1/2}$),
   $$\Big\|\mathcal P_{\mathcal U}\!\Big(\sum_{k\in S} R_k(X_k)\Big)\Big\|_{\mathrm{op}} \;\le\; \sqrt{\frac{d}{d_a}\big(\|S_q\|_{\mathrm{op}} + |S| - 1\big)}\;\|\mathbf X\|_{\mathrm{row}}. \tag{4.1}$$
   *In particular, taking $\mathcal U = \mathfrak{sl}(d)$ ($\|S_q\|_{\mathrm{op}} = \frac{d_a}{d}$) gives $\big\|\sum_{k\in S} R_k(X_k)\big\|_{\mathrm{op}} \le \sqrt{1 + \frac{d(|S|-1)}{d_a}}\,\|\mathbf X\|_{\mathrm{row}}$, and taking $\mathcal U = \mathcal U_R^{\mathrm{sym},0}$ on $\mathcal E_R$ ($\|S_q\|_{\mathrm{op}} \le \frac{12|R|}{d}$ by (2.2)) gives $\big\|\mathcal P_R(\sum_{k\in S} R_k(X_k))\big\|_{\mathrm{op}} \le \sqrt{\frac{12|R| + d(|S|-1)}{d_a}}\,\|\mathbf X\|_{\mathrm{row}}$.*

*Proof.*
(1) Extend $\{q_u\}_{u=1}^{m_{\mathcal U}}$ to a unit-HS orthonormal basis $\{e_u\}_{u=1}^{d_a}$ of $\mathfrak{sl}(d)$ and insert $|\Phi_{\mathrm{adj}, k}\rangle = \frac{1}{\sqrt{d_a}}\sum_{u=1}^{d_a}|e_u^*\rangle_{A_O F_T}|e_u\rangle_{B_k}$ into $R_k(X_k)$. Since $|e_u^*\rangle_{A_O F_T} = \sum_{c,f}(e_u^*)_{f,c}|c, f\rangle$, contracting $F_T$ yields
$$d\operatorname{Tr}_{F_T}\!\big[|\Phi^+_{A_O F_T}\rangle\langle e_u^*|_{A_O F_T}\big] \;=\; \sqrt{d}\sum_{a,c,f}\delta_{a,f}(e_u)_{f,c}\,|a\rangle\langle c| \;=\; \sqrt{d}\, e_u^{(A_O)}.$$
Thus $R_k(X_k) = \sqrt{\frac{d}{d_a}}(I_{A_O}\otimes X_k)\sum_{u=1}^{d_a} e_u^{(A_O)}\otimes \langle e_u|_{B_k}$. Applying $\mathcal P_{\mathcal U}$ on $A_O$ restricts the sum to $u \in [m_{\mathcal U}]$, giving $\sqrt{\frac{d}{d_a}}(I_{A_O}\otimes X_k) F_{\mathcal U, k}$.

(2) For $k \ne m$, $F_{\mathcal U, k} F_{\mathcal U, m}^\dagger = \sum_{u,v=1}^{m_{\mathcal U}} (q_u q_v^\dagger)_{A_O}\otimes |q_v\rangle_{B_m}\langle q_u|_{B_k}$. Since $\{|q_u\rangle\}$ is orthonormal, the nonzero singular values of $F_{\mathcal U, k} F_{\mathcal U, m}^\dagger$ coincide with those of $T_1$. Using the row-major embedding $E_1 := I_d \otimes [|q_u^*\rangle_{\mathrm{row}}]_{u=1}^{m_{\mathcal U}}$ (an exact isometry, $E_1^\dagger E_1 = I_{d m_{\mathcal U}}$):
$$\langle a, q_v^*|_{\mathrm{row}}\,(\mathrm{SWAP}_{A_O, B_I}\otimes I_{B_O})\,|b, q_u^*\rangle_{\mathrm{row}} \;=\; \sum_{c=0}^{d-1}(q_v)_{b,c}\,(q_u^*)_{a,c} \;=\; (q_u^* q_v^T)_{a,b} \;=\; \big((q_u q_v^\dagger)_{a,b}\big)^*.$$
Therefore $T_1 = (E_1^\dagger(\mathrm{SWAP}_{A_O, B_I}\otimes I_{B_O})E_1)^*$, giving $\|T_1\|_{\mathrm{op}} \le \|\mathrm{SWAP}\|_{\mathrm{op}} = 1$.

Similarly, for any $k$, $(F_{\mathcal U, k}^\dagger F_{\mathcal U, k})^{T_{A_O}} = \sum_{u,v=1}^{m_{\mathcal U}}(q_u^\dagger q_v)^T_{A_O}\otimes |q_u\rangle\langle q_v|_{B_k}$ has the same nonzero singular values as $T_2$. With the isometric row-major embedding $E_2 := I_d \otimes [|q_u\rangle_{\mathrm{row}}]_{u=1}^{m_{\mathcal U}}$:
$$\langle a, q_u|_{\mathrm{row}}\,(I_{B_I}\otimes \mathrm{SWAP}_{A_O, B_O})\,|b, q_v\rangle_{\mathrm{row}} \;=\; \sum_{c=0}^{d-1}(q_u^*)_{c,b}\,(q_v)_{c,a} \;=\; (q_u^\dagger q_v)_{b,a}.$$
Hence $T_2 = E_2^\dagger(I_{B_I}\otimes \mathrm{SWAP}_{A_O, B_O})E_2$, giving $\|T_2\|_{\mathrm{op}} \le \|\mathrm{SWAP}\|_{\mathrm{op}} = 1$.

(3) Factor $\mathcal P_{\mathcal U}(\sum_{k\in S} R_k(X_k)) = \sqrt{\frac{d}{d_a}}(I_{A_O}\otimes \mathbf X_{\mathrm{row}})\mathbf F_{\mathrm{col}}$, where $\mathbf F_{\mathrm{col}}$ stacks $F_{\mathcal U, k}$ ($k \in S$). The block matrix $\mathbf F_{\mathrm{col}}\mathbf F_{\mathrm{col}}^\dagger = [F_{\mathcal U, k} F_{\mathcal U, m}^\dagger]_{k,m \in S}$ has diagonal blocks $F_{\mathcal U, k} F_{\mathcal U, k}^\dagger = S_q \otimes I$ (operator norm $\|S_q\|_{\mathrm{op}}$) and $|S| - 1$ off-diagonal blocks per row of operator norm $\le 1$ by part (2). The block Schur test yields $\|\mathbf F_{\mathrm{col}}\|_{\mathrm{op}} \le \sqrt{\|S_q\|_{\mathrm{op}} + |S| - 1}$, proving (4.1). $\square$

*(Remark: Setting $X_k = \frac{\sqrt{d_a}}{d^2}|\Phi^+\rangle_{B_k}$ in (4.1) immediately improves the `C5a` bound of [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.4(2) to $\|\mathcal P_R(\Delta^+)\|_{\mathrm{op}} \le \sqrt{\frac{t}{d^3}(\frac{12|R|}{d} + t - 1)} = O(c_K d^{\theta - 1/2})$; however, Lemma 4.2 below lets us drop $\Delta_{\mathrm{und}}^{(t)}$ altogether in Theorems 3 and 4.)*

<a id="lemma-4-2"></a>
### Lemma 4.2 (Exact Trivial-Slot Identity & Quadratic $V_{S_1}\times V_{S_1}$ Bound) — **ASB-63** [`PROVED`]

1. **Exact trivial-slot identity (all, possibly non-Hermitian, $H$):** For any operator $H \in \mathcal L(\mathcal H_{A_O B_{[K_1]}})$ acting trivially on $B_m$ and $B_{m'}$ with $m \ne m'$, the operator $\tilde{\mathbf S}_{0,m}^\dagger(H\otimes I_{F_T})\tilde{\mathbf S}_{0,m'} : \mathcal H_{B_{-m'}} \to \mathcal H_{B_{-m}}$ (input register $B_m$, output register $B_{m'}$) equals
   $$\tilde{\mathbf S}_{0,m}^\dagger(H\otimes I_{F_T})\tilde{\mathbf S}_{0,m'} \;=\; \frac{1}{d_a}\, P_{\mathrm{adj}}^{B_{m'}}\!\Big(\!\big(H^{T_{A_O}}\big)_{B_{m',I}\leftarrow B_{m,I}} \otimes \mathrm{Id}_{B_{m',O}\leftarrow B_{m,O}}\!\Big)\! P_{\mathrm{adj}}^{B_m}, \tag{4.2}$$
   where $H^{T_{A_O}}$ is the partial transpose on $A_O$ (no complex conjugate). In particular, $\|\tilde{\mathbf S}_{0,m}^\dagger(H\otimes I_{F_T})\tilde{\mathbf S}_{0,m'}\|_{\mathrm{op}} \le \frac{1}{d_a}\|H^{T_{A_O}}\|_{\mathrm{op}}$. For $m = m'$ ($H$ trivial on $B_m$), $\tilde{\mathbf S}_{0,m}^\dagger(H\otimes I_{F_T})\tilde{\mathbf S}_{0,m} = \frac{1}{d}\operatorname{Tr}_{A_O}[H]$.
2. **Quadratic $V_{S_1}\times V_{S_1}$ bound (eliminating `C5a`):** Let $S \subseteq [K_1]$, $\mathbf X = [X_k]_{k\in S}$, and $|w_S\rangle = \sum_{k=1}^{K_1}\tilde{\mathbf S}_{0,k}|\xi_k\rangle$, $|w'_S\rangle = \sum_{m=1}^{K_1}\tilde{\mathbf S}_{0,m}|\eta_m\rangle \in V_{S_1}$, with $\eta_{\mathrm{norm}} := (\sum_{m=1}^{K_1}\|\eta_m\|_2^2)^{1/2}$. Then
   $$\begin{aligned}
   \Big|\langle w_S|\Big(\sum_{k\in S} R_k(X_k)\otimes I_{F_T}\Big)|w'_S\rangle\Big| &\;\le\; \sqrt{\frac{|S|}{d_a} + \frac{d(K_1 - 1)|S|}{d_a^2}}\;\|\mathbf X\|_{\mathrm{row}}\,\|w_S\|_2\,\eta_{\mathrm{norm}},\\
   \Big|\langle w_S|\Big(\mathcal P_R\!\Big(\sum_{k\in S} R_k(X_k)\Big)\otimes I_{F_T}\Big)|w'_S\rangle\Big| &\;\le\; \left(\frac{\sqrt{24}\,|R|}{d_a} + \sqrt{\frac{|S|}{d_a} + \frac{d(K_1 - 1)|S|}{d_a^2}}\right)\!\|\mathbf X\|_{\mathrm{row}}\,\|w_S\|_2\,\eta_{\mathrm{norm}},
   \end{aligned} \tag{4.3}$$
   *where the second inequality holds on $\mathcal E_R$.*

*Proof.*
(1) Substitute $\tilde{\mathbf S}_{0,m} = (I_{A_O F_T}\otimes P_{\mathrm{adj}}^{B_m})\tilde{\mathbf S}_{0,m}^{(1)}$ and $\tilde{\mathbf S}_{0,m'} = (I_{A_O F_T}\otimes P_{\mathrm{adj}}^{B_{m'}})\tilde{\mathbf S}_{0,m'}^{(1)}$. Because $H$ acts trivially on $B_m$ and $B_{m'}$, $P_{\mathrm{adj}}^{B_m}$ commutes right past $H$ onto the input register $B_m$ of $\mathcal H_{B_{-m'}}$, while $P_{\mathrm{adj}}^{B_{m'}}$ commutes left past $H$ onto the output register $B_{m'}$ of $\mathcal H_{B_{-m}}$. Note both projectors act jointly on the $(I, O)$ sub-registers of their respective slots, so $\mathrm{Id}_{B_{m',O}\leftarrow B_{m,O}}$ stays *inside* the $P_{\mathrm{adj}}$ sandwich. Contracting $F_T$ between $\langle\Phi^+_{F_T B_{m,O}}|$ and $|\Phi^+_{F_T B_{m',O}}\rangle$ gives $\frac{1}{d}\mathrm{Id}_{B_{m',O}\leftarrow B_{m,O}}$, and contracting $A_O$ gives, for any computational basis indices $i, j$,
$$\langle j|_{B_{m',I}}\langle\Phi^+_{A_O B_{m,I}}|H|\Phi^+_{A_O B_{m',I}}\rangle|i\rangle_{B_{m,I}} \;=\; \frac{1}{d}\langle i|_{A_O} H |j\rangle_{A_O} \;=\; \frac{1}{d}\langle j|_{A_O} H^{T_{A_O}} |i\rangle_{A_O}.$$
Multiplying by the prefactor $\frac{d^2}{d_a}$ gives (4.2) identically for arbitrary (even non-Hermitian, bipartite) $H$. For $m = m'$, $\operatorname{Tr}_{F_T B_m}[\Pi_{\Phi_{\mathrm{adj}, m}}] = \frac{1}{d} I_{A_O}$ yields $\frac{1}{d}\operatorname{Tr}_{A_O}[H]$.

(2) Let $\mathcal U \in \{\mathfrak{sl}(d),\, \mathcal U_R^{\mathrm{sym},0}\}$. By Lemma 4.1(1), split $(F_{\mathcal U, k}\otimes I_{F_T})|w'_S\rangle = (F_{\mathcal U, k}\otimes I_{F_T})\tilde{\mathbf S}_{0,k}|\eta_k\rangle + (F_{\mathcal U, k}\otimes I_{F_T})|w'_{S, \ne k}\rangle$, where $|w'_{S, \ne k}\rangle := \sum_{m \ne k}\tilde{\mathbf S}_{0,m}|\eta_m\rangle$.

- *Diagonal piece ($m = k$):* Expanding $|\Phi_{\mathrm{adj}, k}\rangle = \frac{1}{\sqrt{d_a}}\sum_{v=1}^{d_a}|e_v^*\rangle_{A_O F_T}|e_v\rangle_{B_k}$ (extending $\{q_u\}$) and contracting $\langle q_u | e_v \rangle = \delta_{uv}$ yields
  $$(F_{\mathcal U, k}\otimes I_{F_T})|\Phi_{\mathrm{adj}, k}\rangle \;=\; \frac{1}{\sqrt{d_a}}\sum_{u=1}^{m_{\mathcal U}} (q_u \otimes I_{F_T})|q_u^*\rangle_{A_O F_T} \;=\; \frac{1}{\sqrt{d_a}}\sum_{a,f=0}^{d-1}(S_q)_{a,f}\,|a, f\rangle_{A_O F_T}.$$
  - For $\mathcal U = \mathfrak{sl}(d)$, $S_q = \frac{d_a}{d} I_d$, so $(F_k\otimes I_{F_T})|\Phi_{\mathrm{adj}, k}\rangle = \sqrt{\frac{d_a}{d}}\,|\Phi^+_{A_O F_T}\rangle$. Thus $(I_{A_O F_T}\otimes X_k)(F_k\otimes I_{F_T})\tilde{\mathbf S}_{0,k}|\eta_k\rangle \in V_A$, which is **annihilated identically** by $\langle w_S|$ because $V_A \perp V_{S_1}$.
  - For $\mathcal U = \mathcal U_R^{\mathrm{sym},0}$ on $\mathcal E_R$, $\|S_q\|_{\mathrm{op}} \le \frac{12|R|}{d}$ (eq. (2.2)) and $\operatorname{Tr}(S_q) = m_R = 2|R|$, so $\|(F_{R,k}\otimes I_{F_T})|\Phi_{\mathrm{adj}, k}\rangle\|_2 = \frac{\|S_q\|_F}{\sqrt{d_a}} \le \sqrt{\frac{\|S_q\|_{\mathrm{op}}\operatorname{Tr}(S_q)}{d_a}} \le \frac{\sqrt{24}\,|R|}{\sqrt{d\,d_a}}$. Cauchy–Schwarz over $k \in S$ contributes at most $\sqrt{\frac{d}{d_a}}\|\mathbf X\|_{\mathrm{row}}\|w_S\|_2\cdot\frac{\sqrt{24}\,|R|}{\sqrt{d\,d_a}}\eta_{\mathrm{norm}} = \frac{\sqrt{24}\,|R|}{d_a}\|\mathbf X\|_{\mathrm{row}}\|w_S\|_2\,\eta_{\mathrm{norm}}$.

- *Off-diagonal piece ($m \ne k$):* By Cauchy–Schwarz over $k \in S$, it suffices to bound $\frac{d}{d_a}\sum_{k\in S}\|(F_{\mathcal U, k}\otimes I_{F_T})|w'_{S, \ne k}\rangle\|_2^2$. Expand this as
  $$\frac{d}{d_a}\sum_{k\in S}\sum_{\substack{m, m' \in [K_1] \\ m, m' \ne k}} \langle\eta_m|\tilde{\mathbf S}_{0,m}^\dagger\big(F_{\mathcal U, k}^\dagger F_{\mathcal U, k}\otimes I_{F_T}\big)\tilde{\mathbf S}_{0,m'}|\eta_{m'}\rangle.$$
  Because $F_{\mathcal U, k}^\dagger F_{\mathcal U, k}$ acts **strictly trivially on $B_m$ and $B_{m'}$**:
  - For $m = m' \ne k$: part (1) gives $\frac{1}{d}\operatorname{Tr}_{A_O}[F_{\mathcal U, k}^\dagger F_{\mathcal U, k}] = \frac{1}{d}\sum_{u=1}^{m_{\mathcal U}} |q_u\rangle\langle q_u|_{B_k} \preceq \frac{1}{d} I$, summing over $k \in S$ to $\le \frac{|S|}{d}\eta_{\mathrm{norm}}^2$.
  - For $m \ne m'$ (both $\ne k$): part (1) and **Lemma 4.1(2)** ($\|(F_{\mathcal U, k}^\dagger F_{\mathcal U, k})^{T_{A_O}}\|_{\mathrm{op}} = \|T_2\|_{\mathrm{op}} \le 1$) show every off-diagonal block has norm $\le \frac{1}{d_a}$. There are $K_1 - 2 < K_1 - 1$ off-diagonal terms per row $m$, so the block Schur test plus summing over $k \in S$ yields $\le \frac{(K_1 - 1)|S|}{d_a}\eta_{\mathrm{norm}}^2$.

  Multiplying by $\frac{d}{d_a}$ gives $\big(\frac{|S|}{d_a} + \frac{d(K_1 - 1)|S|}{d_a^2}\big)\eta_{\mathrm{norm}}^2$. Taking the square root yields (4.3). $\square$

*(Why dropping `C5a` leaks zero bias or causality: in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md), $\Delta_{\mathrm{und}}^{(t)}$ was solely a pre-projection variance-reduction subtraction inside $H_{\mathrm{raw}}^{(t)}$ to shrink $\|b\|_\star$. Setting $H_{\mathrm{raw}}^{(t)} = \varphi_2(\rho_{[t]})$ preserves prefix-measurability, $A_O$-tracelessness, and exact vanishing of $V_A \times V_{A,R}$ and $V_A \times V_{S_1}$ identically, while (4.3) directly suppresses the $V_{S_1}\times V_{S_1}$ error of $H_{\mathrm{corr}}^{\mathrm{und}}(T^*)$ by $O(K_1/d^{3/2}) = O(d^{\theta - 1/2})$.)*

---

<a id="5-engine-3-undamped-contraction"></a>
## 5. Engine 3: Undamped Hybrid-Norm Causal Banach Contraction & Sharper Damped Contraction (**ASB-63**)

Recall the finite-dimensional **real** Banach space $(\mathcal X_t, \|\cdot\|_\star)$ from [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) §4.3: triples
$$T \;=\; \Big(\mathbf T_{\le t, 0},\;\; (T_{s,s})_{s=t+1}^{K_1},\;\; (\mathbf T_{<s, s})_{s=t+1}^{K_1}\Big)$$
where each $T_{k,0}$ takes the form $\tilde T_{k,0}\otimes I_{B_{>t}}$, each $T_{s,s}$ takes the form $\tilde T_{s,s}\otimes I_{B_{>s}}$, and each $T_{m,s}$ ($m < s$) takes the form $\tilde T_{m,s}\otimes I_{B_{>s}}$ with $\operatorname{Tr}_{B_{s,O}}(T_{m,s}) = 0$, forming a real linear subspace (real-linear because the synthesis adds $Z^\dagger$) endowed with the 3-part hybrid norm
$$\|T\|_\star \;:=\; \underbrace{\|\mathbf T_{\le t, 0}\|_{\mathrm{row}}}_{\text{part } A} \;+\; \underbrace{\left(\sum_{s=t+1}^{K_1}\|T_{s,s}\|_{\mathrm{op}}^2\right)^{\!1/2}}_{\text{part } B} \;+\; \underbrace{\sum_{s=t+1}^{K_1}\|\mathbf T_{<s, s}\|_{\mathrm{row}}}_{\text{part } C}. \tag{5.1}$$

### 5.1 Undamped Causal Synthesis & Contraction

Dropping **all three resolvent weights** ($W_0 = W_{\mathrm{post}, s} = W_{s-1} := I$) in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (4.9) (with $\mathbf G_{I, J}[k, m] := \tilde{\mathbf S}_{0,k}^\dagger \tilde{\mathbf S}_{0,m}$, $D_s = I$, and $\mathcal Q \in \{\mathcal Q_R := I - \mathcal P_{A_O} - \mathcal P_R,\; I - \mathcal P_{A_O}\}$), define the **undamped** synthesis operators:
$$\begin{aligned}
Z_0 &\;:=\; \sum_{k=1}^t R_k(X_{k,0}), \qquad \mathbf X_{\le t, 0} := \mathbf T_{\le t, 0}\,\mathbf G_{I, [t]}^{-1}, \qquad H_0(T) := \mathcal Q(Z_0 + Z_0^\dagger),\\
Z_{s,s} &\;:=\; R_s(T_{s,s}) - P_s, \qquad P_s := \mathcal P_{B_{s,O}}\big(R_s(T_{s,s})\big),\\
Z_{<s, s} &\;:=\; \sum_{m=1}^{s-1} R_m(X_{m,s}), \qquad \mathbf X_{<s, s} := \mathbf T_{<s, s}\,\mathbf G_{I, [s-1]}^{-1},\\
H_s(T) &\;:=\; \mathcal Q(Z_{s,s} + Z_{s,s}^\dagger) + \mathcal Q(Z_{<s, s} + Z_{<s, s}^\dagger), \qquad H_{\mathrm{corr}}^{\mathrm{und}}(T) := H_0(T) + \sum_{s=t+1}^{K_1} H_s(T).
\end{aligned} \tag{5.2}$$
Define the forward-only routing map $\mathcal F^{\mathrm{und}} = I + E^{\mathrm{und}} : \mathcal X_t \to \mathcal X_t$ identically to [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (4.10):
$$(\mathcal F^{\mathrm{und}} T)_{k,0} := \mathcal A_k(H_0), \qquad (\mathcal F^{\mathrm{und}} T)_{s,s} := \mathcal A_s\!\left(H_0 + \sum_{r=t+1}^s H_r\right), \qquad (\mathcal F^{\mathrm{und}} T)_{m,s} := \mathcal A_m(H_s) \;\; (m < s).$$

<a id="proposition-5-1"></a>
### Proposition 5.1 (Undamped Contraction, Bounds & Dynamic-Order Causality) — **ASB-63** [`PROVED`]

*Assume $d \ge 40$, $1 \le K_1 \le \frac{1}{100} d_a$, and $0 \le m_R \le \frac{1}{100} d_a$ (set $x := K_1/d_a \le 0.01$, $y := m_R/d_a \le 0.01$, $z := x + y \le 0.02$, and $g_{\mathrm{inv}} := (1 - \frac{K_1 - 1}{d_a})^{-1} \le \frac{100}{99}$).*

1. **Analytic contraction (strict-triangle self-term, no partial-transpose square):** $\mathcal X_t$ is invariant under $E^{\mathrm{und}}$, and
   $$\|E^{\mathrm{und}}\|_{\star \to \star} \;\le\; 5.4471\,\sqrt{z} + \frac{3.3173}{d} \;<\; 5.5\,\sqrt{z} + \frac{3.4}{d} \;<\; 6\!\left(\sqrt{z} + \frac{1}{d}\right). \tag{5.3}$$
   *In particular, $\|E^{\mathrm{und}}\|_{\star\to\star} < \frac{1}{2}$ holds rigorously whenever **either**:*
   - *$K_1 + m_R \le 4\times 10^{-3} d_a$ and $d \ge 40$ (via the sharper bound: $5.5\sqrt{0.004} + \frac{3.4}{40} \le 0.4329 < \frac{1}{2}$; discrete $d = 40$ max on $K_1 + m_R \le 6$ is $\le 0.3792$); or*
   - *$K_1 + m_R \le 3\times 10^{-3} d_a$ and $d \ge 40$ (already via the looser factor $6$: $6(\sqrt{0.003} + \frac{1}{40}) \le 0.4787 < \frac{1}{2}$; at $K_1 + m_R \le 2\times 10^{-3} d^2$, $\le 0.4185 < \frac{1}{2}$, and at $2\times 10^{-3} d_a$, $\le 0.4184 < \frac{1}{2}$).*

   *(Caution: the explicit assumption $K_1 + m_R \le 4\times 10^{-3} d_a$ or $3\times 10^{-3} d_a$ is essential — it does **not** follow from $K_1, m_R \le 0.01 d_a$ alone, where at $d = 40, K_1 = m_R = 15$ one has $\|E^{\mathrm{und}}\| > 0.70$, and for the loose factor $6$ at $d = 40$ the exact cutoff for $< \frac{1}{2}$ is $(\frac{1}{12} - \frac{1}{40})^2 = \frac{49}{14400} \approx 3.4027\times 10^{-3}$.)*

   Whenever $\|E^{\mathrm{und}}\|_{\star\to\star} < \frac{1}{2}$, for every $b \in \mathcal X_t$ the fixed point $T^* := (I + E^{\mathrm{und}})^{-1} b \in \mathcal X_t$ exists uniquely with $\|T^*\|_\star \le 2\|b\|_\star$, and solves $\mathcal A_k(\mathcal Q(H_{\mathrm{raw}}^{(t)}) - H_{\mathrm{corr}}^{\mathrm{und}}(T^*)) = 0$ for all $k \in [K_1]$.

2. **Exact dynamic-order prefix-measurable causality:** If $H_{\mathrm{raw}}^{(t)}$ acts trivially on $B_{t+1..K_1}$ and depends only on the ordered prefix $\pi_{1..t}$, then for every $s > t$, $H_s(T^*)$ acts trivially on $B_{s+1..K_1}$, obeys $\operatorname{Tr}_{B_{s,O}}(H_s(T^*)) = 0$, and depends only on $\pi_{1..s}$. Consequently,
   $$\sum_{t=0}^{K_1}\sum_{\pi \in S_{K_1}} \operatorname{Tr}\!\big[M_B^{(t,\pi)}\,\hat W^{(t,\pi)}\big] \;=\; 0$$
   for every dynamic-order Wechsler $\mathrm{QC\text{-}CC}(1, K_1)$ comb.

3. **Operator norm, $A_O$-variance & $V_{S_1}\times V_{S_1}$ quadratic bound (on $\mathcal E_R$):** For every $T \in \mathcal X_t$ and every $|w_S\rangle = \sum_{k=1}^{K_1}\tilde{\mathbf S}_{0,k}|\xi_k\rangle \in V_{S_1}$:
   $$\begin{aligned}
   \big\|H_{\mathrm{corr}}^{\mathrm{und}}(T)\big\|_{\mathrm{op}} &\;\le\; 10\,\sqrt{1 + \frac{12|R| + d K_1}{d_a}}\;\|T\|_\star,\\
   \sqrt{v_{\max}\!\big(H_{\mathrm{corr}}^{\mathrm{und}}(T)\big)} &\;\le\; 5\,\|T\|_\star,\\
   \big|\langle w_S|\big(H_{\mathrm{corr}}^{\mathrm{und}}(T)\otimes I_{F_T}\big)|w_S\rangle\big| &\;\le\; 10\!\left(\sqrt{\frac{K_1}{d_a} + \frac{d K_1^2}{d_a^2}} + \frac{\sqrt{24}\,|R|}{d_a}\right)\!\|T\|_\star\,\sum_{k=1}^{K_1}\|\xi_k\|_2^2.
   \end{aligned} \tag{5.4}$$

*Proof.*
(1)–(2) Invariance of $\mathcal X_t$, strict block-lower-triangularity of $\mathcal F^{\mathrm{und}}$, and dynamic-order prefix-measurability follow verbatim from [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Proposition 4.2(2) (since $\mathbf G_{I, J}^{-1}$ acts trivially on $B_{>s}$ and commutes with $\operatorname{Tr}_{B_{s,O}}$). Note that setting $W_0 = W_{\mathrm{post}, s} = W_{s-1} = I$ completely eliminates $\operatorname{Tr}_{A_O}[R\Pi R]$. Using Lemma 4.1(1), the exact one-sided variances are:
- For $Z_0 = \sum_{k=1}^t R_k(X_{k,0}) = \sqrt{\frac{d}{d_a}}(I_{A_O}\otimes \mathbf X_0)\mathbf F_{\mathrm{col}}$:
  $$v_{\max}^{\mathrm{R}}(Z_0) = \Big\|\frac{1}{d_a}\sum_{k,m} X_{k,0}\operatorname{Tr}_{A_O}[F_k F_m^\dagger] X_{m,0}^\dagger\Big\|_{\mathrm{op}} = \|\mathbf X_0 \mathbf G_{I,[t]}\mathbf X_0^\dagger\|_{\mathrm{op}} = \|\mathbf T_0 \mathbf G_{I,[t]}^{-1}\mathbf T_0^\dagger\|_{\mathrm{op}} \le g_{\mathrm{inv}}\|\mathbf T_0\|_{\mathrm{row}}^2,$$
  $$Z_0^\dagger Z_0 \preceq \frac{d}{d_a}\|\mathbf X_0\|_{\mathrm{row}}^2\sum_{k=1}^t F_k^\dagger F_k \;\implies\; v_{\max}^{\mathrm{L}}(Z_0) \le \frac{1}{d_a}\|\mathbf X_0\|_{\mathrm{row}}^2\Big\|\sum_{k=1}^t P_{\mathrm{adj}}^{B_k}\Big\|_{\mathrm{op}} \le \frac{K_1}{d_a} g_{\mathrm{inv}}^2 \|\mathbf T_0\|_{\mathrm{row}}^2.$$
- Identical bounds hold for each $Z_{<s, s}$ with $\|\mathbf T_{<s, s}\|_{\mathrm{row}}$.
- For $Z_{s,s} = R_s(T_{s,s}) - P_s$: $v_{\max}^{\mathrm{R}}(R_s) \le \|T_{s,s}\|_{\mathrm{op}}^2$, $v_{\max}^{\mathrm{L}}(R_s) \le \frac{1}{d_a}\|T_{s,s}\|_{\mathrm{op}}^2$, and by [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 4.1(3) (at $W_J = I$, replacing $1/c$ by $1$), $\|P_s\|_{\mathrm{op}} \le p_{\mathrm{bnd}}\|T_{s,s}\|_{\mathrm{op}}$ with $p_{\mathrm{bnd}} := \frac{1 + d^{-1/2}}{\sqrt{d_a}}$.

Put $r_R := \frac{m_R + K_1 - 1}{d_a} < z$, $s_{\mathrm{L}} := d_a^{-1/2} + p_{\mathrm{bnd}}$, and $s_{\mathrm{R}} := 1 + p_{\mathrm{bnd}}$. Applying [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 4.1(1)–(2) (eqs. (4.3)–(4.4)) to all 9 blocks of $E^{\mathrm{und}}$ gives:
- **Col $A$:** $E_{CA} = 0$,
  $$E_{AA} \le \sqrt{(1+x)x}\, g_{\mathrm{inv}} + \sqrt{r_R}\big(\sqrt{g_{\mathrm{inv}}} + \sqrt{x}\, g_{\mathrm{inv}}\big), \qquad E_{BA} \le \sqrt{x}\big(\sqrt{g_{\mathrm{inv}}} + \sqrt{x}\, g_{\mathrm{inv}}\big).$$
- **Col $B$:** $E_{AB} = 0$,
  $$E_{BB}^{\mathrm{self}} \le p_{\mathrm{bnd}} + s_{\mathrm{L}} + \sqrt{y}\,(s_{\mathrm{R}} + s_{\mathrm{L}}), \qquad E_{BB}^{\mathrm{up}} \le \sqrt{x}\big(\sqrt{1+x} + \sqrt{x} + 2\sqrt{K_1}\, p_{\mathrm{bnd}}\big)$$
  (using $\|\mathbf T_{\mathrm{diag}}\|_{\mathrm{row}} \le \|\mathbf T_{\mathrm{diag}}\|_{\ell_2}$ and the triangle inequality for $\sqrt{v_{\max}^{\mathrm{L/R}}}$ on $Y_{<s'} = \sum_{s=t+1}^{s'-1}(R_s(T_{s,s}) - P_s)$), and since $\Pi_R^{B_m}$ commutes with $\tilde{\mathbf S}_{0,s}^\dagger$ ($m < s$), $\mathcal A_m(\mathcal P_R(R_s(T_{s,s}))) = T_{s,s}\Pi_R^{B_m}\mathbf G_I[s, m]$ has norm $\le \frac{1}{d_a}\|T_{s,s}\|_{\mathrm{op}}$, yielding
  $$E_{CB} \le \sqrt{K_1}\!\left[\frac{2\sqrt{K_1}}{d_a} + \big(\sqrt{1+x} + \sqrt{r_R}\big)(p_{\mathrm{bnd}} + s_{\mathrm{L}})\right].$$
- **Col $C$ (including $s' = s$ self-term via strict $\ell_2$-triangle inequality):** $E_{AC} = 0$, $E_{CC} = E_{AA}$, and $E_{BC} \le E_{BC}^{\mathrm{strict}} + E_{BC}^{\mathrm{self}}$ with $E_{BC}^{\mathrm{strict}} = E_{BA}$ and (for $s' = s$, where $T_{m,s}$ acts non-trivially on $B_s$)
  $$E_{BC}^{\mathrm{self}} \le \frac{\sqrt{K_1}}{d_a} g_{\mathrm{inv}} + \sqrt{x}\, g_{\mathrm{inv}} + \sqrt{y}\big(\sqrt{g_{\mathrm{inv}}} + \sqrt{x}\, g_{\mathrm{inv}}\big).$$

*Closed-form analytic column sums (zero grid dependence):* For all $d \ge 40$, $x \in (0, 0.01]$, $y \in [0, 0.01]$, $z = x + y \le 0.02$, we have $g_{\mathrm{inv}} \le \frac{100}{99}$, $r_R < z$, $\sqrt{K_1}\, p_{\mathrm{bnd}} = (1 + d^{-1/2})\sqrt{x}$, and $d/\sqrt{d_a} \le 40/\sqrt{1599}$ (all upper envelopes strictly decreasing in $d \ge 40$). Substituting gives (strict `ceil4` ceilings):
- **Col $A$:** $E_{AA} + E_{BA} \le 3.2273\,\sqrt{z}$ (exact envelope `3.22723478...`);
- **Col $B$:** $E_{BB}^{\mathrm{self}} + E_{BB}^{\mathrm{up}} + E_{CB} \le 5.3384\,\sqrt{x} + 1.0830\,\sqrt{y} + \frac{3.3173}{d} \le 5.4471\,\sqrt{z} + \frac{3.3173}{d}$ by Cauchy–Schwarz on $(5.33836342, 1.08293161)$ (exact `5.44709693...`, `3.31726457...`);
- **Col $C$:** $E_{CC} + E_{BC}^{\mathrm{strict}} + E_{BC}^{\mathrm{self}} \le 4.4508\,\sqrt{z}$ (exact `4.45076601...`).

This establishes (5.3) analytically for all $d \ge 40$. *(Sanity point at $d = 40, K_1 = m_R = 3$: exact column sums are `[0.147010, 0.334977, 0.236684]`, strict ceilings `[0.1471, 0.3350, 0.2367]`, max $\le 0.3350 < 0.5$.)*

(3) Note $\mathcal P_{A_O}(Z_0) = \mathcal P_{A_O}(Z_{s,s}) = \mathcal P_{A_O}(Z_{<s, s}) = 0$ identically (since $\mathcal P_{A_O}$ commutes with $\mathcal P_{B_{s,O}}$). Applying **Lemma 4.1(3)** (eq. (4.1)) to $Z_0$, to $\sum_{s>t} R_s(T_{s,s})$ (via $\|\mathbf T_{\mathrm{diag}}\|_{\mathrm{row}} \le \|\mathbf T_{\mathrm{diag}}\|_{\ell_2}$), and in $\ell_1$ to each $Z_{<s,s}$ bounds all $R_k$-sums (including both $I$ and $-\mathcal P_R$, plus adjoints) by $4 g_{\mathrm{inv}}\sqrt{1 + \frac{12|R| + d K_1}{d_a}}\,\|T\|_\star$. For the remaining $-\sum_{s>t}\mathcal Q_R(P_s + P_s^\dagger)$:
- $\|\sum_{s>t} P_s\|_{\mathrm{op}} \le \sqrt{K_1}\, p_{\mathrm{bnd}}\|\mathbf T_{\mathrm{diag}}\|_{\ell_2} = (1 + d^{-1/2})\sqrt{x}\,\|\mathbf T_{\mathrm{diag}}\|_{\ell_2} \le (1 + 40^{-1/2})\sqrt{x}\,\|\mathbf T_{\mathrm{diag}}\|_{\ell_2}$.
- **Exact $v_{\max}^{\mathrm{L}}$ bound on $\mathcal P_R(P_s)$:** Decompose $P_s = P_s^{(1)} - P_s^{(2)}$ as in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 4.1(3); the second term $P_s^{(2)}$ is proportional to $I_{A_O}$ and killed identically by $\mathcal P_R$. The first term $P_s^{(1)} = \frac{1}{\sqrt{d_a}}(\sum_f |f\rangle_{A_O}\otimes T_{s,s,f})\langle\Phi^+_{A_O B_{s,I}}|\otimes I_{B_{s,O}}$ satisfies $(P_s^{(1)})^\dagger P_s^{(1)} = \frac{1}{d_a}\Pi_{\Phi^+}^{(A_O B_{s,I})}\otimes (T_{s,s}^\dagger T_{s,s}) \otimes I_{B_{s,O}}$, so taking $\frac{1}{d}\operatorname{Tr}_{A_O}$ yields the **exact** identity $v_{\max}^{\mathrm{L}}(P_s^{(1)}) = \frac{1}{d^2 d_a}\|T_{s,s}\|_{\mathrm{op}}^2$. By (2.3) and Cauchy–Schwarz over $s > t$,
  $$\Big\|\mathcal P_R\!\Big(\sum_{s>t} P_s\Big)\Big\|_{\mathrm{op}} \;\le\; \sqrt{\frac{12|R|\, K_1}{d^2 d_a}}\;\|\mathbf T_{\mathrm{diag}}\|_{\ell_2} \;=\; \sqrt{\frac{6 m_R}{d^2}}\,\sqrt{x}\;\|\mathbf T_{\mathrm{diag}}\|_{\ell_2}, \tag{5.5}$$
  using $m_R = 2|R|$ on $\mathcal E_R$ (since $G_R^{\mathrm{sym}} \succeq \frac{1}{2} I_{2|R|}$).

Combining the $R_k$ and $P_s$ contributions gives the first line of (5.4) (coefficient $\le 4\cdot\frac{100}{99} + 2(1+40^{-1/2})\sqrt{0.01} + 2\sqrt{0.06\cdot 0.01} < 4.4 < 10$). For $v_{\max}$, the Pythagorean inequality $v_{\max}(\mathcal Q_R(H)) \le v_{\max}(H)$ and $\sqrt{v_{\max}(Z + Z^\dagger)} \le \sqrt{v_{\max}^{\mathrm{R}}(Z)} + \sqrt{v_{\max}^{\mathrm{L}}(Z)}$ yield $\le (2 g_{\mathrm{inv}} + 2\sqrt{x}\, g_{\mathrm{inv}} + 2(1 + 40^{-1/2})\sqrt{x})\|T\|_\star < 2.5\,\|T\|_\star < 5\,\|T\|_\star$.

Finally, for the third line of (5.4), apply **Lemma 4.2(2)** (eq. (4.3)) to $Z_0$, $\sum_{s>t} R_s(T_{s,s})$, and each $Z_{<s,s}$ (and their adjoints, since $|\langle w_S|Z^\dagger|w_S\rangle| = |\langle w_S|Z|w_S\rangle|$), using $\|w_S\|_2 \le \sqrt{5/4}\,(\sum_{k=1}^{K_1}\|\xi_k\|_2^2)^{1/2}$ (since $\|\mathbf G_{I,[K_1]}\|_{\mathrm{op}} \le 1 + \frac{K_1-1}{d_a} < \frac{5}{4}$):
- On **parts $A$ and $C$**, the coefficient is $4 g_{\mathrm{inv}}\sqrt{5/4} \le 4\cdot\frac{100}{99}\sqrt{5/4} = 4.517309\ldots \le 4.5174 < 10$.
- On **part $B$**, the $R_s(T_{s,s})$ terms give $4\sqrt{5/4} = 4.472135\ldots \le 4.4722$ (since $D_s = I$, no $g_{\mathrm{inv}}$); adding the $-\sum_{s>t}\mathcal Q_R(P_s + P_s^\dagger)$ contribution via $|\langle w_S|(P_s + P_s^\dagger)|w_S\rangle| \le 2\|P_s\|_{\mathrm{op}}\|w_S\|_2^2 \le \frac{5}{2}\|P_s\|_{\mathrm{op}}\sum_k\|\xi_k\|_2^2$ adds $\frac{5}{2}(1 + 40^{-1/2})\sqrt{x} \le 2.8953\sqrt{x}$ from $P_s$ and $\frac{5}{2}\sqrt{6 m_R/d^2}\sqrt{x} \le \frac{5}{2}\sqrt{0.06}\sqrt{x} \le 0.6124\sqrt{x}$ from $-\mathcal P_R(P_s)$ (via (5.5), since $m_R \le 0.01 d_a < 0.01 d^2$). Summing yields exact total
  $$4\sqrt{\tfrac{5}{4}} + \frac{5}{2}\big(1 + 40^{-1/2}\big) + \frac{5}{2}\sqrt{0.06} \;=\; 7.9797931\ldots \;\le\; 7.9798 \;<\; 10.$$
  *(Note the sum of individually rounded sub-terms is $4.4722 + 2.8953 + 0.6124 = 7.9799 < 10$.)* $\square$

*(Numerical cross-check in [`checks/verify_milestone4.py`](../checks/verify_milestone4.py): verified on randomly generated dynamic-order adaptive Wechsler combs with coherent $d_m = 2$ memory, non-unitary post-$A$ instruments, and active $\mathcal Q_R$, achieving exact cancellation $|\sum_{t,\pi}\operatorname{Tr}[M_B^{(t,\pi)}\hat W^{(t,\pi)}]| \sim 10^{-18}$ while individual branches are $\sim 10^{-4}$–$10^{-3}$.)*

<a id="5-2-damped-contraction"></a>
### 5.2 Sharper Damped Contraction for $K$-Oracle Exact $\Theta(d^2/\sqrt{\varepsilon})$ (**ASB-63**) [`PROVED`]

For the $K$-oracle diluted switch $R_{1,\mu}^{(1, K)}$ at full scale $K = \lfloor c_K d^2 \rfloor$ ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Theorem 2, `ASB-43`), retain the damped resolvent synthesis of [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (4.9) (keeping $\|H_{\mathrm{corr}}\|_{\mathrm{op}} = O(1)$), substituting the exact partial-transpose identity $\frac{1}{d}\operatorname{Tr}_{A_O}[R\Pi R] = \frac{1}{d^2}(R^{T_{A_O}})^2$, our sharper **Corollary 1.1(1)** bound $R_t(2)^{T_{A_O}} \preceq \frac{3}{4} I$ (replacing $\frac{\sqrt{e}}{2} I$), and the strict-triangle self-term $E_{BC} \le E_{BC}^{\mathrm{strict}} + E_{BC}^{\mathrm{self}}$. At $d \ge 40$, $c_K = 2\times 10^{-4}$, the uniform damped contraction norm $\|E^{\mathrm{damp}}\|_{\star\to\star}$ drops from `0.4053` (no $\mathcal Q_R$) / `0.4363` (with $\mathcal Q_R$) in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Proposition 4.2 to (strict `ceil4` upper bounds):

| Variant for $v_{\max}^{\mathrm{L/R}}(R_s W_s - P_s W_s)$ | Without $\mathcal Q_R$ (exact $\to$ `ceil4`) | With $\mathcal Q_R$ (exact $\to$ `ceil4`) |
| :--- | :---: | :---: |
| **Triangle inequality:** $\sqrt{v_{\max}^{\mathrm{L/R}}(R_s W_s)} + \alpha_P$ | `0.3765485` $\to$ **`0.3766`** | `0.4004014` $\to$ **`0.4005`** |
| **Operator Cauchy–Schwarz** ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Prop. 4.2): $\sqrt{2(\cdot + \cdot)}$ | `0.3915294` $\to$ **`0.3916`** | `0.4222340` $\to$ **`0.4223`** |

All four bounds are strictly below $\frac{1}{2}$, yielding strictly tighter constants in `ASB-43` ($\varepsilon \ge c_*\min(K\mu,\, K d^2 \mu^2)$ for all $d \ge 2$, $1 \le K \le \max(1, \lfloor c_K d^2\rfloor)$).

---

<a id="6-single-oracle-qcc1n"></a>
## 6. Single-Oracle $\mathrm{QC\text{-}CC}(1, N)$: Theorems 3–4 and Corollaries 3.1 & 4.1 (**ASB-64**, **ASB-65**)

### 6.1 Repaired $\mathcal P_R(\varphi_2(\rho_{[t]}))$ Block Bounds & Tightened Good-String Set (**ASB-64**)

<a id="lemma-6-1"></a>
#### Lemma 6.1 ($V_{S_1}\times V_{S_1}$ Bounds for $\mathcal P_R(\varphi_2(\rho_{[t]}))$ on $\mathcal E_R \cap \mathcal E_{\mathrm{BT}}$) — **ASB-64** [`PROVED`]

*Let **$d \ge 3$**, $c = 2$, $0 \le t \le K_1$, and $V_R \in \mathcal E_R \cap \mathcal E_{\mathrm{BT}}$, with $\Lambda := 184\sqrt{m_{\max}/d} + 181$ from (3.9). Then:*
1. **Diagonal ($k = m$):** For $k > t$, $\tilde{\mathbf S}_{0,k}^\dagger(\mathcal P_R(\varphi_2(\rho_{[t]}))\otimes I_{F_T})\tilde{\mathbf S}_{0,k} = 0$. For $k \le t$,
   $$\big\|\tilde{\mathbf S}_{0,k}^\dagger\big(\mathcal P_R(\varphi_2(\rho_{[t]}))\otimes I_{F_T}\big)\tilde{\mathbf S}_{0,k}\big\|_{\mathrm{op}} \;\le\; \frac{3\sqrt{3}}{2}\,\frac{\sqrt{|R|}}{d} \;<\; 3\,\frac{\sqrt{|R|}}{d}.$$
2. **Off-diagonal ($k \ne m$, all pairs in $[K_1]$):**
   $$\big\|\tilde{\mathbf S}_{0,k}^\dagger\big(\mathcal P_R(\varphi_2(\rho_{[t]}))\otimes I_{F_T}\big)\tilde{\mathbf S}_{0,m}\big\|_{\mathrm{op}} \;\le\; \frac{1}{d_a}\!\left(\Lambda + 25\,\frac{\sqrt{|R|}}{d}\right). \tag{6.1}$$

*Proof.* For any $k \le t$, 1-slot Woodbury gives $\varphi_2(\rho_{[t]}) = \varphi_2(\rho_{-k}) + Y_k$ where $Y_k := 2 R_{-k}\Pi_k M R_{-k}$ and $M := (I + \bar r_{-k})^{-1} \preceq I$ commutes with $\Pi_k$ (since $\bar r_{-k} := \frac{1}{d}\operatorname{Tr}_{A_O}[R_{-k}]$ acts on $B_{-k}$). Using $R_{-k}^2 \preceq \frac{1}{4} I$ (keeping the exact factor $c^2 = 4$), we have $Y_k^2 \preceq 4\cdot\frac{1}{4} R_{-k}\Pi_k M^2 \Pi_k R_{-k} \preceq R_{-k}\Pi_k R_{-k}$. Applying the exact partial-transpose identity $\frac{1}{d}\operatorname{Tr}_{A_O}[R_{-k}\Pi_k R_{-k}] = \frac{1}{d^2}(R_{-k}^{T_{A_O}})^2$ ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Corollary 1.1) together with **Corollary 1.1(1)** ($R_{-k}^{T_{A_O}} \preceq \frac{3}{4} I$) yields
$$v_{\max}^{\mathrm{L}}(Y_k) \;\le\; \frac{9}{16 d^2}. \tag{6.2}$$
*(On the adversarial partition $\mu = (1^{d-1}, 0) \vdash d - 1$ at $t = d, c = 2$, $d^2 v_{\max}^{\mathrm{L}}(Y_k) = 0.209048$ at $d = 10$ and $\to \frac{1}{4}$ as $d \to \infty$, strictly below $\frac{9}{16} = 0.5625$.)* Applying (2.3) gives $\|\mathcal P_R(Y_k)\|_{\mathrm{op}} \le \sqrt{12|R|\cdot\frac{9}{16 d^2}} = \frac{3\sqrt{3}}{2}\frac{\sqrt{|R|}}{d}$, proving (1) because $\varphi_2(\rho_{-k})$ is trivial on $B_k$ and $\operatorname{Tr}_{A_O}(\mathcal P_R(\cdot)) = 0$.

For (2), fix $k \ne m$:
- **Case $k, m > t$:** Lemma 4.2(1) and (3.9) give $\le \frac{1}{d_a}\|\mathcal P_R(\varphi_2(\rho_{[t]}))^{T_{A_O}}\|_{\mathrm{op}} \le \frac{\Lambda}{d_a}$.
- **Case $k \le t < m$ (and symmetrically $m \le t < k$):** Write $\varphi_2(\rho_{[t]}) = \varphi_2(\rho_{-k}) + Y_k$. On $\varphi_2(\rho_{-k})$ (trivial on $B_k, B_m$), Lemma 4.2(1) gives $\le \frac{\Lambda}{d_a}$. On $Y_k$ (trivial on $B_m$), split $\tilde{\mathbf S}_{0,k} = \tilde{\mathbf S}_{0,k}^{(1)} - \tilde{\mathbf S}_{0,k}^{(2)}$: term $(2,2) = 0$; terms $(1,2)$ and $(2,1)$ contribute $\le \frac{2}{d_a}\|\mathcal P_R(Y_k)\|_{\mathrm{op}} \le \frac{3\sqrt{3}}{d_a}\frac{\sqrt{|R|}}{d}$; for $(1,1)$, write $\mathcal P_R(Y_k) = \sum_u q_u\otimes M_u$ and apply Cauchy–Schwarz over $(u, a)$ in $Z := \langle\Phi^+_{A_O B_{k,I}}|\mathcal P_R(Y_k)|\Phi^+_{A_O B_{m,I}}\rangle$ ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.2(3)) to obtain $\|Z\|_{\mathrm{op}} \le \frac{1}{d}\sqrt{\frac{12|R|}{d}}\sqrt{d\cdot\frac{9}{16 d^2}} = \frac{3\sqrt{3}}{2}\frac{\sqrt{|R|}}{d^2}$, which multiplied by $\frac{d}{d_a}$ gives $\frac{3\sqrt{3}}{2 d_a}\frac{\sqrt{|R|}}{d}$. Subtotal for $Y_k$: $\frac{9\sqrt{3}}{2 d_a}\frac{\sqrt{|R|}}{d}$.
- **Case $k, m \le t$ (so $t \ge 2$):** Apply 2-block Woodbury ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.2(3)):
  $$\varphi_2(\rho_{[t]}) \;=\; \varphi_2(\rho_{-km}) + Y_{00}^{\mathrm{main}} + Y_{11}^{\mathrm{main}} + \Delta Y_{00} + \Delta Y_{11} + Y_{01} + Y_{10},$$
  with off-diagonal block $X_{01} := \langle\Phi^+_k|R_{-km}|\Phi^+_m\rangle$ obeying $\|X_{01}\|_{\mathrm{op}} = \frac{1}{d}\|R_{-km}^{T_{A_O}}\|_{\mathrm{op}} \le \frac{3}{4 d}$ by Corollary 1.1(1).
  - $\varphi_2(\rho_{-km})$ (trivial on $B_k, B_m$): $\le \frac{\Lambda}{d_a}$.
  - $Y_{00}^{\mathrm{main}}$ (trivial on $B_m$) and $Y_{11}^{\mathrm{main}}$ (trivial on $B_k$): each $\le \frac{9\sqrt{3}}{2 d_a}\frac{\sqrt{|R|}}{d}$ (combined: $\frac{9\sqrt{3}}{d_a}\frac{\sqrt{|R|}}{d}$).
  - $\Delta Y_{00}, \Delta Y_{11}$ ($\|\Delta M_{00}\|_{\mathrm{op}} \le \|X_{01}\|_{\mathrm{op}}^2 \le \frac{9}{16 d^2}$): $v_{\max}^{\mathrm{L}}(\Delta Y_{00}) \le (\frac{9}{16 d^2})^2\cdot\frac{9}{16 d^2}$, so $\|\mathcal P_R(\Delta Y_{00})\|_{\mathrm{op}} \le \frac{27\sqrt{3}}{32}\frac{\sqrt{|R|}}{d^3}$; summing $\Delta Y_{00} + \Delta Y_{11}$ and multiplying by $\frac{d + 2}{d_a}$ (from $(1,1)$ prefactor $\frac{d}{d_a}$ plus $(1,2),(2,1)$ prefactor $\frac{2}{d_a}$) gives $\frac{27\sqrt{3}}{16}\frac{d+2}{d^2}\frac{\sqrt{|R|}}{d\,d_a}$.
  - $Y_{01}, Y_{10}$ ($\|M_{01}\|_{\mathrm{op}} \le \|X_{01}\|_{\mathrm{op}} \le \frac{3}{4 d}$): $v_{\max}^{\mathrm{L}}(Y_{01}) \le (\frac{3}{4 d})^2\cdot\frac{9}{16 d^2}$, so $\|\mathcal P_R(Y_{01})\|_{\mathrm{op}} \le \frac{9\sqrt{3}}{8}\frac{\sqrt{|R|}}{d^2}$; summing $Y_{01} + Y_{10}$ and multiplying by $\frac{d + 2}{d_a}$ gives $\frac{9\sqrt{3}}{4}\frac{d+2}{d}\frac{\sqrt{|R|}}{d\,d_a}$.

  For every $d \ge 3$, the total non-$\Lambda$ coefficient is strictly decreasing in $d$ and bounded by its $d = 3$ value:
  $$9\sqrt{3} + \frac{27\sqrt{3}}{16}\cdot\frac{d+2}{d^2} + \frac{9\sqrt{3}}{4}\cdot\frac{d+2}{d} \;\le\; 9\sqrt{3} + \frac{15\sqrt{3}}{16} + \frac{15\sqrt{3}}{4} \;=\; \frac{219\sqrt{3}}{16} \;=\; 23.7074454\ldots \;\le\; 23.7075 \;\le\; 23.71 \;<\; 25.$$
  *(Remark: the hypothesis $d \ge 3$ — already required by Lemmas 2.2 and 3.1 — is tight for this analytic sum, since at $d = 2$ it evaluates to $26.3055216\ldots > 26.3055 > 26.30 > 25$.)* $\square$

<a id="lemma-6-2"></a>
#### Lemma 6.2 (Tightened $\mathrm{good}_1$ & Subset-$T$ Bayes Swap for All $\theta \in [\frac{1}{2}, \frac{3}{5}]$) — **ASB-64** [`PROVED`]

*Set $r := \lfloor c_0 d^2\rfloor$, $K := \lfloor c_K d^{1+\theta}\rfloor$ ($K \ge 4$, $c_K \le c_0/64$), $C_R = C_\Phi' := 20{,}000$, and $m_{\max} = \Phi_{\max} := C_R K^2/r$. Tighten [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (5.1) to*
$$\mathrm{good}_1 \;:=\; \left\{\mathbf s \in \{0, \dots, r\}^N : 1 \le K_{\mathrm{nz}}(\mathbf s) \le 8K,\;\; \max_{\ell \in R} n_\ell \le \frac{d}{4},\;\; \Phi(\mathbf s) \le \Phi_{\max},\;\; |R(\mathbf s)| \le m_{\max}\right\}. \tag{6.3}$$
*For any $k \in \{1,\, \lfloor d^{(1-\theta)/2}\rfloor\}$ and $m_T := \lfloor r/k^2\rfloor$ (assuming $m_T \ge \max(16K, \frac{r}{2k^2})$), any $N \ge 4K$, $y_0 := \frac{K}{rN}$, and a uniform random subset $T \subseteq [r]$ of size $m_T$ defining $y_j^{(T)} = k y_0$ ($j \in T$) and $y_j^{(T)} = y_0$ ($j \notin T$), $\lambda_j^{(T)} := N y_j^{(T)}$, and $\bar p(\mathbf s) := \mathbb E_T[p_{\vec y^{(T)}}(\mathbf s)]$:*
1. $t_{\mathrm{tot}} := \sum_{j=1}^r y_j^{(T)} \in [\frac{K}{N}, \frac{2K}{N}]$ is independent of $T$, $\max_j \lambda_j^{(T)} = \frac{kK}{r} \le \frac{c_K}{c_0} d^{(\theta-1)/2} \le \frac{1}{4}$ (valid for all $\theta \in [0, 1]$), and $\sum_{j=1}^r (\lambda_j^{(T)})^2 \le \frac{2K^2}{r}$.
2. $\mathbb P(\ell \in T \mid \mathbf s) \ge \frac{1}{5}$ for every $\mathbf s$ with $K_{\mathrm{nz}}(\mathbf s) \le 8K$ and every $\ell \in R(\mathbf s)$ ($n_\ell \ge 2$), giving $H_R := \mathbb E_{\bar p}[\mathbf 1_{\mathrm{good}_1}\sum_{\ell\in R}\mathbb E_{U,\vec V}\langle\psi_{\mathring V_\ell}|\rho_{\mathbf s}|\psi_{\mathring V_\ell}\rangle] \le \frac{25 K}{2 k N} + \frac{25}{4}\varepsilon$.
3. **Bad-string tail (zero $K\varepsilon$ loss):** $\mathbb E_{\bar p}[\mathbf 1_{\mathbf s \notin \mathrm{good}_1}\mathbb E_{U,\vec V}[\operatorname{Tr}((I - |\psi_A\rangle\langle\psi_A|)\rho_{\mathbf s})]] \le \frac{K}{20 N} + 2\varepsilon$.

*Proof.* Parts (1)–(2) follow verbatim from [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.3(1)–(3), which use only $m_T \ge 16 K$ and $kK/r \le \frac{1}{4}$. For part (3), fix $T$ and apply univariate Bernstein to the properly renormalized single-index channel
$$B_\ell^{(T)}(z) \;:=\; (1 - z)\,\bar B_{-\ell}^{(T)} + z\,\mathrm{Ad}_{V_\ell}, \qquad \bar B_{-\ell}^{(T)} \;:=\; \big(1 - y_\ell^{(T)}\big)^{-1}\!\left((1 - t_{\mathrm{tot}})\,\mathrm{id}_d + \sum_{j \ne \ell} y_j^{(T)}\mathrm{Ad}_{V_j}\right)$$
for $z \in [0, 1]$ *(fixing the harmless `(1 - t_{-\ell})^{-1}` typo in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) L562 so $\bar B_{-\ell}^{(T)}$ is strictly trace-preserving and $B_\ell^{(T)}(y_\ell^{(T)}) = B_{\vec y^{(T)}}$ identically)*. At $z = m/N$ with $m \ge 2$ and $\lambda_\ell^{(T)} = N y_\ell^{(T)} \le \frac{1}{4}$, we have $z > y_\ell^{(T)}$ so $\frac{1-z}{1-y_\ell^{(T)}} < 1$; thus the non-identity weight of $B_\ell^{(T)}(z)$ is at most $z + (t_{\mathrm{tot}} - y_\ell^{(T)}) \le z + \frac{2K}{N}$, giving $g_\ell^{(T)}(z) := \mathbb E[\operatorname{Tr}((I - |\psi_A\rangle\langle\psi_A|)\rho(B_\ell^{(T)}(z)))] \le z + \frac{2K}{N} + \varepsilon$. Hence $\beta_{\ell, m} \le 3\sqrt{m}(\frac{m + 2K}{N} + \varepsilon) \le 6 m^{3/2}(\frac{K}{N} + \varepsilon)$ ($m \ge 2$). Applying Markov to $\mathbf 1[\Phi(\mathbf s) > \Phi_{\max}] \le \frac{1}{\Phi_{\max}}\sum_{\ell=1}^r 2 n_\ell\ln(4 n_\ell)\mathbf 1[n_\ell \ge 2]$ and canceling $\sum_{\ell=1}^r (\lambda_\ell^{(T)})^2 \le \frac{2 K^2}{r}$ against $\Phi_{\max} = C_\Phi' K^2/r$ yields $\le \frac{4 C_\Phi}{C_\Phi'}(\frac{K}{N} + \varepsilon) \le \frac{1}{100}(\frac{K}{N} + \varepsilon)$, where (factoring the leading $2$ of $2 m\ln(4m)$ into $2\cdot 2 = 4$) $C_\Phi := \sum_{m\ge 2}\frac{0.25^{m-2}}{m!}\,6 m^{3/2}\cdot m\ln(4m) = 46.50003454\ldots \le 46.5001 < 50$ and $\frac{4 C_\Phi}{20{,}000} \le 0.00931 < 0.01$. Similarly $\mathbf 1[|R(\mathbf s)| > m_{\max}]$ contributes $\le \frac{2 C_3}{C_R}(\frac{K}{N} + \varepsilon) \le \frac{1}{100}(\frac{K}{N} + \varepsilon)$, where $C_3 := \sum_{m\ge 2}\frac{0.25^{m-2}}{m!}\,6 m^{3/2} = 9.91855491\ldots \le 9.9186 < 15$ and $\frac{2 C_3}{20{,}000} \le 0.0010 < 0.01$. The remaining pieces $\mathbf s = \mathbf 0$ ($\le \varepsilon$), $K_{\mathrm{nz}} > 8K$ (using $K \ge 4$: tail $\le 6.11\times 10^{-5} < 10^{-3}$), and $\max_\ell n_\ell > d/4$ follow [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.3(4) verbatim. $\square$

### 6.2 Theorem 3 & Corollary 3.1 (`subset-T`, Cap-Free $\delta^2 d^{7/4}/\sqrt{\varepsilon}$) — **ASB-64**

<a id="theorem-3"></a>
#### Theorem 3 (Single-Oracle $\mathrm{QC\text{-}CC}(1, N)$ via Subset-$T$, No `C5a`) — **ASB-64** [`PROVED`]

*There exist universal constants $c_*, \varepsilon_0 > 0$ such that for all integers $d \ge 2$, all $\varepsilon \in (0, \varepsilon_0]$, and every $\theta \in [\frac{1}{2}, \frac{3}{5}]$, any dynamic-order adaptive $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ achieving single-probe full-control half-trace-distance error $\le \varepsilon$ on $\mathcal S_d[A, B]$ satisfies (**100% log-free, cutoff-free, and Bisio-free**):*
$$N \;\ge\; c_*\,\min\!\left(\frac{d^{2 - \theta}}{\varepsilon},\;\; \frac{d^{(3 + \theta)/2}}{\sqrt{\varepsilon}}\right). \tag{6.4}$$
*In particular:*
- *At $\theta = \frac{1}{2}$:* $N \ge c_*\min\!\big(\frac{d^{3/2}}{\varepsilon},\; \frac{d^{7/4}}{\sqrt{\varepsilon}}\big)$ *(sharpening [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md)'s $d/\varepsilon \to d^{3/2}/\varepsilon$)*.
- *At $\theta = \frac{3}{5}$:* $N \ge c_*\min\!\big(\frac{d^{7/5}}{\varepsilon},\; \frac{d^{9/5}}{\sqrt{\varepsilon}}\big)$ *(the $d^{9/5}/\sqrt{\varepsilon}$ regime now turns on at $\varepsilon \le d^{-4/5}$, $4.5\times$ sharper in exponent than [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md)'s $d^{-18/5}$)*.
- *Interpolation on $\varepsilon = d^{-a} \in [d^{-4/5}, d^{-1/2}]$ ($\theta = \frac{1+a}{3} \in [\frac{1}{2}, \frac{3}{5}]$):* $N \ge c_*\, d^{5/3}\varepsilon^{-2/3}$.

<a id="corollary-3-1"></a>
#### Corollary 3.1 (Cap-Free All-$\varepsilon$, 100% Log-Free & Bisio-Free Lower Bound) — **ASB-64** [`PROVED`]

*There exists a universal constant $c'_* > 0$ such that for **every** integer $d \ge 2$ and **every** $\varepsilon \in (0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), any $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ achieving single-probe full-control error $\le \varepsilon$ on $\mathcal S_d[A, B]$ obeys*
$$N \;\ge\; c'_*\,\delta^2\,\frac{d^{7/4}}{\sqrt{\varepsilon}}. \tag{6.5}$$

### 6.3 Theorem 4 & Corollary 4.1 (Uniform Bernstein up to $\theta = \frac{2}{3}$, $d^{11/6}/\sqrt{\varepsilon}$) — **ASB-65**

<a id="theorem-4"></a>
#### Theorem 4 (Single-Oracle $\mathrm{QC\text{-}CC}(1, N)$ via Uniform Bernstein, No `C5a`) — **ASB-65** [`PROVED`]

*There exist universal constants $c_*, \varepsilon_0 > 0$ such that for all integers $d \ge 2$, all $\varepsilon \in (0, \varepsilon_0]$, and every $\theta \in [\frac{1}{2}, \frac{2}{3}]$, any $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ achieving single-probe full-control half-trace-distance error $\le \varepsilon$ on $\mathcal S_d[A, B]$ satisfies (**100% log-free, cutoff-free, and Bisio-free**):*
$$N \;\ge\; c_*\,\min\!\left(\frac{d^{2 - 3\theta}}{\varepsilon},\;\; \frac{d^{(3 + \theta)/2}}{\sqrt{\varepsilon}}\right). \tag{6.6}$$
*In particular, at $\theta = \frac{2}{3}$,*
$$N \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; \frac{d^{11/6}}{\sqrt{\varepsilon}}\right) \qquad \big(\text{turning on at } \varepsilon \le d^{-11/3}\big), \tag{6.7}$$
*and setting $\theta = \frac{1+a}{7} \in [\frac{3}{5}, \frac{2}{3}]$ on $\varepsilon = d^{-a} \in [d^{-11/3}, d^{-16/5}]$ yields $N \ge c_*\, d^{11/7}\varepsilon^{-4/7}$.*

<a id="corollary-4-1"></a>
#### Corollary 4.1 (Weak Sequential Random Stinespring Dilation — Yoshida et al., `arXiv:2512.21260v2`, Fig. 8) — **ASB-65** [`PROVED`]

*Simulating two weak sequential forward calls to a shared random Stinespring dilation of a $d$-dimensional channel $B$ (with 1-bit classical $Z_C$ feed-forward) in 2-slot adaptive comb half-diamond distance $\le \varepsilon$ requires $N$ oracle calls to $B$ obeying **every** lower bound of Theorems 3–4, Corollary 3.1, and the phase diagram of §1.3 — in particular $N \ge c_*\min(\frac{1}{\varepsilon}, \frac{d^{11/6}}{\sqrt{\varepsilon}})$ for $\varepsilon \in (0, \varepsilon_0]$ and cap-free $N \ge c'_*\delta^2 d^{7/4}/\sqrt{\varepsilon}$ for all $d \ge 2$ and all $\varepsilon \in (0, \frac{1}{2})$.*

### 6.4 Unified Self-Contained Proof of Theorems 3–4 and Corollaries 3.1 & 4.1

*Non-circular quantifier order:*
1. Fix $\eta := \frac{1}{4}$ to obtain universal $c_0 := c_0(\frac{1}{4}) \in (0, 1)$, $c_2 := c_2(\frac{1}{4}) > 0$, and $d_{\mathrm{Lem2.2}} \ge 3$ from Lemma 2.2.
2. Fix $C_R = C_\Phi' := 20{,}000$, $c_M := \frac{1}{24}$, and $C_1 := 52$ (Lemma 3.1).
3. Fix a single small universal $c_K \in (0, \min(10^{-4}, c_0/64))$ independent of $\theta$ and $d$, satisfying the finite list of inequalities below (note the constant $C_M$ in Step 3 is independent of $c_K$).
4. Fix a single large universal $d_0 \ge \max(40, d_{\mathrm{Lem2.2}})$ independent of $\theta$, ensuring $K = \lfloor c_K d^{1+\theta}\rfloor \ge 4$, $r = \lfloor c_0 d^2\rfloor \ge \frac{1}{2} c_0 d^2$, $m_T \ge \max(16K, \frac{r}{2k^2})$, and killing all uniformly negative non-critical $d$-powers ($\le d_0^{-1/10}$).
5. This yields a universal large-$d$ constant $c_*^{(0)} > 0$ (uniform in $\theta$). Raise $d_0$ once so $d_0^{1/2} \ge 8 c_K / c_*^{(0)}$ (used in Step 5 for dummy-call padding removal at $\theta > \frac{1}{2}$).
6. Finally shrink $c_* \le c_*^{(0)}$ to cover bounded $2 \le d < d_0$.

**Step 1 (Padding & ensemble setup for $d \ge d_0$).** Pad $\mathcal Q$ with unused dummy calls to $N' := \max(N, \lceil 4K\rceil)$ (preserving error $\le \varepsilon$). Apply Lemma 6.2 with $k := \lfloor d^{(1-\theta)/2}\rfloor$ for **Theorem 3** (`subset-T`, $\theta \in [\frac{1}{2}, \frac{3}{5}]$), or $k := 1$ (uniform weights $y_0 = \frac{K}{rN'}$) for **Theorem 4** (`bernstein`, $\theta \in (\frac{1}{2}, \frac{2}{3}]$; the left endpoint $\theta = \frac{1}{2}$ of Theorem 4 is immediate from Theorem 3 at $\theta = \frac{1}{2}$ since $d^{1/2} < d^{3/2}$). For each call-index string $\mathbf s \in \{0, \dots, r\}^{N'}$, define
$$\delta_{\mathbf s} \;:=\; \mathbb E_{U,\vec V}\!\big[\operatorname{Tr}\!\big((I - P_{[r]})\,\rho_{\mathbf s}\big)\big],$$
where $P_{[r]}$ is the orthogonal projector onto $\operatorname{span}\{|\psi_A\rangle, |\psi_{\mathring V_1}\rangle, \dots, |\psi_{\mathring V_r}\rangle\}$ (matching [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) §5.1). Since every ideal switch state $\rho_{\mathrm{sw}}(U, B_{\vec y^{(T)}})$ lies strictly in $\operatorname{ran}(P_{[r]})$, we have $\mathbb E_{\bar p}[\delta_{\mathbf s}] \le \varepsilon$ directly. Conditioning on the queried set $S = S(\mathbf s) = S_1 \sqcup R$ and letting $\mathcal H_S$ be the unqueried-complement separation event of [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.1(3) (satisfying $\mathbf 1_{\mathcal H_S}(I - P_S) \preceq 2\,\mathbb E_{V_{S_0}}[I - P_{[r]} \mid V_S]$ and $\mathbb P_{V_{S_1}}(\mathcal H_S^c \mid V_R) \le 4 e^{-c_2 d^2/2}$ on $V_R \in \mathcal G_R$), we obtain $\mathbb E_{V_R}[\mathbf 1_{\mathcal G_R}\operatorname{Tr}(\hat W_{\mathbf s,\perp\perp}(V_R))] \le 8\delta_{\mathbf s}$.

**Step 2 (Good-$V_R$ event $\widetilde{\mathcal G}_R := \mathcal G_R \cap \mathcal E_{\mathrm{BT}}(V_R)$ & global signal / $W_R$ bounds).** Choose $c_K$ small enough that $\frac{C_\Phi' c_K^2}{c_0} \le \frac{c_2}{8}$ and $4 c_K\ln 3 \le \frac{c_2}{16}$. By the single-POVM test $I - |\psi_A\rangle\langle\psi_A|$,
$$g \;:=\; \mathbb E_{\bar p}\mathbb E_{U,\vec V}\!\big[\operatorname{Tr}\!\big((I - |\psi_A\rangle\langle\psi_A|)\,\rho_{\mathbf s}\big)\big] \;\ge\; \big(1 - d^{-2}\big)\frac{K}{N'} - \varepsilon.$$
Decompose $\mathbf 1 = \mathbf 1_{\mathrm{good}_1^c} + \mathbf 1_{\mathrm{good}_1}\big(\mathbf 1_{\mathcal G_R^c} + \mathbf 1_{\mathcal E_{\mathrm{BT}}^c} + \mathbf 1_{\widetilde{\mathcal G}_R}(\mathbf 1_{\mathcal E_S^c \cup \mathcal H_S^c} + \mathbf 1_{\mathcal E_S \cap \mathcal H_S})\big)$ (bounding $\mathbf 1_{\mathcal E_S^c \cup \mathcal H_S^c} \le \mathbf 1_{\mathcal E_S^c} + \mathbf 1_{\mathcal H_S^c}$):
- $\mathrm{good}_1^c$: $\le \frac{K}{20 N'} + 2\varepsilon$ (Lemma 6.2(3));
- $\mathcal G_R^c$: $\le \sqrt{12}\, e^{-c_2 d^2/4 + \Phi_{\max}/2 + 4 c_K d^{1+\theta}\ln 3}\, g \le \frac{1}{100} g$ (Lemma 2.1(3) on $V_S$);
- $\mathcal E_{\mathrm{BT}}^c$: $\le \sqrt{2}\, e^{-50 d}\, g \le \frac{1}{100} g$ (**Lemma 3.1(3)** on $V_R$ alone — **zero $3^{K_1/2}$!**);
- $\mathcal E_S^c$ given $V_R \in \widetilde{\mathcal G}_R$: $\le 2 e^{-c_2 d^2/4 + 4 c_K d^{1+\theta}\ln 3}\, g \le \frac{1}{100} g$ ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.1(3));
- $\mathcal H_S^c$ given $V_R \in \widetilde{\mathcal G}_R$: $\le 2 e^{-c_2 d^2/4 + 4 c_K d^{1+\theta}\ln 3}\, g \le \frac{1}{100} g$ (Lemma 2.1(3) on $V_{S_1}$).

Put $E_1 := \mathbb E_{\bar p}[\mathbf 1_{\mathrm{good}_1}\mathbb E_{V_R}[\mathbf 1_{\widetilde{\mathcal G}_R} E_1(\mathbf s, V_R)]]$ and $W_R := \mathbb E_{\bar p}[\mathbf 1_{\mathrm{good}_1}\mathbb E_{V_R}[\mathbf 1_{\widetilde{\mathcal G}_R} W_R(\mathbf s, V_R)]]$. Because $\mathbf 1_{\widetilde{\mathcal G}_R} \le \mathbf 1_{\mathcal G_R}$, [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (5.4) yields $W_R \le W_R^{(E)} + W_R^{(\varepsilon)}$ with $W_R^{(E)} = \alpha_E \frac{K}{N'} + \beta_E E_1$, where:
- **Theorem 3 (`subset-T`):** via Lemma 6.2(2) ($8 H_R \le \frac{100 K}{k N'} + 50\varepsilon$),
  $$\alpha_E := \frac{100}{k}, \qquad \beta_E := \frac{48 m_{\max} + 112 K}{d_a}, \qquad W_R^{(\varepsilon)} := 98\,\varepsilon.$$
- **Theorem 4 (`bernstein`):** applying univariate Bernstein on uniform $y_0 = \frac{K}{rN'}$ (since $\mathbb E_{V_j}[|\langle\psi_{\mathring V_\ell}|\psi_{\mathring V_j}\rangle|^2] \le d^{-2}$ gives $\frac{2K}{d^2 N'} \le \frac{1}{N'}$ and $3\sqrt{m}(\frac{m+1}{N'} + \varepsilon) \le 3 m^{3/2}(\frac{2}{N'} + \varepsilon)$ for $m \ge 2$, with $\sum_{m\ge 2}\frac{0.25^{m-2}}{m!}\,3 m^{3/2} = 4.959277\ldots \le 4.9593 < 5$), summing over $r$ indices, and multiplying by $8$:
  $$\alpha_E := \frac{80 K}{r}, \qquad \beta_E := \frac{48 m_{\max} + 112 K}{d_a}, \qquad W_R^{(\varepsilon)} := \left(\frac{40 K^2}{r} + 48\right)\varepsilon.$$

Notice $m_{\max} \le \frac{2 C_R c_K^2}{c_0} d^{2\theta} \le K$ for small $c_K$ and $\theta \le 1$, and $W_R^{(\varepsilon)} \ge 48\varepsilon$ in both theorems. On $\mathcal E_S \cap \mathcal H_S$, split $I - |\psi_A\rangle\langle\psi_A| = (P_S - |\psi_A\rangle\langle\psi_A|) + (I - P_S)$. By [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (5.3), the first term contributes $\le 5 W_R + 4 E_1 + 3\cdot 8\varepsilon = 5 W_R + 4 E_1 + 24\varepsilon$, while $\mathbf 1_{\mathcal H_S}(I - P_S) \preceq 2\,\mathbb E_{V_{S_0}}[I - P_{[r]} \mid V_S]$ contributes $\le 2\varepsilon$, totaling $24\varepsilon + 2\varepsilon = \mathbf{26\varepsilon}$. Combining all four $\frac{1}{100} g$ tail slices gives
$$\left(1 - \frac{4}{100}\right) g - \frac{K}{20 N'} - 2\varepsilon \;\le\; 5 W_R + 4 E_1 + 26\varepsilon.$$
For $d \ge 40$, $0.96(1 - d^{-2}) - 0.05 \ge 0.9094$. Choosing $c_K$ small and $d_0$ large so $5\alpha_E \le 0.05$ and $5\beta_E \le 0.05$, we obtain $4.05\, E_1 \ge 0.85\,\frac{K}{N'} - 5 W_R^{(\varepsilon)} - 28.96\,\varepsilon$ (since $2 + 26 + 0.96 = 28.96 \le 29$). Dividing by $4.05$ and using $W_R^{(\varepsilon)} \ge 48\varepsilon$:
- $\frac{0.85}{4.05} = 0.2098765\ldots \ge \mathbf{0.2098} > 0.10$ (strict `floor4`);
- $\frac{5 + 29/48}{4.05} = 1.3837448\ldots \le \mathbf{1.384} \ll 10 =: C_E$ (strict `ceil3`).

Therefore, with massive slack,
$$E_1 \;\ge\; \frac{K}{10 N'} - C_E\, W_R^{(\varepsilon)}, \qquad\text{i.e.,}\qquad \frac{K}{N'} \;\le\; 10 E_1 + 10 C_E\, W_R^{(\varepsilon)} \qquad (C_E := 10). \tag{6.8}$$
In particular, substituting (6.8) into $W_R^{(E)}$ immediately yields (with **no** division by $E_1$!):
$$W_R^{(E)} \;=\; \alpha_E\frac{K}{N'} + \beta_E E_1 \;\le\; (10\alpha_E + \beta_E)\, E_1 + 10\alpha_E C_E\, W_R^{(\varepsilon)}. \tag{6.9}$$

**Step 3 (Undamped causal witness evaluation — NO `C5a`!).** For each $\mathbf s \in \mathrm{good}_1$ and $V_R \in \widetilde{\mathcal G}_R$: if $K_1 = 0$, set $M^{(0)} := 0$ (all signal and error terms vanish trivially, giving $0 \ge 0 - (\text{nonneg.})$). If $K_1 \ge 1$, then $K_1 \le 8K$ and $m_R = 2|R| \le 2 m_{\max}$, with $K_1 + m_R \le 2\times 10^{-3} d^2$ for small $c_K$ (so Proposition 5.1 gives $\|E^{\mathrm{und}}\|_{\star\to\star} \le 0.4185 < \frac{1}{2}$). On each branch $t \in \{0, \dots, K_1\}$, define $M^{(t)} := \frac{1}{2} M_A^{(t)} + M_B^{(t)}$ with $H_{\mathrm{raw}}^{(t)} := \varphi_2(\rho_{[t]})$ ($H_B^{(0)} := 0$ at $t = 0$) and $H_B^{(t)} := \mathcal Q_R(\varphi_2(\rho_{[t]})) - H_{\mathrm{corr}}^{\mathrm{und}}(T^*)$ (**Proposition 5.1**). By exact dynamic-order causality, $\sum_{t=0}^{K_1}\operatorname{Tr}[M^{(t)}\hat W_{\mathbf s}^{(t)}(V_R)] = 0$.

- **RHS & fixed-point norm (zero $m_R$-dependence):** By the Pythagorean inequality $v_{\max}(\mathcal Q_R(\varphi_2)) \le v_{\max}(\varphi_2) \le \frac{t}{2 d^2}$ ([`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) Theorem C) and [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 4.1(1)–(2):
  $$\|b\|_\star \;\le\; \sqrt{\!\left(1 + \frac{t - 1}{d_a}\right)\frac{t}{2 d^2}} + \sqrt{(K_1 - t)\frac{t}{2 d^2 d_a}} \;\le\; \frac{2\sqrt{K_1}}{d}, \qquad \|T^*\|_\star \;\le\; 2\|b\|_\star \;\le\; \frac{4\sqrt{K_1}}{d} \;\le\; 12\sqrt{c_K}\, d^{(\theta - 1)/2}.$$
- **Global operator norm & $A_O$-variance:** Using $\|M_A^{(t)}\|_{\mathrm{op}} \le 3$ ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) §4.1), Lemma 3.1(2) (eq. (3.9)), and Proposition 5.1(3) (eq. (5.4)):
  $$\|M^{(t)}\|_{\mathrm{op}} \;\le\; M_{\max} \;:=\; \frac{3}{2} + 2\!\left(2 + \Lambda + 10\sqrt{1 + \frac{12 m_{\max} + 8 d K}{d_a}}\cdot\frac{4\sqrt{8K}}{d}\right) \;\le\; C_M\!\left(\frac{c_K}{\sqrt{c_0}}\, d^{\theta - 1/2} + 1\right)$$
  (with universal $C_M > 0$ independent of $c_K, c_0, \theta, d$), and
  $$\sqrt{v_{\max}\!\big(H_B^{(t)}\big)} \;\le\; \sqrt{v_{\max}(\varphi_2)} + 5\|T^*\|_\star \;\le\; 21\,\frac{\sqrt{K_1}}{d} \;\le\; 60\sqrt{c_K}\, d^{(\theta - 1)/2}.$$
- **Exact zero blocks:** $V_A \times V_A = 0$, $V_A \times V_{A,R} = 0$ (by $\mathcal Q_R$), and $V_A \times V_{S_1} = 0$ (by `C5b` fixed point).
- **$V_{S_1} \times V_{S_1}$ block:**
  - *Main signal:* $\frac{1}{2} M_A^{(t)}$ yields $\ge \frac{1}{4}(1 - \frac{K_1}{d_a})^2 E_{1, >t} - O(c_K d^{\theta - 1} + d^{-2}) E_1$ ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) §4.1). For $k = m \le t$, $\varphi_2(\rho_{[t]})$ gives $\ge \frac{1}{6}\frac{d^2 - 2}{d^2 - 1} E_{1, \le t}$ ([`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) Theorem C; in fact 1-slot Woodbury gives $\ge \frac{d^2 - 6}{3(d^2 - 1)} E_{1, \le t}$ for $d \ge 4$).
  - *$-\mathcal P_{A_O}(\varphi_2)$ (diag & off-diag combined):* Since $\varphi_2(\rho_{[t]}) \preceq \frac{1}{2}\rho_{[t]}$, $0 \preceq \frac{1}{d}\operatorname{Tr}_{A_O}[\varphi_2] \preceq \frac{t}{2 d^2} I$, hence $|\langle w_S|(\mathcal P_{A_O}(\varphi_2)\otimes I_{F_T})|w_S\rangle| \le \frac{t}{2 d^2}\|w_S\|_2^2 \le 5 c_K d^{\theta - 1} E_1$.
  - *$\varphi_2(\rho_{[t]}) = I - 2 R_t(2)$ off-diagonal ($k \ne m$):* By [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 4.1(4) with $R^{T_{A_O}} \preceq \frac{3}{4} I$, each off-diagonal block has norm $\le \frac{1}{d_a} + \frac{4.5}{d_a} = \frac{5.5}{d_a}$; multiplying by $K_1 - 1$ gives $\le 45 c_K d^{\theta - 1} E_1$.
  - *$\mathcal P_R(\varphi_2)$ diag & off-diag (**Lemma 6.1**, $d \ge 40 \ge 3$):* $\le \big(3\frac{\sqrt{m_{\max}}}{d} + \frac{K_1}{d_a}(\Lambda + 25\frac{\sqrt{m_{\max}}}{d})\big) E_1 = O\big(\frac{c_K^2}{\sqrt{c_0}} d^{2\theta - 3/2} + c_K d^{\theta - 1}\big) E_1$.
  - *$H_{\mathrm{corr}}^{\mathrm{und}}(T^*)$ (**Proposition 5.1(3) / Lemma 4.2(2)**):*
    $$\le\; 10\!\left(\sqrt{\frac{K_1}{d_a} + \frac{d K_1^2}{d_a^2}} + \frac{\sqrt{24}\, m_{\max}}{d_a}\right)\!\|T^*\|_\star\, E_1 \;=\; O\!\left(c_K^{3/2} d^{(3\theta - 2)/2} + c_K d^{\theta - 1} + \frac{c_K^{5/2}}{c_0} d^{(5\theta - 5)/2}\right) E_1.$$
- **$V_{A,R} \times V_{A,R}$:** $\le \frac{5}{3} M_{\max} W_R \le \frac{5}{3} M_{\max}\big(W_R^{(E)} + W_R^{(\varepsilon)}\big)$.
- **$V_{A,R} \times V_{S_1}$ (direct Cauchy–Schwarz + Young):** On $\mathcal E_S$, $\|w_R\|_2\|w_S\|_2 \le \sqrt{\frac{5}{3}\cdot\frac{5}{4}}\sqrt{W_R E_1} < \frac{3}{2}\sqrt{W_R E_1}$. Substituting (6.9) into $W_R \le (10\alpha_E + \beta_E) E_1 + (1 + 10\alpha_E C_E) W_R^{(\varepsilon)}$ *before* applying Young's inequality ($\sqrt{a + b} \le \sqrt{a} + \sqrt{b}$):
  $$3 M_{\max}\sqrt{W_R E_1} \;\le\; \frac{1}{40} E_1 + 180 M_{\max}^2 (10\alpha_E + \beta_E)\, E_1 + 180 M_{\max}^2 (1 + 10\alpha_E C_E)\, W_R^{(\varepsilon)}.$$
  *(Exact constant: $3 M_{\max}\sqrt{X E_1} \le \frac{1}{80} E_1 + \frac{9}{4/80} M_{\max}^2 X = \frac{1}{80} E_1 + 180 M_{\max}^2 X$ on each of the two pieces.)*
- **$V_A \times V_\perp$:** Since $M_B^{(t)}$ carries $2|0\rangle\langle 0|_{P_C}$ acting on $|\Phi_2^+\rangle_{P_C F_C}$ and $\|2|0\rangle\langle 0||\Phi_2^+\rangle\|_2 = \sqrt{2}$, scalar Cauchy–Schwarz across $(t, \mathbf s, V_R)$ using $\sum_t \operatorname{Tr}[Z_A^{(t)}] \le 1$ and $\mathbb E[\mathbf 1_{\widetilde{\mathcal G}_R}\operatorname{Tr}(\hat W_{\perp\perp})] \le 8\varepsilon$ gives
  $$\le\; 2\,\sqrt{2\, v_{\max}\!\big(H_B^{(t)}\big)}\,\sqrt{8\varepsilon} \;=\; 8\,\sqrt{v_{\max}\!\big(H_B^{(t)}\big)\,\varepsilon} \;\le\; C_v\,\frac{\sqrt{K}}{d}\,\sqrt{\varepsilon}.$$
- **$V_{S_1}\times V_\perp,\; V_{A,R}\times V_\perp,\; V_\perp\times V_\perp$ (no division by $E_1$!):** Substituting (6.9) first and then applying Young's inequality ($2 M_{\max}\sqrt{W_R\cdot 8\varepsilon} \le 2 M_{\max}\sqrt{(10\alpha_E + \beta_E) E_1\cdot 8\varepsilon} + 2 M_{\max}\sqrt{(1 + 10\alpha_E C_E) W_R^{(\varepsilon)}\cdot 8\varepsilon}$, with $2 M_{\max}\sqrt{8(10\alpha_E+\beta_E)\varepsilon E_1} \le \frac{1}{80} E_1 + O(M_{\max}^2(10\alpha_E+\beta_E)\varepsilon)$) yields
  $$\le\; \frac{1}{40} E_1 + C' M_{\max}^2\varepsilon + C' M_{\max}^2(10\alpha_E + \beta_E)\varepsilon + C' M_{\max}\sqrt{(1 + 10\alpha_E C_E) W_R^{(\varepsilon)}\varepsilon} + 8 M_{\max}\varepsilon.$$
  Because $M_{\max}\sqrt{10\alpha_E + \beta_E} = O(1)$ (checked in Step 4) and $\sqrt{W_R^{(\varepsilon)}\varepsilon} \le W_R^{(\varepsilon)} + \varepsilon$, every term is subsumed by $O(M_{\max}^2 W_R^{(\varepsilon)})$.

**Step 4 (Exact rational exponent audit of all $E_1$-error & $\varepsilon$-error terms).** Every $E_1$-error term has $d$-exponent $\le 0$. Every **critical** term (reaching $d^0$ at the right endpoint $\theta = \frac{3}{5}$ for Theorem 3, or $\theta = \frac{2}{3}$ for Theorem 4) carries a **strictly positive power of $c_K$**, while every **non-critical** error term (i.e., not reaching $d^0$ at the right endpoint) has $d$-exponent **uniformly $\le -\frac{1}{10}$** on $[\frac{1}{2}, \frac{3}{5}]$ (Theorem 3) or **uniformly $\le -\frac{1}{6}$** on $[\frac{1}{2}, \frac{2}{3}]$ (Theorem 4):

| Regime & $\theta$ | Critical post-Young $d^0$ $E_1$-error terms | $(c_K, c_0)$ prefactor | Max non-critical $d$-exp | Worst $\varepsilon$-term (divided by $K$) |
| :--- | :--- | :---: | :---: | :--- |
| **Thm. 3**, $\theta = \frac{1}{2}$ | *(none — 0 critical $d^0$ terms)* | — | $-\frac{1}{4}$ *(pre-Young $-\frac{1}{8}$)* | $M_{\max}^2/K = d^{-3/2} \implies d^{3/2}/\varepsilon$ |
| **Thm. 3**, $\theta = \frac{3}{5}$ | $M_{\max}^2\cdot k^{-1}$ (from $\Lambda$ & $H_{\mathrm{corr}}$) | $c_K^2 c_0^{-1},\; c_K^2$ *(pre-Young $c_K c_0^{-1/2}, c_K$)* | $-\frac{1}{10}$ (`hcorr_vs_off`) | $M_{\max}^2/K = d^{2\theta-1}/d^{1+\theta} = d^{\theta-2} \implies d^{7/5}/\varepsilon$ |
| **Thm. 4**, $\theta = \frac{2}{3}$ | `hcorr_vs_off`; $M_{\max}^2\cdot(\frac{K}{r}, \frac{K}{d_a})$ ($\Lambda$ & $H_{\mathrm{corr}}$) | $c_K^{3/2}$; $c_K^3 c_0^{0, -1, -2}$ | $-\frac{1}{6}$ (`PR_phi2_off_Lam`) | $M_{\max}^2 K^2/(rK) = d^{3\theta-2} \implies 1/\varepsilon$ |

*(Check: in Theorem 3, $M_{\max}^2 / k \asymp d^{2\theta - 1} / d^{(1-\theta)/2} = d^{(5\theta - 3)/2} \le d^0$ for $\theta \le \frac{3}{5}$, and $M_{\max}^2\beta_E \asymp d^{3\theta - 2} \le d^{-1/5}$; in Theorem 4, `hcorr_vs_off` $\asymp d^{(3\theta - 2)/2} \le d^0$ and $M_{\max}^2(\frac{K}{r} + \beta_E) \asymp d^{3\theta - 2} \le d^0$ for $\theta \le \frac{2}{3}$. Thus $M_{\max}^2(10\alpha_E + \beta_E) \ll \frac{1}{180}\cdot\frac{1}{20}$ once $c_K$ is chosen sufficiently small after $c_0$, uniformly in $\theta$!)*

Choosing $c_K$ sufficiently small (after $c_0$) and then $d_0$ sufficiently large leaves
$$\frac{1}{20}\, E_1 \;\le\; C_v\,\frac{\sqrt{K}}{d}\,\sqrt{\varepsilon} + C_2\, K\, d^{\alpha_{\mathrm{cap}}}\,\varepsilon, \qquad \alpha_{\mathrm{cap}} := \begin{cases} \theta - 2 & (\text{Thm. 3}),\\ 3\theta - 2 & (\text{Thm. 4}). \end{cases}$$
Combining with (6.8) ($\frac{K}{N'} \le 10 E_1 + 10 C_E W_R^{(\varepsilon)}$, where $W_R^{(\varepsilon)} \le O(K d^{\alpha_{\mathrm{cap}}}\varepsilon)$) and dividing both sides by $K$ yields, for a universal constant $c_*^{(0)} > 0$ (uniform in $\theta$) and all $d \ge d_0$,
$$N' \;\ge\; c_*^{(0)}\,\min\!\left(\frac{d^{-\alpha_{\mathrm{cap}}}}{\varepsilon},\;\; \frac{d^{(3+\theta)/2}}{\sqrt{\varepsilon}}\right). \tag{6.10}$$

**Step 5 (Non-circular dummy-call padding removal $N' \to N$, 100% Bisio-free).** Put $\varepsilon_0 := \min\!\big(\frac{c_*^{(0)}}{8 c_K},\, \frac{(c_*^{(0)})^2}{64 c_K^2},\, \frac{1}{4}\big)$. Recall $d_0$ satisfies $d_0^{1/2} \ge 8 c_K / c_*^{(0)}$.
- **At $\theta = \frac{1}{2}$ (Theorem 3):** For every $\varepsilon \in (0, \varepsilon_0]$, both $c_*^{(0)} d^{3/2}/\varepsilon \ge 8 c_K d^{3/2} > \lceil 4K\rceil$ and $c_*^{(0)} d^{7/4}/\sqrt{\varepsilon} \ge 8 c_K d^{7/4} > \lceil 4K\rceil$, forcing **$N' = N$**. *(This also yields Theorem 4 at $\theta = \frac{1}{2}$ immediately.)*
- **At $\theta \in (\frac{1}{2}, \frac{3}{5}]$ (Theorem 3):** If $\varepsilon \le \frac{c_*^{(0)}}{8 c_K} d^{1 - 2\theta}$, then $c_*^{(0)} d^{2-\theta}/\varepsilon \ge 8 c_K d^{1+\theta} > \lceil 4K\rceil$; moreover, since $d^\theta > d_0^{1/2} \ge 8 c_K / c_*^{(0)}$, we have $\frac{c_*^{(0)}}{8 c_K} d^{1-2\theta} \le \big(\frac{c_*^{(0)}}{8 c_K}\big)^2 d^{1-\theta}$, so also $c_*^{(0)} d^{(3+\theta)/2}/\sqrt{\varepsilon} \ge 8 c_K d^{1+\theta} > \lceil 4K\rceil$, forcing $N' = N$. Otherwise $\varepsilon > \frac{c_*^{(0)}}{8 c_K} d^{1-2\theta} \ge d^{\frac{1}{2} - 2\theta}$, which implies $\frac{d^{2-\theta}}{\varepsilon} \le \min\!\big(\frac{d^{3/2}}{\varepsilon}, \frac{d^{7/4}}{\sqrt{\varepsilon}}\big)$ (check: $d^{2-\theta} \le d^{3/2}$ as $\theta \ge \frac{1}{2}$, and $\sqrt{\varepsilon} > d^{\frac{1}{4} - \theta} \implies d^{2-\theta}/\varepsilon < d^{7/4}/\sqrt{\varepsilon}$), so the already-proved $\theta = \frac{1}{2}$ bound yields (6.4).
- **At $\theta \in (\frac{1}{2}, \frac{2}{3}]$ (Theorem 4):** If $\varepsilon \le \frac{c_*^{(0)}}{8 c_K} d^{1 - 4\theta}$, then $c_*^{(0)} d^{2-3\theta}/\varepsilon \ge 8 c_K d^{1+\theta} > \lceil 4K\rceil$ and (since $d^{3\theta} > d^\theta > d_0^{1/2} \ge 8 c_K / c_*^{(0)}$) $c_*^{(0)} d^{(3+\theta)/2}/\sqrt{\varepsilon} \ge 8 c_K d^{1+\theta} > \lceil 4K\rceil$, forcing $N' = N$. Otherwise $\varepsilon > \frac{c_*^{(0)}}{8 c_K} d^{1-4\theta} \ge d^{\frac{1}{2} - 6\theta}$ (gap factor $d^{1/2 + 2\theta} > d_0^{1/2} \ge 8 c_K / c_*^{(0)}$), which gives $\frac{d^{2-3\theta}}{\varepsilon} \le \min\!\big(\frac{d^{3/2}}{\varepsilon}, \frac{d^{7/4}}{\sqrt{\varepsilon}}\big)$, so the $\theta = \frac{1}{2}$ bound yields (6.6).

**Step 6 (Bounded $2 \le d < d_0$, Corollary 3.1 stitching, and Corollary 4.1).** For $2 \le d < d_0$, setting $c_* := \min(c_*^{(0)},\, c_A d_0^{-11/6})$ reduces (6.4) and (6.6) directly to [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) Theorem A ($N \ge c_A\min(1/\varepsilon, d^{3/2}/\sqrt{\varepsilon})$, `ASB-27`). By the 1-call linearity in $A$ noted in §2, worst-case error $\le \varepsilon$ on pure unitary $A = \mathrm{Ad}_U$ implies error $\le \varepsilon$ on the 2-unitary pinched mixture used in [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) Theorem A for bounded odd $3 \le d < d_0$.

For **Corollary 3.1**, let $d \ge 2$, $\varepsilon \in (0, \frac{1}{2})$, and $\delta := \frac{1}{2} - \varepsilon$:
- If $\varepsilon \le \min(\varepsilon_0, d^{-1/2})$, then $d^{3/2}/\varepsilon \ge d^{7/4}/\sqrt{\varepsilon}$ and $4\delta^2 < 1$, so Theorem 3 ($\theta = \frac{1}{2}$) gives $N \ge c_* d^{7/4}/\sqrt{\varepsilon} \ge 4 c_*\delta^2 d^{7/4}/\sqrt{\varepsilon}$.
- If $\varepsilon \in (\min(\varepsilon_0, d^{-1/2}),\, \frac{1}{2})$, invoke Corollary 4b of [`14-depth2-exact-d2-and-log-free-unrestricted.md`](14-depth2-exact-d2-and-log-free-unrestricted.md) (`ASB-52`, $N \ge c_{1N}\delta^2 d^2$ with $c_{1N} = 10^{-9}$, 100% log-free and Bisio-free, on the **identical** single full-control probe $|\Phi_2^+\rangle_{P_C C}|\Phi_d^+\rangle_{P_T T}$ with zero factor-of-2 loss; recall $N \ge 1$ from §2). If $\varepsilon > d^{-1/2}$, then $d^2 > d^{7/4}/\sqrt{\varepsilon}$; if $\varepsilon \in (\varepsilon_0, d^{-1/2}]$, then $\sqrt{\varepsilon} > \sqrt{\varepsilon_0}$ and $d^{1/4} > 1$, so $d^2 > \sqrt{\varepsilon_0}\, d^{7/4}/\sqrt{\varepsilon}$.

Setting $c'_* := \min(4 c_*,\, c_{1N}\sqrt{\varepsilon_0}) > 0$ proves (6.5) for every $d \ge 2$ and every $\varepsilon \in (0, \frac{1}{2})$.

Finally, **Corollary 4.1** follows verbatim from [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) Corollary A.1 (cf. [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Corollary 3.1): inserting $A = \mathrm{Ad}_U$ (or the 2-unitary pinched mixture for bounded odd $3 \le d < d_0$) between two weak sequential forward calls to a shared random Stinespring dilation of $B_{\vec y}$, using a controlled SWAP test and 1-bit classical $Z_C$ feed-forward, yields a valid $\mathrm{QC\text{-}CC}(1, N)$ simulator of $\mathcal S_d[A, B_{\vec y}]$ whose full-control half-diamond (and hence single-probe half-trace-distance) error is $\le \varepsilon$ with zero factor lost. $\square$

---

<a id="7-either-unitary-compatibility"></a>
## 7. Hard-Family Unitarity & Either-Unitary Cross-Compatibility (**ASB-65**)

Inspecting the hard channel pairs $(A, B)$ used across this document:

- **$K$-oracle Theorem 2 ($R_{1,\mu}^{(1,K)}$):** **Both** $A = \mathrm{Ad}_U$ and $B_1 = \mathrm{Ad}_{V_1}, \dots, B_K = \mathrm{Ad}_{V_K}$ are pure unitaries (for $d = 2$ and all $d \ge d_0$, with bounded odd $3 \le d < d_0$ covered by pure unitary $A$ via 1-call linearity).
- **Single-oracle $\mathrm{QC\text{-}CC}(1, N)$ (Theorems 3–4 & Corollary 3.1):**
  - **$A$ is pure unitary** ($A = \mathrm{Ad}_U$, $U \in \mathrm{SU}(d)$) for **all** $d \ge 2$ (directly in the hard distribution for $d \ge d_0$, $d = 2$, even $4 \le d < d_0$, and `ASB-52` Cor. 4b, and via 1-call linearity for bounded odd $3 \le d < d_0$).
  - **$B$ is mixed-unitary** ($B_{\vec y} = (1 - t_{\mathrm{tot}})\mathrm{id}_d + \sum_{j=1}^r y_j \mathrm{Ad}_{V_j}$, $r = \lfloor c_0 d^2\rfloor$), which is unavoidable because any pure unitary $B = \mathrm{Ad}_V$ is simulated *exactly* ($\varepsilon = 0$) in $\mathrm{QC\text{-}CC}(1, 2)$ by routing a dummy qudit $|0\rangle_D$ into the unused $B$-slot.

Therefore every hard pair in Theorems 3–4 and Corollary 3.1 lies strictly inside the **either-unitary class**
$$(A, B_{\vec y}) \;\in\; \mathrm{U}(d) \times \mathrm{CPTP}_d \;\subset\; \mathcal B_{\mathrm{EU}}^{(d)},$$
making all lower bounds here **directly comparable** with the symmetric either-unitary upper bounds of [`20-all-d-either-unitary-and-corner-bounds.md`](20-all-d-either-unitary-and-corner-bounds.md) (`ASB-77`). Letting $n_{\mathrm{LB}}(a)$ denote the 5-piece $\mathrm{QC\text{-}CC}(1, N)$ lower-bound exponent of §1.3 at $\varepsilon = d^{-a}$ and comparing against the three either-unitary upper-bound envelopes in [`20`](20-all-d-either-unitary-and-corner-bounds.md) yields an exact rational separation across **all** $a \in [0, \infty)$ (with an essential log-free scope distinction for diamond norm!):

| $a = \log_d(1/\varepsilon)$ | $n_{\mathrm{LB}}(a)$ (§1.3) | Diamond $\ln d$ UB `min(A, C)` | Gap ($\diamond$, $\ln d$) | Choi-TD log-free UB `min(A', B')` | Gap (Choi, log-free) | Diamond log-free UB `min(A, B)` | Gap ($\diamond$, log-free) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0` *(fixed $\varepsilon < \frac{1}{2}$)* | `2` | `1` | `+1.0000` | `0` | `+2.0000` | `1` | `+1.0000` |
| `1/2` (`0.50`) | `2` | `3/2` | `+0.5000` | `1/2` | `+1.5000` | `3/2` | `+0.5000` |
| `4/5` (`0.80`) | `11/5` (`2.20`) | `9/5` | `+0.4000` | `4/5` | `+1.4000` | `9/5` | `+0.4000` |
| **`3/2` (`1.50`)** | **`51/20` (`2.55`)** | **`5/2` (`2.50`)** | **`+1/20` (`+0.0500`, MIN)** | `3/2` | `+21/20` (`+1.0500`) | `5/2` | `+0.0500` |
| **`8/5` (`1.60`)** | `13/5` (`2.60`) | `38/15` | `+1/15` (`+0.0667`) | `8/5` | `+1.0000` | `13/5` | **`0.0000`** |
| **`7/4` (`1.75`)** | **`107/40` (`2.675`)** | `31/12` | `+11/120` (`+0.0917`) | `7/4` | `+37/40` (`+0.9250`) | **`11/4` (`2.75`)** | **`-3/40` (`-0.0750`, MIN)** |
| `2` (`2.00`) | `14/5` (`2.80`) | `8/3` | `+2/15` (`+0.1333`) | `2` | `+0.8000` | `17/6` | `-1/30` (`-0.0333`) |
| **`11/5` (`2.20`)** | `29/10` (`2.90`) | `41/15` | `+1/6` (`+0.1667`) | `11/5` | `+0.7000` | `29/10` | **`0.0000`** |
| **`3` (`3.00`)** | **`33/10` (`3.30`)** | `3` | `+3/10` (`+0.3000`) | **`3`** | **`+3/10` (`+0.3000`, MIN)** | `19/6` | `+2/15` (`+0.1333`) |
| `11/3` (`3.667`) | `11/3` (`3.667`) | `29/9` | `+4/9` (`+0.4444`) | `29/9` | `+4/9` (`+0.4444`) | `61/18` | `+5/18` (`+0.2778`) |

For $a \ge \frac{11}{3}$, $n_{\mathrm{LB}}(a)$ grows with slope $\frac{1}{2} > \frac{1}{3}$, so all three gaps diverge linearly at rate $+\frac{1}{6}$. In particular:
1. **Diamond norm (with $\ln d$ factor, `min(Prot A, Prot C)`):** strictly positive polynomial gap for **all** $a \in [0, \infty)$, exact global minimum **`+1/20 = +0.050`** at $a = \frac{3}{2}$ (closing $a = \frac{3}{2}$, where [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) tied at $2.50$).
2. **Choi trace distance (100% log-free, `min(Prot A', Prot B')`):** strictly positive polynomial gap for **all** $a \in [0, \infty)$, exact global minimum **`+3/10 = +0.300`** at $a = 3$.
3. **Diamond norm (100% log-free, `min(Prot A, Prot B)` = `min(1 + a, 13/6 + a/3)`):** strictly positive on **$[0, \frac{8}{5}) \cup (\frac{11}{5}, \infty)$**, zero at $a \in \{\frac{8}{5}, \frac{11}{5}\}$, and **negative on $(\frac{8}{5}, \frac{11}{5}) = (1.60, 2.20)$** (exact minimum **`-3/40 = -0.075`** at $a = \frac{7}{4}$). Thus an all-$a$ separation is **not** claimed for the 100% log-free diamond protocol (only a narrowing of the uncovered window from $[\frac{3}{2}, \frac{5}{2}]$ of width $1.00$ to $[\frac{8}{5}, \frac{11}{5}]$ of width $0.60$).

---

<a id="8-refutations-and-open-frontier"></a>
## 8. Refuted Avenues Toward $\theta = 1$, Latent `12` Note, and Exact Open Frontier (**ASB-65**)

All five natural approaches attempting to bypass the outer $\mathcal Q_R$-projection barrier ([`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Proposition 4, `ASB-45`) and reach $\theta = 1$ ($\Theta(d^2/\sqrt{\varepsilon})$) fail due to structural obstructions:

### 8.1 Avenue 2a — Inside-the-Resolvent Collision Damping / $|11\rangle$ Cancellation [`REFUTED`]

Replacing outer $\mathcal Q_R(\varphi_c(\rho_{[t]}))$ by an inside-damped resolvent $M_{\mathrm{in}} := \varphi_c(\rho_{[t]} + \gamma\rho_R^{\mathrm{sym}}) - \mathcal P_{A_O}(\cdot)$ keeps $\|M_{\mathrm{in}}\|_{\mathrm{op}} \le 1$, **but cannot kill $V_A \times V_{A,R}$**. Because $M_B^{(t)} = 2|0\rangle\langle 0|_{P_C}\otimes \Pi_{\Phi^+}^{(P_T A_I)}\otimes H_B^{(t)}\otimes I_{F_T}$, vanishing of $\langle\hat V_A(\zeta)|M_B^{(t)}|\hat V_{A,\ell}(\zeta_\ell)\rangle$ for all $\zeta, \zeta_\ell$ forces $\operatorname{Tr}_{A_O}[H_B^{(t)}\hat v_\ell^T] = 0$ identically — i.e., $H_B^{(t)} = \mathcal Q_R(H_B^{(t)})$ on the entire $I_{B_{[t],O}}$ sector. Post-step causal $|11\rangle$ terms obey $\operatorname{Tr}_{B_{j,O}} = 0$ and cannot cancel the $I_{B_{[t],O}}$ component (save for the trivial scalar $Z_{P_T}\otimes I$ at $t = 0$). Diagonal damping by $D_R^{-1/2}$ collapses the signal on the product state $|\mathbf n\rangle$.

### 8.2 Avenue 2b — Unfrozen Multi-Copy Pairs ($n_\ell = 2$) [`REFUTED`]

At $K = c_K d^2, r = c_r d^2$, almost all collisions are pairs ($n_\ell = 2$). Pre-$A$ pairs ($b_1 \prec b_2 \prec A$) *can* remain unfrozen, and $\operatorname{Tr}_{B_{2,O}}$ admits an exact bounded right inverse $\mathcal P_{B_{2,O}}^{(\Lambda_2)}$ inside $\mathcal L(\operatorname{ran}(\tilde\Lambda_2))$. **However**, for any pair with $b_2 > t$ (crossing $b_1 \prec A \prec b_2$ or post-post $A \prec b_1 \prec b_2$), bosonic symmetry $P_{\mathrm{ran}} S_1 \equiv P_{\mathrm{ran}} S_2$ creates an exact obstruction: on $X = I_{B_{2,O}}$, $\|\mathcal P_{B_{2,O}}(R_1(I_{O_2}))\|_{\mathrm{op}} = \frac{d}{\sqrt{d^2 - 1}} \to 1$ (instead of $O(1/d)$), and $\|\mathcal A_\ell(\tilde P)\|_{\mathrm{op}} \to 1$ (`1.0075, 1.0025, 1.0013` at $d = 3, 4, 5$), destroying the Banach contraction and forcing $\|Y_u\|_{\mathrm{op}} = \Omega(d)\|X_b\|_{\mathrm{op}}$ (recovering $O(\sqrt{|R|\,t}/d)$). Leaving $\{\tilde\Lambda_2, R_{b_1}\otimes I_{b_2}\}$ unprojected leaks directly into $\ker(\tilde\Lambda_2)$.

### 8.3 Avenue 2c — Overcomplete Mixture $r = d^{2+\alpha}$ ($\alpha > 0$) [`REFUTED`]

Birthday collisions drop to $|R| \approx K^2/r = d^{2\theta - \alpha}$ (vanishing at $r = d^4, K = d^2$), while $\mathrm{TD}(\bar\Phi_r, \Omega_d) = \Theta(d^{-\alpha/2}) \gg \varepsilon$ for tiny $\varepsilon$. However, $\operatorname{span}\{|\psi_{\mathring V_j}\rangle : j \in [r]\}$ exhausts all $d^2 - 1$ switch dimensions, breaking Lemma 2.2: a simulator mixing weak `pPBT` with a $\beta = d^{\alpha/2}(N/K)\varepsilon$ fraction of $0$-query depolarizing $\Omega_d$ achieves error $\varepsilon$ with unqueried-complement leakage $w_{\mathrm{sw},\perp} = \Theta(d^{\alpha/2}\varepsilon)$, reducing the $V_A\times V_\perp$ SNR from $d^{(3+\theta)/2}/\sqrt{\varepsilon}$ to $d^{(3 + \theta - \alpha/2)/2}/\sqrt{\varepsilon}$. At $r = d^4, K = d^2$ ($\alpha = 2, \theta = 1$), SNR drops to **$d^{3/2}/\sqrt{\varepsilon}$** (strictly worse than $d^{11/6}/\sqrt{\varepsilon}$). Exact rational LP optimization over $(\theta, \alpha) \in [0, 1]\times [0, 2]$ confirms $\alpha = 0, \theta = \frac{2}{3}$ is strictly optimal both without `C5a` (where the $V_{S_1}\times V_{S_1}$ exponent $\frac{3\theta - 2}{2}$ is $\alpha$-independent) and with 1-slot `C5a` (where $\|\Delta_{\mathrm{und}}\|_{\mathrm{op}} \asymp d^{\theta - 1/2}$ restricts $\theta \le \frac{2+\alpha}{3}$, giving SNR exponent $\frac{11}{6} - \frac{\alpha}{12}$, strictly decreasing in $\alpha$). *(Fixed-Pauli subsets fail in 1 query via Bell measurement.)*

### 8.4 Avenue 2d — Random Rank-$r$ Projector Channel $\mathcal E_W$ [`REFUTED`]

Replacing mixed-unitary $B_{\vec y}$ by a Haar-random rank-$r$ adjoint-projector channel ($W \sim \mathrm{Haar}(\mathrm{U}(d_a))$): at $r = d_a/4$, exact mixed Schur–Weyl leaves a leakage gap $\ge \frac{1}{2}$ against $\Lambda_{K_1}^{(r)}$, TP restoration $D_W^{-1/2}$ incurs $(1 + O(1/\sqrt{d}))^{K_1}$ blow-up, and the pre/post-$A$ ratio $\{\Lambda_{K_1}^{(r)}, H_B^{(t)}\}$ suffers $\cosh(\frac{1}{2}\ln(\mu_\lambda/\mu_\mu)) \sim e^{t^2/r}$; at $r = d_a - O(1)$, $\Lambda_{K_1} \approx I$ but leakage loses $d_a/(d_a - r) = \Theta(d^2)$.

### 8.5 Avenue 2e — Black-Box Reduction $R_{1,\mu}^{(1, K)} \to \mathrm{QC\text{-}CC}(1, N)$ [`REFUTED`]

Comparing $K$ draws with vs. without replacement from $[r]$ incurs collision total-variation error $\Theta(K^2/r)$. Keeping abort error $\le \varepsilon$ forces $r \ge K^2/\varepsilon = d^4/\varepsilon$, at which scale $0$-query $\Omega_d$-replacement already achieves error $\frac{K}{N}\frac{d}{\sqrt{r}} = \frac{d\sqrt{\varepsilon}}{N} \le \varepsilon$ using only $N = d/\sqrt{\varepsilon} \ll d^2/\sqrt{\varepsilon}$ calls. Block-diagonal encoding inflates dimension $d \to K d$.

### 8.6 Note on Harmless Latent Scaling Patch in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.2(4)

In [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) Lemma 5.2(4) (eq. (5.6)), the exact vector identity $w_\ell := \langle\hat v_\ell|(\mathcal P_R(\Pi_k)\otimes I_{F_T})|\Phi_{\mathrm{adj}, k}\rangle = \frac{1}{d\sqrt{d\,d_a}}(S_q \hat v_\ell^\dagger - \frac{1}{d}\hat v_\ell^\dagger)_{B_k}$ pairs the $|R|$ indices $\ell \in R$ with **distinct** registers $\zeta_\ell$, so stacking over $\ell \in R$ forms a **column** operator of norm $(\sum_{\ell\in R}\|w_\ell\|_2^2)^{1/2} = \Theta(|R|^{3/2}/d^3)$ (rather than the Gram row norm $O(|R|/d^3)$). That two-line patch has been applied directly in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (5.6); it is completely harmless for all theorems of [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) since $|R|^{3/2}\sqrt{t}/d^3 = O(d^{(7\theta - 5)/2}) \le O(d^{-2/5}) \ll 1$ across $\theta \in [\frac{1}{3}, \frac{3}{5}]$ (reaching $O(1)$ only at $\theta = \frac{5}{7}$), and Lemma 5.2(4) is bypassed entirely in the present document.

<a id="8-7-open-frontier"></a>
### 8.7 Exact Remaining Open Frontier [`OPEN`]

1. **Closing $\theta = \frac{2}{3} \to \frac{3}{4}$ ($d^{11/6}/\sqrt{\varepsilon} \to d^{15/8}/\sqrt{\varepsilon} = d^{1.875}$, matching [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) Proposition 4's threshold) — `OPEN`:**
   Reintroducing 1-slot `C5a` ($\Delta_{\mathrm{und}}^{(t)}$, giving $\|T^*\|_\star \le C(K_1 + \sqrt{m_R t})/d^2 = O(c_K d^{\theta - 1})$), Lemma 4.2(2) already controls $V_{S_1}\times V_{S_1}$ of $H_{\mathrm{corr}}^{\mathrm{und}}(T^*)$ at $O(c_K^2 d^{2\theta - 3/2}) E_1$ and the $\Delta^+, \mathcal P_R(\Delta^+)$ halves of $V_{A,R}\times V_{S_1}$ at $O(c_K^{3/2} d^{(3\theta - 2)/2})\sqrt{W_R E_1}$ up to $\theta = \frac{3}{4}$; for $k > t$, Theorem 1 + [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) eq. (5.2) already yield $O(d^{(3\theta - 2)/2})$. Exactly **two** estimates remain open (which would simultaneously extend `subset-T` to $\theta = \frac{2}{3}$, pulling $d^{11/6}/\sqrt{\varepsilon}$ onset down to $a = 1$):
   - *(a) $k \le t$ cross-block of $\mathcal P_R(\varphi_2)$:* either prove $\|B_{12}(H)\|_{\mathrm{op}} \le C(\sup_W \|A_W\|_{\mathrm{op}})^2 / d_a$ for non-orthogonal separable operators $H = \int A_W \otimes \sigma_W\, d\nu(W)$ (`EMPIRICAL` up to $d = 6$: $d_a\|B_{12}\|/\max\|A_W\|^2 \le 0.525$), or sharpen $\|\mathcal P_R(\varphi_2(\rho_{[t]}))\|_{\mathrm{op}}$ at $t \ll d^2$ from Corollary 1.1's $O(d^{\theta - 1/2})$ to Proposition 4's $O(\frac{t}{d^2}\sqrt{|R|/d} + 1) = O(d^{2\theta - 3/2} + 1)$.
   - *(b) Adjoint $(\Delta^+)^\dagger$ cross-block:* for Haar $V_R$, the `SWAP`-compression matrix $T_1$ exhibits `EMPIRICAL` scaling $\|T_1\|_{\mathrm{op}} \approx 2\sqrt{m_R}/d$ (tested up to $d = 20$) and is $\frac{16}{\sqrt{d}}$-Lipschitz in Frobenius norm on $\mathcal E_R$; proving $\mathbb E[\|T_1\|_{\mathrm{op}}] = O(\sqrt{m_R}/d)$ would shrink $\|\mathcal P_R(\Delta^+)\|_{\mathrm{op}}$ to $O(d^{(3\theta - 2)/2})$ via net-free Meckes concentration.

2. **Closing $\theta = \frac{3}{4} \to 1$ ($d^{15/8}/\sqrt{\varepsilon} \to \Theta(d^2/\sqrt{\varepsilon})$, beyond Proposition 4) — `OPEN`:**
   Requires replacing the frozen-$V_R$ outer-projected PBT resolvent $\mathcal Q_R(\varphi_c(\rho_{[t]}))$ (which blows up as $\Omega(d^{2\theta - 3/2})$ for $\theta > \frac{3}{4}$ and $\Omega(\sqrt{d})$ at $\theta = 1$) and bypassing Avenue 2b's bosonic crossing-pair fixed point — likely via a genuinely joint dual SDP or polynomial-method certificate across colliding and singleton calls.

---

<a id="9-constants-and-status-matrix"></a>
## 9. Certified Constant Table and Proved vs. Open Status Matrix

Every upper-bound (`UB`) decimal below is **strictly rounded up** ($\text{exact} \le \text{reported}$) and every lower-bound (`LB`) decimal is **strictly rounded down** ($\text{reported} \le \text{exact}$).

### 9.1 Certified Explicit Constants (Strict Directional Rounding)

| Quantity | Location | Dir | Exact / High-Precision Value | Strict Rounded Value | Headline Safe Bound |
| :--- | :--- | :---: | :--- | :---: | :---: |
| $R_t(2)^{T_{A_O}}$ eigenvalue | Cor. 1.1(1) | `UB` | `3/4 = 0.75` | **`0.75`** | **`3/4`** |
| $\mathcal P_R(\varphi_2)$ prefactor | Cor. 1.1(2) | `UB` | `3/4 = 0.75` | **`0.75`** | **`3/4`** |
| Meckes LSI $c_M$ ($\mathrm{SU}(d)$) | Lem. 3.1 | `LB` | `1/4` (exact); `1/24` (used) | **`1/24`** | **`1/24`** ($6\times$ margin) |
| $\Lambda$ coeffs ($106\sqrt{3},\, 104\sqrt{3}$) | Lem. 3.1(2) | `UB` | `183.597385...`, `180.133283...` | **`183.5974`**, **`180.1333`** | **`184`**, **`181`** |
| Col $A, B, C$ coeffs ($d \ge 40$) | Prop. 5.1(1) | `UB` | `<= 3.227235`, `5.447097`, `3.317265`, `4.4507661` | **`3.2273`**, **`5.4471`**, **`3.3173`**, **`4.4508`** | **`5.5\sqrt{z} + 3.4/d`** |
| $5.5\sqrt{0.004} + 3.4/40$ | Prop. 5.1(1) | `UB` | `0.4328505...` | **`0.4329`** | **`< 1/2`** |
| $6(\sqrt{0.003} + 1/40)$ | Prop. 5.1(1) | `UB` | `0.4786335...` | **`0.4787`** | **`< 1/2`** |
| $6(\sqrt{0.002\cdot 1600/1599} + 1/40)$ | Prop. 5.1(1) | `UB` | `0.4184120...` | **`0.4185`** | **`< 1/2`** |
| Discrete $d = 40$ max ($K_1+m_R \le 6$) | Prop. 5.1(1) | `UB` | `0.379131...` | **`0.3792`** | **`< 1/2`** |
| Line-3 Parts A/C ($4\cdot\frac{100}{99}\sqrt{5/4}$) | Prop. 5.1(3) | `UB` | `4.5173090...` | **`4.5174`** | **`< 10`** |
| Line-3 Part B ($4\sqrt{5/4} + \dots$) | Prop. 5.1(3) | `UB` | `<= 7.9797931` (`<= 4.472136 + 2.895285 + 0.612373`) | **`7.9798`** (`4.4722` sub-term) | **`< 10`** |
| Damped $\|E^{\mathrm{damp}}\|$ (tri, no/with $\mathcal Q_R$) | §5.2 | `UB` | `0.3765485...` / `0.4004014...` | **`0.3766`** / **`0.4005`** | **`< 1/2`** |
| Damped $\|E^{\mathrm{damp}}\|$ (CS, no/with $\mathcal Q_R$) | §5.2 | `UB` | `0.3915294...` / `0.4222340...` | **`0.3916`** / **`0.4223`** | **`< 1/2`** |
| 2-block Woodbury coeff ($d = 3$) | Lem. 6.1(2) | `UB` | `219\sqrt{3}/16 = 23.7074454...` | **`23.7075`** (`23.71`) | **`< 25`** |
| 2-block Woodbury coeff ($d = 2$ witness) | Lem. 6.1(2) | `LB` | `26.3055216...` | **`26.3055`** (`26.30`) | **`> 25`** |
| $C_\Phi$, $C_3$, $C_{\mathrm{unif}}$ series | Lem. 6.2, §6.4 | `UB` | `<= 46.5000346`, `9.9185550`, `4.9592775` | **`46.5001`**, **`9.9186`**, **`4.9593`** | **`50`**, **`15`**, **`5`** |
| $E_1$ signal slope `0.85 / 4.05` | §6.4 Step 2 | `LB` | `0.209876543...` | **`0.2098`** | **`> 0.10`** |
| $E_1$ error coeff `(5 + 29/48) / 4.05` | §6.4 Step 2 | `UB` | `1.383744856...` | **`1.384`** | **`<< 10 = C_E`** |

### 9.2 Proved vs. Open Status Matrix

| Result | ID | Status | Summary |
| :--- | :---: | :---: | :--- |
| **Theorem 1 & Corollary 1.1** (Berezin–Toeplitz symbol & separability) | `ASB-62` | **`PROVED`** | Exact upper symbol on all $\mathbb C^d_{A_O}\otimes \mathcal Q_\mu$; separable; $R_t(c)^{T_{A_O}} \preceq \frac{1+1/c}{c} I$; factor-$\frac{1}{2}$ $\mathcal P_R$ bound |
| **Theorem 1.2** (SVD Choi–Hölder inequality) | `ASB-62` | **`PROVED`** | 3-line SVD proof for arbitrary (possibly non-Hermitian) $H$ |
| **Lemma 3.1** (Meckes LSI $\mathcal E_{\mathrm{BT}}(V_R)$) | `ASB-62` | **`PROVED`** | $L = 1$, $c_M = \frac{1}{24}$, $\Lambda = 184\sqrt{m_{\max}/d} + 181$, tail $\sqrt{2} e^{-50 d}$ (zero $3^{K_1/2}$) |
| **Lemmas 4.1–4.2** (`SWAP`-compression & quadratic $V_{S_1}\times V_{S_1}$) | `ASB-63` | **`PROVED`** | Deterministic $\|T_1\|, \|T_2\| \le 1$; exact non-Hermitian trivial-slot identity; eliminates `C5a` |
| **Proposition 5.1 & §5.2** (Undamped & sharper damped Banach) | `ASB-63` | **`PROVED`** | Analytic $\|E^{\mathrm{und}}\| \le 5.5\sqrt{z} + \frac{3.4}{d} < \frac{1}{2}$; damped `0.3766/0.4005` (tri), `0.3916/0.4223` (CS) |
| **Lemmas 6.1–6.2, Theorem 3, Corollary 3.1** (`subset-T` & cap-free) | `ASB-64` | **`PROVED`** | $\min(d^{3/2}/\varepsilon, d^{7/4}/\sqrt{\varepsilon})$, $d^{9/5}/\sqrt{\varepsilon}$ at $\varepsilon \le d^{-4/5}$, cap-free $\Omega(\delta^2 d^{7/4}/\sqrt{\varepsilon})$ |
| **Theorem 4 & Corollary 4.1** (`bernstein` & Yoshida Fig. 8) | `ASB-65` | **`PROVED`** | $\Omega(\min(1/\varepsilon, d^{11/6}/\sqrt{\varepsilon}))$; continuous 5-piece $n(a)$; compatible with $\mathcal B_{\mathrm{EU}}^{(d)}$ ([`20`](20-all-d-either-unitary-and-corner-bounds.md)) |
| **Avenues 2a–2e** (inside-resolvent, pairs, $r=d^{2+\alpha}$, $\mathcal E_W$, black-box) | `ASB-65` | **`REFUTED`** | Structural no-go obstructions documented in §8.1–§8.5 |
| Haar $\|T_1\|_{\mathrm{op}} \approx 2\sqrt{m_R}/d$ & non-orthogonal separable $B_{12}$ | `ASB-65` | **`EMPIRICAL`** | Finite-$d$ evidence toward $\theta = \frac{3}{4}$ only; not used in any proved theorem |
| $\theta \in (\frac{2}{3}, \frac{3}{4}]$ (`d^{15/8}`) and $\theta \in (\frac{3}{4}, 1]$ (`d^2`) | `ASB-65` | **`OPEN`** | Exact two missing pieces for $\frac{3}{4}$; Prop. 4 barrier beyond $\frac{3}{4}$ |
