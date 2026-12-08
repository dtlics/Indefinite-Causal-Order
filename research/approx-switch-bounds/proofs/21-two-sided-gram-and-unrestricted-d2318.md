# Log-Free Two-Sided Haar Gram Concentration, Optimal Two-Sided $(d, d)$ $K$-Oracle Bounds, and Unrestricted Adaptive $Q_\varepsilon(\mathcal S_d) = \Omega(d^{23/18}\varepsilon^{-1/4})$

> **Status & Disclaimer:** Exploratory, self-contained analytical proofs covering **ASB-81**, **ASB-82**, and **ASB-83** (see [`RESULTS.md`](../RESULTS.md)), cross-checked symbolically via exact rational (`Fraction`) exponent arithmetic, numerically to 50–100 digits via `mpmath` (up to $d = 10^{200}$ for Theorem 1 and $d = 10^{1000}$ for Theorem 2), and on finite-$d$ live non-unitary dynamic-order Wechsler combs, and verified standalone (`check_9`, `check_10`) by [`checks/verify_milestone4.py`](../checks/verify_milestone4.py) (pure stdlib + NumPy, 80-digit `Decimal` out to $d = 10^{300}$; output [`evidence/validation_milestone4.json`](../evidence/validation_milestone4.json)). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.** All proofs incorporate every first-, second-, and third-pass adversarial review repair with strict directional rounding (`floor` on every lower bound, decay rate, and parameter cap; `ceil` on every upper bound and dimension threshold), and supersede the general unrestricted adaptive $\mathrm{QC\text{-}CC}(M, N)$ joint lower bound of [`13-unrestricted-multi-unitary-joint-bounds.md`](13-unrestricted-multi-unitary-joint-bounds.md) (`ASB-46`). Every proved claim is **100% log-free, cutoff-free, and Bisio-free**, with zero reliance on the unproved open remarks in [`08-zero-cutoff-joint-and-resolvent-bounds.md`](08-zero-cutoff-joint-and-resolvent-bounds.md) §6 or [`13-unrestricted-multi-unitary-joint-bounds.md`](13-unrestricted-multi-unitary-joint-bounds.md) Remark 4.2.

---

## Contents

1. [Overview, Headline Results, Strict Rounding, and Phase Diagram](#1-overview-and-phase-diagram)
2. [Preliminaries, Dynamic-Order Wechsler Combs, and Committed Foundations](#2-preliminaries-and-foundations)
3. [Log-Free Two-Sided Haar Gram Concentration: Lemma 3.1 (**ASB-81**)](#3-lemma-3-1-two-sided-gram)
4. [Two-Sided $(c_K d, c_K d)$ $K$-Oracle Diluted Switch: Theorem 1 (**ASB-82**)](#4-theorem-1-k-oracle)
5. [Single-Oracle Unrestricted Adaptive `QC-CC(M, N)` at $(5/9, 5/9)$: Lemmas 5.1–5.2, Theorem 2 & Corollary 2A (**ASB-83**)](#5-theorem-2-single-oracle)
6. [Simulator Consistency, Partial Resolvent Analysis, `OPEN` Refinements & `REFUTED` Candidates](#6-consistency-open-and-refuted)

---

<a id="1-overview-and-phase-diagram"></a>
## 1. Overview, Headline Results, Strict Rounding, and Phase Diagram

In [`13-unrestricted-multi-unitary-joint-bounds.md`](13-unrestricted-multi-unitary-joint-bounds.md) (`ASB-46`), lifting two-unitary Haar mixtures ($K = 1$, [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) `ASB-28`) to a one-sided $(1, K_B)$ multi-unitary ensemble with $K_B = \Theta(\min(d, N))$ yielded the unrestricted adaptive lower bound $Q_\varepsilon(\mathcal S_d) \ge c\min(\varepsilon^{-1},\; d^{1/2}\varepsilon^{-1/2},\; d^{5/4}\varepsilon^{-1/4})$. Extending that bound to **two-sided** multi-unitary ensembles $(K_A, K_B)$ faced two core barriers identified in [`13`](13-unrestricted-multi-unitary-joint-bounds.md) (`ASB-48`):
1. **Two-sided sequential tag-cascade Gronwall wall:** Forward-substituting causal tags one slot at a time in raw $\ell_\infty(s)$ norm multiplies the operator norm by $(1 + \sqrt{2}/d)$ per step across $K_A + K_B$ slots, which diverges once $K_A K_B = \Theta(d^2)$.
2. **Two-sided Haar product-Gram concentration wall:** Matrix-Bernstein bounds on the product dictionary $\{\mathring U_i \mathring V_j,\, \mathring V_j \mathring U_i\}$ incur an $O(\sqrt{\ln d})$ factor and an $\varepsilon \ge e^{-cd}$ cutoff.

Here we eliminate **both** barriers simultaneously — **without** using Kerov–Young resolvents:
- **Lemma 3.1 (`ASB-81`, `PROVED`):** A conditioned log-Sobolev / Gromov–Milman proof on $\mathrm{SU}(d)^{r_A} \times \mathrm{SU}(d)^{r_B}$ yields $\|G_{\mathrm{all}} - I\|_{\mathrm{op}} \le \frac{1}{4}$ with failure probability $\le 20\, e^{-c_1 d}$ ($c_1 = 26.983707 > 24$) whenever $r_B \le 0.05\, d$, $r_A r_B \le c_{0,\mathrm{gram}}\, d^2$ ($c_{0,\mathrm{gram}} = 4.886688 \times 10^{-11}$), and $d \ge d_{0,\mathrm{gram}} := 39{,}481{,}393{,}588$ (safe threshold $4\times 10^{10}$), with **zero** $\sqrt{\ln d}$ loss and **zero** $e^{-cd}$ cutoff.
- **Theorem 1 (`ASB-82`, `PROVED`):** Inverting the entire tagged cross-block cancellation map simultaneously on a **6-block hybrid $\ell_2/\ell_1$ Banach space** paired with a fully repaired **11×11 causal variance system** hits the optimal two-sided $(c_K d, c_K d)$ **$K$-oracle** diluted-switch bound $Q_\varepsilon^{(d, d)}(\mathcal S_d) \ge c_*\min(\varepsilon^{-1},\; d/\sqrt{\varepsilon},\; d^{3/2}\varepsilon^{-1/4})$ (including $Q_{d^{-2}}^{(d, d)}(\mathcal S_d) = \Omega(d^2)$) for worst-case single-probe error across all $d \ge 2$ and $\varepsilon \in (0, \frac{1}{2})$.
- **Theorem 2 & Corollary 2A (`ASB-83`, `PROVED`):** In the **single-oracle unrestricted adaptive** $\mathrm{QC\text{-}CC}(M, N)$ model, pairing equal active query counts $K_A = K_B = K = \lfloor c_K d^{5/9}\rfloor$ with asymmetric dictionary sizes $r_A = \lceil 400 K^2\rceil$ (zero $A$-collisions!) and $r_B = \lfloor 0.05\, d^{8/9}\rfloor$ (tiny repeated set $|R_B| \le m = \Theta(d^{2/9})$), a **coupled 17×17 operator-norm contraction** $I - E_{17}$ ($\max_{i,j}\deg_d(E_{17}) = -2/9$) and a **coupled all-$c$ 4×4 variance system** $I - W$ closed by **purely elementary Cauchy–Schwarz** (zero extra scalar blocks, zero $u$-blocks, zero $K_B'$ Bell-monogamy removal) establish
  $$Q_\varepsilon(\mathcal S_d) \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; \frac{d^{5/9}}{\sqrt{\varepsilon}},\;\; d^{23/18}\,\varepsilon^{-1/4}\right) \qquad \big(d^{1.2778}\,\varepsilon^{-1/4}\big)$$
  for **all** $d \ge 2$ and **all** $\varepsilon \in (0, \frac{1}{2})$, strictly improving [`13`](13-unrestricted-multi-unitary-joint-bounds.md) (`ASB-46`) across the **entire** range $\varepsilon \in (0, d^{-1})$ ($+1/18$ in the intermediate exponent, $+1/36$ in the small-$\varepsilon$ exponent). Combined with [`14-depth2-exact-d2-and-log-free-unrestricted.md`](14-depth2-exact-d2-and-log-free-unrestricted.md) (`ASB-52`, Theorem 4 / Corollary 4a), the unconditional log-free, cutoff-free, Bisio-free unrestricted frontier is
  $$Q_\varepsilon(\mathcal S_d) \;=\; \Omega\!\left(\max\!\left\{\delta^{3/2} d,\;\; \min\!\left(\frac{1}{\varepsilon},\; \frac{d^{5/9}}{\sqrt{\varepsilon}},\; d^{23/18}\,\varepsilon^{-1/4}\right)\right\}\right) \qquad \Big(\delta := \tfrac{1}{2} - \varepsilon\Big). \tag{1.1}$$

### 1.1 Rigor Tags and Strict Directional Rounding

- **`PROVED`** — complete, self-contained analytical proof verified symbolically (`Fraction`) and via arbitrary-precision `mpmath` with zero unproved inputs.
- **`PARTIAL`** — structural observations or LP contraction regimes verified numerically whose end-to-end proof is **not** closed here.
- **`OPEN`** — candidate exponent refinement whose statement is neither proved nor disproved.
- **`REFUTED`** — explicitly falsified shortcut or candidate proof regime, backed by exact counterexample or asymptotic blowup.
- **Strict directional rounding:** Every lower bound, decay exponent, and parameter ceiling $c_K, c_{0,\mathrm{gram}}, c_1$ is rounded **strictly down** (`floor`), while every norm upper bound, variance constant, and dimension threshold $d_0$ is rounded **strictly up** (`ceil`) at the last displayed digit.

### 1.2 Master Result Table

| ID | Result | Model / Scope | Headline Statement (strict `floor`/`ceil`) | Status | Section |
| :---: | :--- | :--- | :--- | :---: | :---: |
| **ASB-81** | **Lemma 3.1** | $\mathrm{SU}(d)^{r_A}\times\mathrm{SU}(d)^{r_B}$, $r_B \le 0.05\,d$, $r_A r_B \le c_{0,\mathrm{gram}}\,d^2$, $d \ge 39{,}481{,}393{,}588$ (safe $4\times 10^{10}$) | $\Vert G_{\mathrm{all}} - I\Vert_{\mathrm{op}} \le \frac{1}{4}$, $\Vert H_V^\circ\Vert_{\mathrm{op}} \le \frac{1}{4}$, $\max_j \frac{\vert\operatorname{Tr} V_j\vert}{d} \le \frac{1}{4}$ w.p. $\ge 1 - 20\, e^{-c_1 d}$; $c_1 = 26.983707$, $c_{0,\mathrm{gram}} = 4.886688\times 10^{-11}$ | **`PROVED`** | [§3](#3-lemma-3-1-two-sided-gram) |
| **ASB-82** | **Theorem 1** | **$K$-oracle** $R_{\lambda,\mu}^{(K,K)}$ on $\mathrm{QC\text{-}CC}(K,K)$, worst-case single-probe error $\varepsilon \in (0,\frac{1}{2})$, all $d \ge 2$, $1 \le K \le \max(1,\lfloor c_K d\rfloor)$, $c_K = 6.99048\times 10^{-6}$ | $\lambda\mu \le C\!\big(\frac{\sqrt\varepsilon}{d^2 K} + \frac{\sqrt{\lambda\varepsilon}}{d K} + \frac{\sqrt{\mu\varepsilon}}{d K} + \frac{\varepsilon}{K^2}\big)$; $Q_\varepsilon^{(d,d)}(\mathcal S_d) \ge c_*\min\!\big(\frac{1}{\varepsilon},\, \frac{d}{\sqrt\varepsilon},\, d^{3/2}\varepsilon^{-1/4}\big)$ | **`PROVED`** | [§4](#4-theorem-1-k-oracle) |
| **ASB-83** | **Lemmas 5.1–5.2, Theorem 2 & Cor. 2A** | **Single-oracle unrestricted adaptive** $\mathrm{QC\text{-}CC}(M,N)$ & $Q_\varepsilon(\mathcal S_d)$ (incl. outcome-dependent splits, $M=0$ or $N=0$), all $d \ge 2$, $\varepsilon \in (0,\frac{1}{2})$, $(a,b) = (\frac{5}{9},\frac{5}{9})$, $c_K = 1.56116\times 10^{-6}$ | $\frac{1}{M'N'} \le C\!\big(\frac{\sqrt\varepsilon}{d^{23/9}} + \frac{\sqrt\varepsilon}{d^{14/9}\sqrt{M'}} + \frac{\sqrt\varepsilon}{d^{14/9}\sqrt{N'}} + \frac{\varepsilon}{d^{10/9}}\big)$; **$Q_\varepsilon(\mathcal S_d) \ge c_*\min\!\big(\frac{1}{\varepsilon},\, \frac{d^{5/9}}{\sqrt\varepsilon},\, d^{23/18}\varepsilon^{-1/4}\big)$** | **`PROVED`** | [§5](#5-theorem-2-single-oracle) |
| — | **Prop. 2.1** | 11-simulator ceiling consistency grid (30,000 pts) | Exact max $\mathrm{LHS}/\mathrm{RHS}$ ratio $= 4.0000$; negative controls $14.14, 141.42$ | **`PROVED`** | [§6.1](#61-prop-2-1) |
| — | **Prop. 6.1** | One-sided Kerov–Young double-resolvent $(1, c_K d^{1+\theta})$ | Post-$A$ witness $\Vert X_{\mathrm{sum}}\Vert_{\mathrm{op}} \le 9$, pre-$A$ variance $\Theta(t^2/d^5)$, 11-block LP barrier at $\theta = 2/3$ | **`PARTIAL`** | [§6.2](#62-prop-6-1) |
| — | Refinements | $(4/7, 4/7)$, $(3/5, 3/5)$, and symmetric Cand. II $(2/3, 2/3)$ | $d^{9/7}\varepsilon^{-1/4}$, $d^{13/10}\varepsilon^{-1/4}$, $d^{4/3}\varepsilon^{-1/4}$ — **not claimed as proved** | **`OPEN`** | [§6.3](#63-open-refinements) |
| — | Refutations | Cand. I $(5/8, 5/8)$ & $(9/14, 9/14)$; Cand. III $\theta > 1/5$; naive $v_{P_T}$ | Parseval $+1/16$ blowup (`84.8` at $d=10^{40}$); Karp $+3/28$; `adj_0R_up` $(5\theta-1)/2$; $\sqrt{M_1 d}$ | **`REFUTED`** | [§6.4](#64-refuted-candidates) |

### 1.3 Unified $(d, \varepsilon)$ Phase Diagram at $\varepsilon = d^{-a}$

The table reports the exact exponent of $d$ in lower and upper bounds on $Q_\varepsilon(\mathcal S_d)$ at $\varepsilon = d^{-a}$ ($a \ge 0$), stitched with [`14`](14-depth2-exact-d2-and-log-free-unrestricted.md) `ASB-52` ($Q_\varepsilon(\mathcal S_d) = \Omega(\delta^{3/2} d)$, exponent $1$ for $\varepsilon$ bounded away from $\frac{1}{2}$):

| $a$ ($\varepsilon = d^{-a}$) | [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) `ASB-28` + `ASB-52` | [`13`](13-unrestricted-multi-unitary-joint-bounds.md) `ASB-46` + `ASB-52` | **Cor. 2A (`ASB-83`, single-oracle)** | Gain over `ASB-46` | **Thm. 1 (`ASB-82`, $K$-oracle $(d,d)$)** | Ref. $\varepsilon^{-1/2}$ line$^\dagger$ ($a/2$) | [`02`](02-optimized-pbt-upper-bound.md) dPBT UB ($2 + a/2$) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $0$ (`0.0000`) | $1$ (`1.0000`) | $1$ (`1.0000`) | $1$ (`1.0000`) | $0$ | $1$ (`1.0000`) | `0.0000` | $2$ (`2.0000`) |
| $1$ (`1.0000`) | $1$ (`1.0000`) | $1$ (`1.0000`) | $1$ (`1.0000`) | $0$ | $1$ (`1.0000`) | `0.5000` | $5/2$ (`2.5000`) |
| $10/9$ (`1.1111`) | $1$ (`1.0000`) | $19/18$ (`1.0556`) | **$10/9$** (`1.1111`) | **$+1/18$** | **$10/9$** (`1.1111`) | `0.5556` | $23/9$ (`2.5556`) |
| $3/2$ (`1.5000`) | $1$ (`1.0000`) | $5/4$ (`1.2500`) | **$47/36$** (`1.3056`) | **$+1/18$** | **$3/2$** (`1.5000`) | `0.7500` | $11/4$ (`2.7500`) |
| $2$ (`2.0000`) | $1$ (`1.0000`) | $3/2$ (`1.5000`) | **$14/9$** (`1.5556`) | **$+1/18$** | **$2$** (`2.0000`, hits $d^2$!) | `1.0000` | $3$ (`3.0000`) |
| $5/2$ (`2.5000`) | $5/4$ (`1.2500`) | $7/4$ (`1.7500`) | **$65/36$** (`1.8056`) | **$+1/18$** | **$17/8$** (`2.1250`) | `1.2500` | $13/4$ (`3.2500`) |
| $26/9$ (`2.8889`) | $13/9$ (`1.4444`) | $35/18$ (`1.9444`) | **$2$** (`2.0000`, hits $d^2$!) | **$+1/18$** | **$20/9$** (`2.2222`) | `1.4444` | $31/9$ (`3.4444`) |
| $3$ (`3.0000`) | $3/2$ (`1.5000`) | $2$ (`2.0000`) | **$73/36$** (`2.0278`) | **$+1/36$** | **$9/4$** (`2.2500`) | `1.5000` | $7/2$ (`3.5000`) |
| $4$ (`4.0000`) | $2$ (`2.0000`) | $9/4$ (`2.2500`) | **$41/18$** (`2.2778`) | **$+1/36$** | **$5/2$** (`2.5000`) | `2.0000` | $4$ (`4.0000`) |
| $46/9$ (`5.1111`) | $41/18$ (`2.2778`) | $91/36$ (`2.5278`) | **$23/9$** (`2.5556`) | **$+1/36$** | **$25/9$** (`2.7778`) | `2.5556` | $41/9$ (`4.5556`) |
| $6$ (`6.0000`) | $5/2$ (`2.5000`) | $11/4$ (`2.7500`) | **$25/9$** (`2.7778`) | **$+1/36$** | **$3$** (`3.0000`) | `3.0000` | $5$ (`5.0000`) |
| $8$ (`8.0000`) | $3$ (`3.0000`) | $13/4$ (`3.2500`) | **$59/18$** (`3.2778`) | **$+1/36$** | **$7/2$** (`3.5000`) | `4.0000` | $6$ (`6.0000`) |

$^\dagger$ *Precision-regime note:* For general two-sided `QC-CC`, the committed fixed-$d$ precision lower bounds [`05`](05-precision-and-joint-lower-bounds.md) (`ASB-14`) and [`16`](16-qubit-riesz-bernstein-and-either-unitary-cube-root.md) (`ASB-58`) give $MN = \Omega(\varepsilon^{-1/2})$, i.e. $Q_\varepsilon(\mathcal S_d) = \Omega(\varepsilon^{-1/4})$ (strictly below $d^{23/18}\varepsilon^{-1/4}$ for all $\varepsilon > 0$); the steeper $\Omega(\varepsilon^{-1/2})$ line holds for **single-slot** $M = 1$ (`QC-CC(1, N)`) and in the intermediate range of [`05`](05-precision-and-joint-lower-bounds.md) `ASB-16` / [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md) `ASB-28` ($\min(\varepsilon^{-1/2}, d\,\varepsilon^{-1/4})$). Its exact algebraic crossover with $d^{23/18}\varepsilon^{-1/4}$ is at $a = 46/9 \approx 5.1111$ ($\varepsilon = d^{-46/9}$), and with Theorem 1's $d^{3/2}\varepsilon^{-1/4}$ at $a = 6$ ($\varepsilon = d^{-6}$).

---

<a id="2-preliminaries-and-foundations"></a>
## 2. Preliminaries, Dynamic-Order Wechsler Combs, and Committed Foundations

### 2.1 Registers, Vectorization, and Wire Projectors

Let $d \ge 2$, $d_a := d^2 - 1$, $|\Phi^+\rangle := \frac{1}{\sqrt{d}}\sum_{p=0}^{d-1}|p, p\rangle$, $\Pi_{\Phi^+} := |\Phi^+\rangle\langle\Phi^+|$, and $P_{\mathrm{adj}} := I_{d^2} - \Pi_{\Phi^+}$. For $V \in M_d(\mathbb C)$, write $\mathring V := V - \frac{\operatorname{Tr} V}{d} I_d$ for its traceless part and $|V\rangle := (I_d \otimes V)|\Phi^+\rangle = \frac{1}{\sqrt{d}}\sum_{p,q} V_{qp}|p, q\rangle$, normalized so that $\langle V | W \rangle = \frac{1}{d}\operatorname{Tr}(V^\dagger W)$. Throughout, $\|\cdot\|_{\mathrm{op}}$ denotes the spectral (operator) norm, $\|\cdot\|_F$ the Hilbert–Schmidt norm, $\|\cdot\|_1$ the trace norm (and for matrices $E$, the induced $\ell_1$ maximum column-sum norm $\|E\|_1 := \max_j \sum_i |E_{ij}|$), and for a block row $\mathbf T = [T_p]_p$, $\|\mathbf T\|_{\mathrm{row}} := \|\sum_p T_p T_p^\dagger\|_{\mathrm{op}}^{1/2}$.

For any Hermitian-symmetric trace-orthonormal family $\{q_u\}_{u=1}^D \subset \mathfrak{su}(d)$ ($\frac{1}{d}\operatorname{Tr}(q_u^\dagger q_v) = \delta_{uv}$, $\operatorname{span}\{q_u\} = \operatorname{span}\{q_u^\dagger\}$) acting on a $d$-dimensional wire $w$, define the completely bounded orthogonal superoperators:
$$\mathcal P_w(Z) := \frac{I_w}{d}\otimes\operatorname{Tr}_w[Z], \qquad \mathcal P_R^w(Z) := \frac{1}{d}\sum_{u=1}^D q_u^w\otimes\operatorname{Tr}_w\!\big[(q_u^\dagger)^w Z\big], \qquad \mathcal Q_R^w(Z) := Z - \mathcal P_w(Z) - \mathcal P_R^w(Z), \tag{2.1}$$
and the identity-preserving complement $\widetilde{\mathcal Q}_R^w(Z) := Z - \mathcal P_R^w(Z)$. Because $\operatorname{span}\{q_u\}$ is adjoint-closed, $\mathcal P_R^w$, $\mathcal Q_R^w$, and $\widetilde{\mathcal Q}_R^w$ all preserve Hermiticity and commute with analogous projectors on any disjoint wire $w' \ne w$.

### 2.2 Dynamic-Order Adaptive Wechsler Combs (`QC-CC`) and Martingale Orthogonality

We probe a dynamic-order adaptive quantum circuit with classical control (`QC-CC`, Wechsler et al. 2021) $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ on the fixed maximally entangled probe state $\rho_{\mathrm{probe}} := |\Phi^+_{P_C F_C'}\rangle\langle\Phi^+_{P_C F_C'}| \otimes |\Phi^+_{P_T F_T'}\rangle\langle\Phi^+_{P_T F_T'}|$ (tracing against the normalized Choi state $J_{\mathrm{state}}(\mathcal S_d[A, B])$ with control wires $P_C, F_C$ and target wires $P_T, F_T$). Single-probe full-control half trace distance is
$$\delta_{\mathrm{full}}(\mathcal Q; A, B) \;:=\; \frac{1}{2}\big\|(\mathcal Q[A, B] - \mathcal S_d[A, B])\otimes \mathcal I_{F_C' F_T'}(\rho_{\mathrm{probe}})\big\|_1 \;\le\; \frac{1}{2}\|\mathcal Q[A, B] - \mathcal S_d[A, B]\|_\diamond. \tag{2.2}$$

On $L = K_A + K_B$ active oracle slots, a normalized dynamic-order Wechsler comb decomposes over all slot permutations $\tau \in S_L$ as $\hat W = \sum_{\tau \in S_L} \hat W^{(\tau)}$ with $\hat W^{(\tau)} \succeq 0$, $\sum_{\tau \in S_L}\operatorname{Tr}[\hat W^{(\tau)}] = 1$, and exact **prefix causality**: for every $s \in \{1, \dots, L\}$ and every prefix $\sigma = (\tau_1, \dots, \tau_s)$,
$$\sum_{\tau : \tau_{\le s} = \sigma} \operatorname{Tr}_{\tau_{s+1}\dots\tau_L}\!\big[\hat W^{(\tau)}\big] \;=\; \frac{I_{\tau_{s, O}}}{d} \otimes \widetilde W^{(\sigma)}_{\setminus \tau_{s, O}}. \tag{2.3}$$
Consequently, any collection of Hermitian operators $M^{(\tau)} = \sum_{s=1}^L D_{\tau_{\le s}}$ such that each $D_\sigma$ is **prefix-measurable** (depends only on $\sigma = (\tau_1, \dots, \tau_s)$, acts trivially on all slots outside $\sigma$) and satisfies $\operatorname{Tr}_{\tau_{s, O}}[D_\sigma] = 0$ obeys:
1. **Exact dynamic-order causality:** $\sum_{\tau \in S_L} \operatorname{Tr}[M^{(\tau)} \hat W^{(\tau)}] = 0$.
2. **Exact martingale variance orthogonality:** For any prefix-independent projector $\Pi$ acting on wires disjoint from all $\tau_{s, O}$ (in particular $\Pi = I$, $\Pi = \Pi_0$, or $\Pi = \Pi_{0R}$ acting only on $P_T$), cross-terms $s < s'$ vanish via $\operatorname{Tr}_{\tau_{s', O}}[\Pi D_{\tau_{\le s}} D_{\tau_{\le s'}} \Pi] = \Pi D_{\tau_{\le s}}\operatorname{Tr}_{\tau_{s', O}}[D_{\tau_{\le s'}}]\Pi = 0$, hence
   $$\sum_{\tau \in S_L}\operatorname{Tr}\!\big[\Pi (M^{(\tau)})^2 \Pi\, \hat W^{(\tau)}\big] \;=\; \sum_{s=1}^L \sum_{|\sigma| = s}\operatorname{Tr}\!\left[\frac{1}{d}\operatorname{Tr}_{\sigma_{s, O}}\!\big[\Pi D_\sigma^2 \Pi\big]\,\widetilde W^{(\sigma)}_{\setminus \sigma_{s, O}}\right]. \tag{2.4}$$

### 2.3 Committed Foundations Used

We invoke only fully verified, already-committed results from this repository:
- [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) (`ASB-14`): exact rational $\mathbb Q$ precision certificate at $d = 2$ (backing `ASB-28` at $d = 2$).
- [`08-zero-cutoff-joint-and-resolvent-bounds.md`](08-zero-cutoff-joint-and-resolvent-bounds.md#corollary-b-1) (`ASB-28`, Corollary B.1): general real-dilution lower bound $\lambda\mu \le C(\frac{\sqrt\varepsilon}{d^2} + \frac{\sqrt{\lambda\varepsilon}}{d} + \frac{\sqrt{\mu\varepsilon}}{d} + \varepsilon)$ for all $d \ge 2$, $\lambda, \mu \in [0, 1]$, and $\varepsilon \in (0, \frac{1}{2})$ (backed by 4-unitary pinched mixtures for odd $3 \le d \le 15$).
- [`12-kerov-young-resolvent-and-qcc1n-d95.md`](12-kerov-young-resolvent-and-qcc1n-d95.md) (`ASB-42`, `ASB-44`):
  - [Lemma 2.1](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-1)(1)–(3): multi-copy Haar-$\mathrm{SU}(d)$ twirl lower bound and tail absorption $\mathbb E_{V_S}[\mathbf 1_{\mathcal B}\langle\Phi_{V_S}|\hat Y|\Phi_{V_S}\rangle] \le \sqrt{\mathbb P(\mathcal B)}\, 3^{K_1/2} e^{\Phi(\mathbf n)/2}\operatorname{Tr}[\hat Y \tilde\Lambda]$, with exact collision entropy $\Phi(\mathbf n) := \sum_{b \in R_B} 2\, n_b \ln(4 n_b)$.
  - [Lemma 2.2](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-2): symmetric $\mathrm{SU}(d)$ Gram concentration (including the transpose-overlap matrix $H_V^\circ$) and the operator frame bound $\sum_{u=1}^{2|R|} q_u q_u^\dagger \preceq 12|R|\, I_d$ in trace-average normalization $\frac{1}{d}\operatorname{Tr}(q_u^\dagger q_v) = \delta_{uv}$.
  - [Lemma 5.3](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-5-3): fixed-size random-subset-$T$ Bayes swap ($\mathbb P(b \in T \mid \mathbf s_B) \ge \frac{1}{5}$ for $K \ge 4$) and univariate Bernstein bad-string tails.
- [`13-unrestricted-multi-unitary-joint-bounds.md`](13-unrestricted-multi-unitary-joint-bounds.md) (`ASB-46`, `ASB-48`): Theorem 1 & Corollary 1A ($Q_\varepsilon(\mathcal S_d) \ge c_{13}\min(\varepsilon^{-1}, d^{1/2}\varepsilon^{-1/2}, d^{5/4}\varepsilon^{-1/4})$ for all $d \ge 2, \varepsilon \in (0, \frac{1}{2})$), [Lemma 3.2](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-2) (single-probe $\Pi_{\Phi^-}$ signal and Schur-complement oblique weights), [Lemma 3.4](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-4) (2-line Cauchy–Schwarz $(V_S, V_S)$ signal lower bound preserving non-commuting $P_{\mathrm{adj}}$), [Lemma 3.5](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-5) (Case (iii) $a = f$ locking), and Proposition 4.1 (two-sided base-witness two-stage Bell monogamy & variance).
- [`14-depth2-exact-d2-and-log-free-unrestricted.md`](14-depth2-exact-d2-and-log-free-unrestricted.md) (`ASB-52`, Theorem 4 / Corollary 4a): log-free, Bisio-free unrestricted bound $Q_\varepsilon(\mathcal S_d) = \Omega(\delta^{3/2} d)$.

---

<a id="3-lemma-3-1-two-sided-gram"></a>
## 3. Log-Free Two-Sided Haar Gram Concentration: Lemma 3.1 (**ASB-81**)

Standard matrix-Bernstein concentration on the two-sided product dictionary $\{\mathring U_i \mathring V_j,\, \mathring V_j \mathring U_i\}$ yields an $O(\sqrt{\ln d})$ dimension penalty and an $e^{-cd}$ error floor. Conditioning on an operator-norm event for $\vec V$ first and then invoking log-Sobolev concentration on $\mathrm{SU}(d)^{r_A}$ removes **both** simultaneously.

<a id="lemma-3-1"></a>
> **Lemma 3.1 (`ASB-81` — Log-Free Two-Sided $\mathrm{SU}(d)$ Product Gram Concentration) [`PROVED`].**
> *Define the exact constants (with strict 100-digit directional roundings in Table 3.1):*
> $$c_1^{\mathrm{ex}} := \frac{30^2}{24} - 4.1\ln 13, \qquad c_{2,\mathrm{raw}}^{\mathrm{ex}} := \frac{(1/64)^2}{12\cdot 122^2}, \qquad c_{0,\mathrm{gram}}^{\mathrm{ex}} := \frac{c_{2,\mathrm{raw}}^{\mathrm{ex}}}{8\ln 33}, \qquad d_{0,\mathrm{gram}} := \left\lceil\frac{2 c_1^{\mathrm{ex}}}{c_{2,\mathrm{raw}}^{\mathrm{ex}}}\right\rceil = \mathbf{39{,}481{,}393{,}588}.$$
> *In particular, the strict floors $c_1 := \mathbf{26.983707} < c_1^{\mathrm{ex}}$ ($c_1 > 24$) and $c_{0,\mathrm{gram}} := \mathbf{4.886688\times 10^{-11}} < c_{0,\mathrm{gram}}^{\mathrm{ex}}$, together with the clean safe threshold $d_0 := \mathbf{4\times 10^{10}} > d_{0,\mathrm{gram}}$, are valid. For **every** integer $d \ge d_{0,\mathrm{gram}}$ and all integers $r_A, r_B \ge 1$ satisfying*
> $$r_B \;\le\; 0.05\, d \qquad\text{and}\qquad r_A r_B \;\le\; c_{0,\mathrm{gram}}\, d^2, \tag{3.1}$$
> *draw $U_1, \dots, U_{r_A}, V_1, \dots, V_{r_B} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(\mathrm{SU}(d))$ and let $G_{\mathrm{all}}$ be the $(1 + r_A + r_B + 2 r_A r_B) \times (1 + r_A + r_B + 2 r_A r_B)$ Gram matrix under $\langle X, Y\rangle := \frac{1}{d}\operatorname{Tr}(X^\dagger Y)$ of the 5-block dictionary*
> $$\mathcal D \;:=\; \{I_d\} \;\cup\; \{\mathring U_i\}_{i=1}^{r_A} \;\cup\; \{\mathring V_j\}_{j=1}^{r_B} \;\cup\; \{\mathring U_i \mathring V_j\}_{i,j} \;\cup\; \{\mathring V_j \mathring U_i\}_{i,j}.$$
> *Let $\mathcal E_{\mathrm{all}}$ be the event that $\|G_{\mathrm{all}} - I\|_{\mathrm{op}} \le \frac{1}{4}$, $\|H_V^\circ\|_{\mathrm{op}} \le \frac{1}{4}$ (transpose Gram matrix of [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-2) Lemma 2.2), and $\max_{j \in [r_B]} \frac{|\operatorname{Tr} V_j|}{d} \le \frac{1}{4}$. Then*
> $$\mathbb P(\mathcal E_{\mathrm{all}}^c) \;\le\; 20\, e^{-c_1 d} \qquad (\forall\, d \ge d_{0,\mathrm{gram}}). \tag{3.2}$$
> *Moreover, for any string multiplicity vector $\mathbf n$ on $[r_A]\sqcup[r_B]$ with active count $K_A' + K_B' \le 16 c_K d$ ($c_K \le 6.99048\times 10^{-6}$) and exact collision entropy $\Phi(\mathbf n) := \sum_{b : n_b \ge 2} 2\, n_b \ln(4 n_b) \le \frac{c_1}{4} d$, combining (3.2) with [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-1) Lemma 2.1(3) (via Fubini + Jensen over all unqueried unitaries outside $\operatorname{supp}(\mathbf n)$) yields*
> $$\sqrt{\mathbb P(\mathcal E_{\mathrm{all}}^c)}\, e^{\Phi(\mathbf n)/2}\, 3^{(K_A' + K_B')/2} \;\le\; \sqrt{20}\, e^{-10.1188\, d} \;<\; \sqrt{20}\, e^{-6.74\, d}, \tag{3.3}$$
> *and when $\Phi(\mathbf n) = 0$ (as in Theorem 1, $K_A' + K_B' \le 2 c_K d$), the exponent tightens to $\le \sqrt{20}\, e^{-13.4918\, d}$.*

#### Table 3.1 — Exact 100-Digit Constants for Lemma 3.1 (Strict Directional Roundings)

| Quantity | Formula | Exact 100-Digit Value (truncated preview) | Direction | Certified Constant |
| :--- | :--- | :--- | :---: | :---: |
| $c_1$ | $\frac{900}{24} - 4.1\ln 13$ | `26.983707634407699382...` | `floor` | **`26.983707`** |
| $c_{2,\mathrm{raw}}$ | $(1/64)^2 / (12\cdot 122^2)$ | `1.3669075573322583535e-9` | `floor` | **`1.3669075573e-9`** |
| $c_{0,\mathrm{gram}}$ | $c_{2,\mathrm{raw}} / (8\ln 33)$ | `4.8866888362989830983e-11` | `floor` | **`4.886688e-11`** |
| $\sqrt{c_{0,\mathrm{gram}}}$ | Theorem 1 cap $c_K$ | `6.9904855598870834791e-6` | `floor` | **`6.99048e-6`** *(slack $-7.77\times 10^{-17}$)* |
| $d_{0,\mathrm{gram}}$ | $\lceil 2 c_1^{\mathrm{ex}} / c_{2,\mathrm{raw}}^{\mathrm{ex}}\rceil$ | `ceil(39,481,393,587.53825...)` | `ceil` | **`39,481,393,588`** *(safe `4e10`)* |
| $H_V^\circ$ threshold ($\eta_V = \frac{1}{64}$) | with $\frac{1}{2}$-net factor $\eta_V/48$ | `1.221...e10` *(only `4.77e7` at $\eta_H = \frac{1}{4}$)* | `ceil` | **`1.222e10`** *($< d_{0,\mathrm{gram}}$)* |
| Tail rate (with $\Phi \le \frac{c_1}{4} d$) | $\frac{c_1}{2} - \frac{c_1}{8} - 8 c_K \ln 3$ | `10.11882892...` (`T1`) / `10.11887664...` (`T2`) | `floor` | **`10.1188`** |
| Tail rate ($\Phi = 0$, $2 c_K d$) | $\frac{c_1}{2} - c_K \ln 3$ | `13.49184613...` (`T1`) / `13.49185210...` (`T2`) | `floor` | **`13.4918`** |

**Proof of Lemma 3.1.** By Meckes's log-Sobolev concentration theorem on $\mathrm{SU}(d)^m$ equipped with the Hilbert–Schmidt metric $\big(\sum_{i=1}^m \|W_i - W_i'\|_F^2\big)^{1/2}$ (Meckes 2019, Thm. 5.17), the Ricci curvature obeys $\mathrm{Ric} = \frac{d}{2} g_{\mathrm{HS}}$, giving log-Sobolev constant $C_{\mathrm{LSI}} = 4/d$; since chordal HS distance is at most geodesic distance, Bakry–Émery + Herbst gives $2\exp(-d t^2/(4 L^2)) \le 2\exp(-d t^2/(12 L^2))$ (the constant `12` is $3\times$ conservative) for every $d \ge 2$, $m \ge 1$, $t > 0$, and every real-valued $L$-Lipschitz function $f: \mathrm{SU}(d)^m \to \mathbb R$:
$$\mathbb P\big(|f - \mathbb E f| \ge t\big) \;\le\; 2\exp\!\left(-\frac{d\, t^2}{12\, L^2}\right). \tag{3.4}$$

1. **Operator-norm control of $V$-combinations (event $\mathcal E_V$, zero $r_A$ net).** Define
   $$K_V := \sup_{\|u\| = \|v\| = \|c\|_2 = 1} \Big|\Big\langle u \Big| \sum_{j=1}^{r_B} c_j V_j \Big| v\Big\rangle\Big|, \qquad K_V^\circ := \sup_{\|c\|_2 = 1}\Big\|\sum_{j=1}^{r_B} c_j \mathring V_j\Big\|_{\mathrm{op}}.$$
   For fixed unit $(u, v, c) \in S^{2d-1} \times S^{2d-1} \times S^{2r_B - 1}$, $h_{u,v,c}(\vec V) := \langle u|\sum_{j=1}^{r_B} c_j V_j|v\rangle$ has mean $0$ and is $1$-Lipschitz in HS norm by Cauchy–Schwarz: $|\sum_j c_j \langle u|(V_j - V_j')|v\rangle| \le \|c\|_2 (\sum_j \|V_j - V_j'\|_F^2)^{1/2}$. Applying (3.4) to $\operatorname{Re}(h_{u,v,c})$ and $\operatorname{Im}(h_{u,v,c})$ at threshold $t_V/\sqrt{2}$ with $t_V := 30$ yields $\mathbb P(|h_{u,v,c}| \ge t_V) \le 4\exp(-d t_V^2 / 24)$. Pick a $\frac{1}{6}$-net $\mathcal N$ of $S^{2d-1} \times S^{2d-1} \times S^{2r_B - 1}$ with $|\mathcal N| \le (1 + 2/(1/6))^{4d + 2r_B} = 13^{4d + 2r_B} \le 13^{4.1 d}$ (since $r_B \le 0.05\, d$). For an attaining triple $(u^*, v^*, c^*)$ and nearest net point $(u_0, v_0, c_0) \in \mathcal N$, unit-sphere trilinear telescoping stays strictly on the unit sphere (zero quadratic $\varepsilon^2$ inflation!):
   $$|h(u^*, v^*, c^*) - h(u_0, v_0, c_0)| \;\le\; |h(u^*-u_0, v^*, c^*)| + |h(u_0, v^*-v_0, c^*)| + |h(u_0, v_0, c^*-c_0)| \;\le\; 3\cdot\tfrac{1}{6}\, K_V = \tfrac{1}{2} K_V,$$
   hence $\max_{\mathcal N}|h| \le t_V \implies K_V \le 2 t_V = 60$, so $\mathbb P(K_V > 60) \le 4\exp(-c_1^{\mathrm{ex}} d)$.

   Intersect $\{K_V \le 60\}$ with:
   - the normalized trace-vector bound $\|\mathbf t_V\|_2 \le \mathbf{\frac{1}{4}}$ where $t_{V,j} := \frac{\operatorname{Tr} V_j}{d}$ (which implies $\max_j |\operatorname{Tr} V_j|/d \le \frac{1}{4}$; its failure probability is $\le 2 e^{-c' d^2}$ with $c' \gg c_{2,\mathrm{raw}}/2$);
   - [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-2) Lemma 2.2 on $\vec V$ at $\eta_V = \frac{1}{64}$ ($\|G_V^\circ - I\|_{\mathrm{op}} \le \frac{1}{64}$ and $\|H_V^\circ\|_{\mathrm{op}} \le \frac{1}{64} < \frac{1}{4}$; the $H_V^\circ$ net threshold with $\frac{1}{2}$-net factor $\eta_V/48$ is $1.222\times 10^{10} < d_{0,\mathrm{gram}}$, and note $\eta_H = \frac{1}{4}$ already suffices at $d \ge 4.77\times 10^7$);
   - the analogous single-side bound $\|G_U^\circ - I\|_{\mathrm{op}} \le \frac{1}{64}$ and $\|\mathbf t_U\|_2 \le \frac{1}{4}$ on $\vec U$ (no $H_U^\circ$ is needed; $g_a(\vec U) = \frac{1}{\sqrt d}\|\sum_i a_i \mathring U_i\|_F$ is $1/\sqrt{d}$-Lipschitz with rate $3.255\times 10^{-6} \gg c_{2,\mathrm{raw}}/2 = 6.835\times 10^{-10}$, and $r_A \le r_A r_B \le c_{0,\mathrm{gram}} d^2$).

   On $\mathcal E_V$, for every unit $c \in \mathbb C^{r_B}$,
   $$\Big\|\sum_{j=1}^{r_B} c_j \mathring V_j\Big\|_{\mathrm{op}} \;\le\; \Big\|\sum_{j=1}^{r_B} c_j V_j\Big\|_{\mathrm{op}} + \Big|\sum_{j=1}^{r_B} c_j t_{V,j}\Big| \;\le\; 60 + \frac{1}{4} = 60.25 \;<\; 61 =: C_V.$$

2. **Conditional product-Gram concentration on $\mathrm{SU}(d)^{r_A}$ (zero $r_A$ Lipschitz loss).** Condition on any fixed $\vec V \in \mathcal E_V$. For unit vectors $x, y \in \mathbb C^{r_A \times r_B}$ ($\sum_{i=1}^{r_A}\|x_i\|_2^2 = \sum_{i=1}^{r_A}\|y_i\|_2^2 = 1$), put $X_i := \sum_{j=1}^{r_B} x_{ij}\mathring V_j$, $Y_i := \sum_{j=1}^{r_B} y_{ij}\mathring V_j$, $A(\vec U) := \sum_{i=1}^{r_A}\mathring U_i X_i$, and $B(\vec U) := \sum_{i=1}^{r_A} Y_i \mathring U_i$. Then $\|X_i\|_{\mathrm{op}} \le C_V\|x_i\|_2$ and $\|Y_i\|_{\mathrm{op}} \le C_V\|y_i\|_2$. Because centering $U_i \mapsto \mathring U_i$ is an orthogonal HS projection ($\|\mathring\Delta_i\|_F \le \|\Delta_i\|_F$ for $\Delta_i := U_i - U_i'$), each real-valued norm
   $$f_k(\vec U) := \frac{1}{\sqrt{d}}\big\|A(\vec U) + i^k B(\vec U)\big\|_F \qquad (k \in \{0, 1, 2, 3\})$$
   (and analogously $g_x(\vec U) := \frac{1}{\sqrt d}\|A(\vec U)\|_F$, $g_y'(\vec U) := \frac{1}{\sqrt d}\|B(\vec U)\|_F$) satisfies, by Cauchy–Schwarz over $i \in [r_A]$,
   $$\big|f_k(\vec U) - f_k(\vec U')\big| \;\le\; \frac{1}{\sqrt{d}}\sum_{i=1}^{r_A}\big(\|X_i\|_{\mathrm{op}} + \|Y_i\|_{\mathrm{op}}\big)\|\Delta_i\|_F \;\le\; \frac{2 C_V}{\sqrt{d}}\Big(\sum_{i=1}^{r_A}\|\Delta_i\|_F^2\Big)^{1/2} \;=\; \frac{L_c}{\sqrt{d}}\|\vec U - \vec U'\|_F,$$
   with $L_c := 2 C_V = 122$ completely independent of $r_A$ and $r_B$.

3. **Exact Schur-lemma means, variances, and $(\mathring U\mathring V, \mathring V\mathring U)$ blocks.** Using $\mathbb E_U[\mathring U^\dagger \mathring U] = \frac{d_a}{d^2} I_d$ and independence across $i$:
   $$\mathbb E_{\vec U}[g_x^2] \;=\; \frac{d_a}{d^2}\sum_{i=1}^{r_A} x_i^\dagger G_V^\circ x_i \;\in\; \left[\frac{d_a}{d^2}\!\left(1 - \frac{1}{64}\right),\; 1 + \frac{1}{64}\right],$$
   and identically for $g_y'^2$. For the cross-block $\frac{1}{d}\operatorname{Tr}(A^\dagger B)$, expanding $\mathring U_i = U_i - \frac{\operatorname{Tr} U_i}{d} I_d$ and invoking $\mathbb E_U[U^\dagger \mathring V_{j'} U] = \frac{\operatorname{Tr}\mathring V_{j'}}{d} I_d = 0$ and $\mathbb E_U[(\operatorname{Tr} U^*)\operatorname{Tr}(M U)] = \frac{1}{d}\operatorname{Tr}(M)$ gives
   $$\mathbb E_U\!\big[\operatorname{Tr}(\mathring V_j^\dagger \mathring U^\dagger \mathring V_{j'} \mathring U)\big] \;=\; 0 - \frac{1}{d^2}\operatorname{Tr}(\mathring V_j^\dagger \mathring V_{j'}) - \frac{1}{d^2}\operatorname{Tr}(\mathring V_j^\dagger \mathring V_{j'}) + \frac{1}{d^2}\operatorname{Tr}(\mathring V_j^\dagger \mathring V_{j'}) \;=\; -\frac{1}{d^2}\operatorname{Tr}(\mathring V_j^\dagger \mathring V_{j'}),$$
   so $|\mathbb E_{\vec U}[\frac{1}{d}\operatorname{Tr}(A^\dagger B)]| = \frac{1}{d^2}|\sum_i x_i^\dagger G_V^\circ y_i| \le \frac{65}{64 d^2} < \frac{2}{d^2}$. By (3.4), $\operatorname{Var}(f_k) = \mathbb E[f_k^2] - (\mathbb E f_k)^2 \le \frac{24 L_c^2}{d^2} \approx \frac{3.57\times 10^5}{d^2}$ (negligible for $d \ge d_{0,\mathrm{gram}}$!). Setting $\eta := \frac{1}{64}$ and union-bounding over a $\frac{1}{16}$-net of $S^{2r_A r_B - 1} \times S^{2r_A r_B - 1}$ of size $\le 33^{4 r_A r_B} \le \exp(4 c_{0,\mathrm{gram}} d^2 \ln 33)$ gives conditional failure probability
   $$\le\; 8\cdot 33^{4 r_A r_B}\exp\!\left(-\frac{d^2\eta^2}{12 L_c^2}\right) \;=\; 8\exp\!\left(-\frac{c_{2,\mathrm{raw}}^{\mathrm{ex}}}{2} d^2\right) \;\le\; 8\, e^{-c_1^{\mathrm{ex}} d} \qquad (\forall\, d \ge d_{0,\mathrm{gram}}),$$
   since $4 c_{0,\mathrm{gram}}^{\mathrm{ex}}\ln 33 = c_{2,\mathrm{raw}}^{\mathrm{ex}}/2$. Polarizing $\frac{1}{d}\operatorname{Tr}(A^\dagger B) = \frac{1}{4}\sum_{k=0}^3 i^{-k} f_k^2$ bounds the $(\mathring U\mathring V, \mathring V\mathring U)$ cross-block.

4. **All 15 upper-triangular blocks, center invariance, Lipschitz constants, and union bound.** The remaining off-diagonal blocks pairing $\{I_d, \mathring U_i, \mathring V_j\}$ with $\{\mathring U_i\mathring V_j, \mathring V_j\mathring U_i\}$ (and among themselves) all have exact mean $0$, verified using $\operatorname{Tr}(\mathring V_j) = 0$ and left-multiplication invariance under the **center element $e^{2\pi i/d} I_d \in Z(\mathrm{SU}(d))$** (which preserves $\det = 1$ for every $d \ge 2$!). Explicitly:
   - *Polarized $(\mathring U, \mathring U\mathring V)$ and $(\mathring U, \mathring V\mathring U)$:* For unit $a \in \mathbb C^{r_A}$, $\frac{1}{d}\operatorname{Tr}((\sum_i a_i \mathring U_i)^\dagger A(\vec U))$ has mean $\frac{d_a}{d^3}\sum_i a_i^*\operatorname{Tr}(X_i) = 0$. The polarized norms $h_k(\vec U) := \frac{1}{\sqrt d}\|\sum_i \mathring U_i(a_i I_d + i^k X_i)\|_F$ are globally **$\frac{1 + C_V}{\sqrt d} = \frac{62}{\sqrt d}$-Lipschitz** (note $62/\sqrt{d} < 122/\sqrt{d} = L_c/\sqrt{d}$!) over a net of size $\le 33^{2(r_A + r_A r_B)}$.
   - *Linear $(\mathring V, \mathring U\mathring V)$ and $(\mathring V, \mathring V\mathring U)$:* For unit $b \in \mathbb C^{r_B}$, $\frac{1}{d}\operatorname{Tr}((\sum_j b_j \mathring V_j)^\dagger A(\vec U))$ is **linear** in $\vec U$ with Lipschitz constant $\frac{C_V}{\sqrt d}\sqrt{\|G_V^\circ\|_{\mathrm{op}}} \le \frac{C_V\sqrt{65/64}}{\sqrt d} < \frac{62}{\sqrt d}$; even after splitting into $\operatorname{Re}/\operatorname{Im}$ parts at threshold $\eta/\sqrt{2}$, $2\cdot 61^2\cdot\frac{65}{64} = 7558.28 < 14884 = 122^2$.
   - *Linear $(I_d, \mathring U\mathring V)$ and $(I_d, \mathring V\mathring U)$:* Linear in $\vec U$ with Lipschitz constant $\le C_V/\sqrt{d} = 61/\sqrt{d}$.

   Including all finite-$d$ variance shifts $\operatorname{Var}(f_k) \le 24 L_c^2 / d^2$ at $d = d_{0,\mathrm{gram}} = 39{,}481{,}393{,}588$, the 5 block-row sums of $\|G_{\mathrm{all}} - I\|_{\mathrm{op}}$ are strictly bounded by
   $$\mathrm{row}_1 = 0.03333, \qquad \mathrm{row}_2 = 0.13545, \qquad \mathrm{row}_3 = 0.06920, \qquad \mathrm{row}_4 = \mathrm{row}_5 = 0.19082 \;<\; 0.25.$$
   Summing the 56 $\exp(-\Omega(d^2))$ block-concentration events (58 if $G_V^\circ$ and $H_V^\circ$ are tallied separately) together with $4 e^{-c_1^{\mathrm{ex}} d}$ from $K_V > 60$: at $d = d_{0,\mathrm{gram}}$, $\frac{1}{2} c_{2,\mathrm{raw}}^{\mathrm{ex}} d^2 - c_1^{\mathrm{ex}} d = 12.4597\ldots > \ln(58/16) = 1.2879$, giving
   $$\mathbb P(\mathcal E_{\mathrm{all}}^c) \;\le\; \big(4 + 58\, e^{-12.4597}\big) e^{-c_1^{\mathrm{ex}} d} \;=\; 4.00023\, e^{-c_1^{\mathrm{ex}} d} \;\le\; 20\, e^{-c_1 d} \qquad (\forall\, d \ge d_{0,\mathrm{gram}}).$$

5. **Tail absorption (3.3) via Fubini + Jensen for unqueried unitaries.** Because $\mathcal E_{\mathrm{all}}$ depends on unqueried unitaries $W_{\mathrm{unq}}$ outside $\operatorname{supp}(\mathbf n)$, let $W_{\mathrm{q}}$ denote the queried unitaries in $\operatorname{supp}(\mathbf n)$ and define $p_{\mathrm{bad}}(W_{\mathrm{q}}) := \mathbb P_{W_{\mathrm{unq}}}(\mathcal E_{\mathrm{all}}^c \mid W_{\mathrm{q}})$. By Fubini's theorem, $\mathbb E_{W_{\mathrm{q}}, W_{\mathrm{unq}}}[\mathbf 1_{\mathcal E_{\mathrm{all}}^c} f(W_{\mathrm{q}})] = \mathbb E_{W_{\mathrm{q}}}[p_{\mathrm{bad}}(W_{\mathrm{q}}) f(W_{\mathrm{q}})]$. Applying Cauchy–Schwarz over $W_{\mathrm{q}}$ in [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-1) Lemma 2.1(3) and noting $p_{\mathrm{bad}}(W_{\mathrm{q}})^2 \le p_{\mathrm{bad}}(W_{\mathrm{q}})$ (equivalently applying Jensen's inequality $\mathbb E_{W_{\mathrm{unq}}}[\sqrt{\mathbb P_{W_{\mathrm{q}}}(\mathcal E_{\mathrm{all}}^c \mid W_{\mathrm{unq}})}] \le \sqrt{\mathbb P(\mathcal E_{\mathrm{all}}^c)}$ directly after conditioning on $W_{\mathrm{unq}}$!) replaces $\mathbf 1_{\mathcal E_{\mathrm{all}}^c}$ by $\sqrt{\mathbb P(\mathcal E_{\mathrm{all}}^c)} \le \sqrt{20}\, e^{-c_1 d / 2}$. Substituting $\Phi(\mathbf n) \le \frac{c_1}{4} d$ and $K_A' + K_B' \le 16 c_K d$ yields exponent $\frac{c_1}{2} - \frac{c_1}{8} - 8 c_K \ln 3 > 10.1188$ (and $\frac{c_1}{2} - c_K \ln 3 > 13.4918$ for $\Phi = 0$, $K_A' + K_B' \le 2 c_K d$). $\square$

---

<a id="4-theorem-1-k-oracle"></a>
## 4. Two-Sided $(c_K d, c_K d)$ $K$-Oracle Diluted Switch: Theorem 1 (**ASB-82**)

### 4.1 Model Definition and Formal Statement

Let $d \ge 2$, $K \ge 1$, and $\lambda, \mu \in [0, 1/K]$. In the **two-sided $K$-oracle diluted quantum switch** $R_{\lambda,\mu}^{(K, K)}$, an adversary specifies two $K$-tuples of channels $(A_1, \dots, A_K)$ and $(B_1, \dots, B_K)$ from the standard input class $\mathcal F_d^{(K)}$ (specifically, pure unitaries $A_i = \mathrm{Ad}_{U_i}, B_j = \mathrm{Ad}_{V_j}$ with $U_i, V_j \in \mathrm{SU}(d)$ for $d \ge 4\times 10^{10}$ and $d \in \{2\} \cup [16, 4\times 10^{10})$, and additionally including the 4-unitary pinched qubit embeddings of [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md#corollary-b-1) Corollary B.1 on slot pair $1$ for odd $3 \le d \le 15$). A dynamic-order comb $\mathcal Q \in \mathrm{QC\text{-}CC}(K, K)$ receives $\Lambda_{A, i} := (1 - \lambda)\mathcal I_d + \lambda A_i$ in its $i$-th $A$-slot and $\Lambda_{B, j} := (1 - \mu)\mathcal I_d + \mu B_j$ in its $j$-th $B$-slot ($i, j \in [K]$), and must simulate the linear switch mixture $\mathcal S_d[\bar\Lambda_A, \bar\Lambda_B]$, where
$$\bar\Lambda_A := (1 - K\lambda)\mathcal I_d + \lambda\sum_{i=1}^K A_i, \qquad \bar\Lambda_B := (1 - K\mu)\mathcal I_d + \mu\sum_{j=1}^K B_j,$$
to **worst-case single-probe full-control half trace distance** at most $\varepsilon$:
$$\delta_{\mathrm{full}}^{(K, K)}(\lambda, \mu) \;:=\; \inf_{\mathcal Q \in \mathrm{QC\text{-}CC}(K, K)}\;\sup_{(\vec A, \vec B) \in \mathcal F_d^{(K)}}\; \mathrm{TD}\!\Big(J_{\mathrm{state}}\big(\mathcal Q[\vec\Lambda_A, \vec\Lambda_B]\big),\; J_{\mathrm{state}}\big(\mathcal S_d[\bar\Lambda_A, \bar\Lambda_B]\big)\Big). \tag{4.1}$$
Define the **$K$-oracle two-sided diluted-switch query complexity** $Q_\varepsilon^{(d, d)}(\mathcal S_d)$ to be the infimum over integers $q \ge 1$ such that, with $K := \max(1, \min(q, \lfloor c_K d\rfloor))$, $\delta_{\mathrm{full}}^{(K, K)}(1/q, 1/q) \le \varepsilon$ (i.e., $q = 1/\lambda = 1/\mu$ is the inverse-dilution parameter on $\mathrm{QC\text{-}CC}(K, K)$).

> *Why worst-case single-probe error matters for $2 \le d < 4\times 10^{10}$:* For all $d \ge d_0 := 4\times 10^{10}$, our proof in Steps 1–6 bounds the **i.i.d. Haar average error** over $\mathrm{SU}(d)^K \times \mathrm{SU}(d)^K$ (a fortiori the worst-case error). For $d = 2$ at $K = 1$, however, the exact i.i.d. Haar base witness has signal $\mathrm{sig}_{\mathrm{base}} = 1/3$, which cancels completely after cross-block removal to $\mathrm{sig}_{\mathrm{tot}} = 0.000000$ ($\|H\|_{\mathrm{op}} = 1.34206$, residual $8.14\times 10^{-15}$). By contrast, under worst-case single-probe error over $\mathcal F_d^{(K)}$, setting $U_2 = \dots = U_K = V_2 = \dots = V_K = I_d \in \mathrm{SU}(d)$ bridges **all** $2 \le d < 4\times 10^{10}$ in one line with zero error inflation. (For $d = 3$ at $K = 1$, exact i.i.d. Haar already gives $\mathrm{sig}_{\mathrm{base}} = 49/72 \approx 0.680556$ and $\mathrm{sig}_{\mathrm{tot}} = 0.517987 > 0$; thus if one wishes to retain pure i.i.d. Haar-average error on $3 \le d < 4\times 10^{10}$, one may restrict $K = 1$ there or lower $c_K$ to $2.5\times 10^{-11}$.)

<a id="theorem-1"></a>
> **Theorem 1 (`ASB-82` — Optimal Two-Sided $(c_K d, c_K d)$ $K$-Oracle Lower Bound) [`PROVED`].**
> *Set $c_K := \mathbf{6.99048\times 10^{-6}}$ (strict floor of $\sqrt{c_{0,\mathrm{gram}}}$) and $d_0 := \mathbf{4\times 10^{10}}$. There exist universal constants $C, c_* > 0$ such that for **all** integers $d \ge 2$, **all** $1 \le K \le \max(1, \lfloor c_K d\rfloor)$, **all** $\lambda, \mu \in [0, 1/K]$, and **all** $\varepsilon \in (0, \frac{1}{2})$, every dynamic-order adaptive Wechsler comb $\mathcal Q \in \mathrm{QC\text{-}CC}(K, K)$ simulating $R_{\lambda,\mu}^{(K, K)}$ to worst-case single-probe full-control error $\le \varepsilon$ over $\mathcal F_d^{(K)}$ satisfies (**100% log-free, cutoff-free, Bisio-free, zero resolvents**):*
> $$\lambda\mu \;\le\; C\!\left(\frac{\sqrt{\varepsilon}}{d^2 K} + \frac{\sqrt{\lambda\varepsilon}}{d K} + \frac{\sqrt{\mu\varepsilon}}{d K} + \frac{\varepsilon}{K^2}\right). \tag{4.2}$$
> *Equivalently, $\delta_{\mathrm{full}}^{(K, K)}(\lambda, \mu) \ge c_*\min\!\big(K^2\lambda\mu,\; K^2 d^2\lambda\mu^2,\; K^2 d^2\lambda^2\mu,\; K^2 d^4\lambda^2\mu^2\big)$. At $K = \max(1, \lfloor c_K d\rfloor)$,*
> $$\delta_{\mathrm{full}}^{(K, K)}(\lambda, \mu) \;\ge\; c_*\min\!\big(d^2\lambda\mu,\; d^4\lambda\mu^2,\; d^4\lambda^2\mu,\; \mathbf{d^6\lambda^2\mu^2}\big), \tag{4.3}$$
> *and in inverse-dilution complexity,*
> $$Q_\varepsilon^{(d, d)}(\mathcal S_d) \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; \frac{d}{\sqrt{\varepsilon}},\;\; d^{3/2}\,\varepsilon^{-1/4}\right), \qquad\text{attaining } Q_{d^{-2}}^{(d, d)}(\mathcal S_d) = \Omega(d^2). \tag{4.4}$$
> *(Unbalanced padding remark: for arbitrary $1 \le K_A, K_B \le \lfloor c_K d\rfloor$, padding unused slots embeds $\mathrm{QC\text{-}CC}(K_A, K_B) \subseteq \mathrm{QC\text{-}CC}(K, K)$ with $K = \max(K_A, K_B)$; the 6-block contraction $\|E\|_1 < 0.24 < \frac{1}{2}$ holds for general unbalanced $(K_A, K_B)$ as well.)*

### 4.2 Complete Proof of Theorem 1

#### Step 0: Exact 1-Line Small-$d$ Bridging ($2 \le d < d_0 = 4\times 10^{10}$)

Suppose $2 \le d < d_0$ and $1 \le K \le \max(1, \lfloor c_K d\rfloor)$ (note $\lfloor c_K d\rfloor > 1$ on $[1/c_K, d_0) \approx [1.43\times 10^5, 4\times 10^{10})$, so we must handle general $K \le c_K d_0$, not merely $K = 1$). Fix the last $K - 1$ oracle pairs to the identity unitary:
$$U_2 = \dots = U_K = I_d \in \mathrm{SU}(d), \qquad V_2 = \dots = V_K = I_d \in \mathrm{SU}(d).$$
Then slots $2, \dots, K$ receive $\mathcal I_d$ identically (no queries required), and the target channel pair collapses **with exact $(\lambda, \mu)$ and zero error inflation** to
$$\bar\Lambda_A = (1 - \lambda)\mathcal I_d + \lambda A_1, \qquad \bar\Lambda_B = (1 - \mu)\mathcal I_d + \mu B_1.$$
*(Notice why fixing slots $2, \dots, K$ to $I_d$ is cleaner than feeding the same $(A_1, B_1)$ into all $K$ slots, which would change the target to $(A_{K\lambda}, B_{K\mu})$.)* Wrapping the remaining slot pair $(1, 1)$ with classical $\mathrm{Bern}(\lambda)$ and $\mathrm{Bern}(\mu)$ coins yields a valid $\mathrm{QC\text{-}CC}(1, 1)$ comb simulating $R_{\lambda,\mu}[A_1, B_1]$ to single-probe error $\le \varepsilon$ for every $(A_1, B_1)$ in the [`08`](08-zero-cutoff-joint-and-resolvent-bounds.md#corollary-b-1) Corollary B.1 family. By committed [`08-zero-cutoff-joint-and-resolvent-bounds.md`](08-zero-cutoff-joint-and-resolvent-bounds.md#corollary-b-1) Corollary B.1 (`ASB-28` — backed at $d = 2$ by [`05-precision-and-joint-lower-bounds.md`](05-precision-and-joint-lower-bounds.md) `ASB-14`'s exact rational certificate, and for odd $3 \le d \le 15$ by 4-unitary pinched mixtures), for **every** fixed $(\lambda, \mu) \in [0, 1/K]^2$ and $\varepsilon \in (0, \frac{1}{2})$,
$$\lambda\mu \;\le\; C_0\!\left(\frac{\sqrt\varepsilon}{d^2} + \frac{\sqrt{\lambda\varepsilon}}{d} + \frac{\sqrt{\mu\varepsilon}}{d} + \varepsilon\right).$$
Since $1 \le K \le c_K d_0$ implies $K^2 \le (c_K d_0)^2 = (279{,}619.2)^2 < 7.82\times 10^{10}$, multiplying $C_0$ by $K^2$ immediately proves (4.2) for all $2 \le d < d_0$ and all $1 \le K \le \max(1, \lfloor c_K d\rfloor)$.

#### Step 1: Canonical Adjoint Subspaces and Normalized Isometries ($d \ge d_0$)

Fix $d \ge d_0 = 4\times 10^{10}$ and draw $U_1, \dots, U_K, V_1, \dots, V_K \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(\mathrm{SU}(d))$. By [Lemma 3.1](#lemma-3-1) (with $r_A = r_B = K \le c_K d \ll 0.05\, d$, $r_A r_B \le c_K^2 d^2 < c_{0,\mathrm{gram}} d^2$, and $\Phi = 0$), condition on the good two-sided Gram event $\mathcal E_{\mathrm{all}}$ (tail contribution $\le \sqrt{20}\, e^{-13.4918\, d}$).

Fix any branch interleaving $\tau = (\tau_1, \dots, \tau_L) \in S_L$ with $L := K_A + K_B = 2K$; write $\mathrm{pos}(\tau_s) = s$ and $\mathrm{pos}(0) = 0$. Let $P_{\mathrm{all}} := [K_A] \times [K_B]$ be the $K^2$ switch pairs, and for each step $s \in [L]$, let $P_s := \{p = (i, j) \in P_{\mathrm{all}} : \max(\mathrm{pos}(A_i), \mathrm{pos}(B_j)) = s\}$ be the pairs born at step $s$ ($|P_s| \le K$). For $f \in \{0, \dots, d-1\}$, define the channel-averaged Choi-space isometries:
- **Identity sector $V_0$ (on $|+\rangle_{P_C}$):** $V_0(f) := \frac{1}{\sqrt{2d}} |f\rangle_{P_T} \otimes I_{\setminus P_T}$.
- **Single-oracle adjoint sectors $V_{A_i}, V_{B_j}$ (on $|+\rangle_{P_C}$):** $V_s(f) := \frac{1}{\sqrt{2 d_a}}(I_{P_T}\otimes P_{\mathrm{adj}}^s)\big(\sum_p |p, p, f\rangle_{P_T s_I s_O}\big)\otimes I_{\setminus\{P_T, s\}}$.
- **Switch signal sectors $S_{0,p}, S_{1,p}$ ($p = (i, j)$, on $|-\rangle_{P_C}$):**
  $$S_{0,p}(f) := \sqrt{\frac{d}{2 d_a^2}}\,(I_{P_T}\otimes P_{\mathrm{adj}}^{A_i}\otimes P_{\mathrm{adj}}^{B_j})\sum_{p',q'}|p', p', q', q', f\rangle_{P_T A_{i,I} A_{i,O} B_{j,I} B_{j,O}},$$
  $$S_{1,p}(f) := \sqrt{\frac{d}{2 d_a^2}}\,(I_{P_T}\otimes P_{\mathrm{adj}}^{A_i}\otimes P_{\mathrm{adj}}^{B_j})\sum_{p',q'}|p', q', f, p', q'\rangle_{P_T A_{i,I} A_{i,O} B_{j,I} B_{j,O}},$$
  and $S_{-,p}(f) := S_{0,p}(f) - S_{1,p}(f)$. Direct contraction verifies the exact normalization identities (all $d \ge 2$):
  $$d_{00} := \sum_{f=0}^{d-1} S_{0,p}(f)^\dagger S_{0,p}(f) = \frac{1}{2} I, \qquad d_{11} := \sum_{f=0}^{d-1} S_{1,p}(f)^\dagger S_{1,p}(f) = \frac{1}{2} I, \qquad d_{01} := \sum_{f=0}^{d-1} S_{0,p}(f)^\dagger S_{1,p}(f) = -\frac{1}{2 d_a} I,$$
  so with $\kappa := \frac{4 d_a}{d}$, $\frac{\kappa}{2d}(d_{00} - d_{01}) = \frac{4 d_a}{2 d^2}\cdot\frac{d^2}{2 d_a} = 1$ identically.

For Hermitian $X$ on $\mathcal H_{\setminus P_C}$ and $M = Z_{P_C}\otimes X$, the exact cross-block map between non-signal sector $\alpha \in \{0\} \cup [L]$ and signal pair $p \in P_{\mathrm{all}}$ is
$$\mathcal A_{\alpha, p}(X) \;:=\; \sum_{f=0}^{d-1} V_\alpha(f)^\dagger X\, S_{-,p}(f), \qquad s_{\min}(\alpha, p) := \max\big(\mathrm{pos}(\alpha),\, \mathrm{pos}(A_i),\, \mathrm{pos}(B_j)\big) \in \{2, \dots, L\}. \tag{4.5}$$

#### Step 2: $P_{\mathrm{adj}}$-Sandwiched Two-Sided Base Witness (Lemma 4.1)

For each pair $p = (i, j)$, set
$$X^{(i, j)} \;:=\; \begin{cases}
+2\,\Pi_{\Phi^+}^{P_T A_{i,I}} \otimes P_{\mathrm{adj}}^{B_j}\!\left(\Pi_{\Phi^+}^{A_{i,O} B_{j,I}} - \frac{1}{d^2} I\right)\! P_{\mathrm{adj}}^{B_j} & \text{if } B_j \prec_\tau A_i \;\;(\text{tag } s = \mathrm{pos}(A_i)), \\[4pt]
-2\,\Pi_{\Phi^+}^{P_T B_{j,I}} \otimes P_{\mathrm{adj}}^{A_i}\!\left(\Pi_{\Phi^+}^{B_{j,O} A_{i,I}} - \frac{1}{d^2} I\right)\! P_{\mathrm{adj}}^{A_i} & \text{if } A_i \prec_\tau B_j \;\;(\text{tag } s = \mathrm{pos}(B_j)),
\end{cases} \tag{4.6}$$
and define $X_{\mathrm{base}, s}^{(\tau)} := \sum_{p \in P_s} X^{(p)}$ and $X_{\mathrm{base}}^{(\tau)} := \sum_{s=1}^L X_{\mathrm{base}, s}^{(\tau)}$.

> **Lemma 4.1 (Base-Witness Micro-Identities) [`PROVED`].** *For all $d \ge 2$:*
> 1. **Exact prefix-measurability & causality:** $X_{\mathrm{base}, s}^{(\tau)}$ depends only on the unordered set of slots strictly before $\tau_s$, acts trivially on $\tau_{s'}$ ($s' > s$), and obeys $\operatorname{Tr}_{\tau_{s, O}}[X_{\mathrm{base}, s}^{(\tau)}] = 0$.
> 2. **Uniform operator norm:** $\|X_{\mathrm{base}}^{(\tau)}\|_{\mathrm{op}} \le 4(1 + K/d)^2 \le 5$ (two-stage Bell monogamy, [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Prop. 4.1(1)).
> 3. **Exact same-pair zero:** For $B_j \prec_\tau A_i$, $\sum_f V_{A_i}(f)^\dagger X^{(i,j)} S_{0,(i,j)}(f) = 0$ and $\sum_f V_{A_i}(f)^\dagger X^{(i,j)} S_{1,(i,j)}(f) = 0$ identically (and symmetrically for $V_{B_j}$ when $A_i \prec_\tau B_j$).
> 4. **Partial-trace Loewner bounds:** With $\rho_{S_0, p} := \sum_f S_{0,p}(f) S_{0,p}(f)^\dagger$ and $\rho_{V_A} := \sum_f V_A(f) V_A(f)^\dagger$,
>    $$\operatorname{Tr}_{A_{i,O}}[\rho_{S_0,(i,j)}] \;\preceq\; \frac{1}{2 d_a}\,\Pi_{\Phi^+}^{P_T A_{i,I}}\otimes I_{B_j} + \frac{1}{2 d d_a}\, I, \qquad \operatorname{Tr}_{A_O}[\rho_{V_A}] \;=\; \frac{d_a}{2 d^2}\,\Pi_{\Phi^+}^{P_T A_I} + \frac{1}{2 d^2 d_a}\, P_{\mathrm{adj}}^{P_T A_I}. \tag{4.7}$$
> 5. **Exact $F_T / P_T$ coherent Bell monogamy:** For $s = A_i$ and each $c \in \{0, 1\}$, viewing $S_{c,(i,j),\mathrm{coh}}$ as a map into $\mathcal H \otimes \mathbb C^d_{F_T}$,
>    $$\frac{1}{d}\operatorname{Tr}_{A_{i,O}}\!\left[\sum_{j : B_j \prec A_i} S_{c,(i,j),\mathrm{coh}} S_{c,(i,j),\mathrm{coh}}^\dagger\right] \;\preceq\; \left(\frac{d^2}{d_a^2}\!\left(1 + \frac{K_B - 1}{d}\right) + \frac{K_B}{d d_a^2}\right) I. \tag{4.8}$$
>    Since $S_- S_-^\dagger \preceq 2(S_0 S_0^\dagger + S_1 S_1^\dagger)$, summing over $c \in \{0, 1\}$ gives the strict factor-`4` Loewner bound ($\mathbf{2}\times$ in square-root norm `triv_v`).
> 6. **Exact $K_p$ factorization for base RHS:** Pulling $E_{\mathrm{sum}, r} := \sum_{t \prec r} E_{r,t}$ ($\|E_{\mathrm{sum}, r}\|_{\mathrm{op}} \le 2$) to the left yields $\sum_{p' \in P_r}\mathcal A_{0,p'}(X_{\mathrm{base}, r})\mathcal A_{0,p'}(X_{\mathrm{base}, r})^\dagger = E_{\mathrm{sum}, r}\big(\sum_{p' \in P_r} K_{p'} K_{p'}^\dagger\big) E_{\mathrm{sum}, r}^\dagger$ with exact norm $\|K_p K_p^\dagger\|_{\mathrm{op}} = \frac{1}{4 d^4}$.
> 7. **Diagonal base signal:** $\sum_f\big(S_{0,p}(f)^\dagger X^{(p)} S_{0,p}(f) - S_{1,p}(f)^\dagger X^{(p)} S_{1,p}(f)\big) = \frac{(d^2 - 2)^2}{d^2 d_a} = 1 - O(d^{-2})$ (`1/3`, `49/72`, `49/60` at $d = 2, 3, 4$). By [`13`](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-4) Lemma 3.4, $P_S M_{\mathrm{base}}^{(\tau)} P_S \succeq (1 - O(K/d) - O(d^{-2})) P_S \succeq \frac{3}{4} P_S$ for $d \ge d_0$.

*Proof sketch of (3).* For $B_j \prec_\tau A_i$, inside $V_{A_i}(f)^\dagger \Pi_{\Phi^+}^{P_T A_{i,I}}$, the ket $|p, p\rangle_{P_T A_{i,I}}$ locks $A_{i,I}$ to $P_T$, leaving $|f\rangle_{A_{i,O}}$ modulo the $P_{\mathrm{adj}}^{A_i}$ trace subtraction $\frac{1}{d}\sum_r |r, r\rangle_{A_i}\langle f|_{P_T}$. Contracting $A_{i,O}$ against $(\Pi_{\Phi^+}^{A_{i,O} B_{j,I}} - \frac{1}{d^2} I)P_{\mathrm{adj}}^{B_j}$ maps $|f\rangle_{A_{i,O}}\langle q'|_{A_{i,O}} \mapsto \frac{1}{d}|f\rangle\langle q'|_{B_{j,I}} - \frac{1}{d^2}\delta_{f,q'} I_{B_{j,I}}$; summing over $f$ against $S_{0,(i,j)}(f)$ yields $\frac{1}{d}\sum_f |f, f\rangle_{B_j} \propto |\Phi^+_{B_j}\rangle$, annihilated by the outer $P_{\mathrm{adj}}^{B_j}$. Against $S_{1,(i,j)}(f)$, $A_{i,O}$ carries $|f\rangle$ and $B_{j,I}$ carries $|p'\rangle$, leaving $\operatorname{Tr}_{A_{i,O}}[E_{\mathrm{adj}}] = 0$ identically. Parts (4)–(6) follow by direct index contraction using Bell monogamy on $\Pi_{\Phi^+}^{F_T B_{j,O}}$ ($c = 0$) and $\Pi_{\Phi^+}^{P_T B_{j,I}}$ ($c = 1$). *(All verified numerically to `< 4.4e-17` at $d = 2, 3, 4$.)* $\square$

#### Step 3: 6-Block Hybrid $\ell_2 / \ell_1$ Simultaneous Causal Fixed Point

For each key $(\alpha, p, s)$ with $s \ge s_{\min}(\alpha, p)$, define the causal right-inverse synthesizer ($\kappa := \frac{4 d_a}{d}$):
$$\widehat{\mathcal R}_{\alpha, p, s}(T) \;:=\; \begin{cases}
(I - \mathcal P_{\tau_{s, O}})\!\left(-\kappa\sum_f V_\alpha(f)\, T\, S_{1,p}(f)^\dagger\right) & \text{if } s = s_{\min}(\alpha, p) = \mathrm{pos}(B_j) > \mathrm{pos}(A_i), \\[4pt]
(I - \mathcal P_{\tau_{s, O}})\!\left(+\kappa\sum_f V_\alpha(f)\, T\, S_{0,p}(f)^\dagger\right) & \text{if } s = s_{\min}(\alpha, p) \text{ otherwise}, \\[4pt]
+\kappa\sum_f V_\alpha(f)\, T\, S_{0,p}(f)^\dagger & \text{if } s > s_{\min}(\alpha, p),
\end{cases} \tag{4.9}$$
and put $H_s(\mathbf T) := \sum_{(\alpha, p) : s_{\min} \le s}\big(\widehat{\mathcal R}_{\alpha, p, s}(T_{\alpha, p, s}) + \widehat{\mathcal R}_{\alpha, p, s}(T_{\alpha, p, s})^\dagger\big)$. On every **C-block** key ($s > s_{\min}$), $V_\alpha(f)$ and $S_{0,p}(f)^\dagger$ act trivially on $\tau_{s, O}$, so $\operatorname{Tr}_{\tau_{s, O}}[T_{\alpha, p, s}] = 0$ implies $\operatorname{Tr}_{\tau_{s, O}}[\widehat{\mathcal R}_{\alpha, p, s}(T)] = 0$ **automatically with zero $Q_s$ subtraction**. Partition all keys into 6 blocks (with 5 auxiliary variance blocks appended in Step 5):

| Idx | Name | Keys $(\alpha, p, s)$ | Norm across slots $s$ & indices | Base RHS bound $b_j$ |
| :---: | :--- | :--- | :--- | :--- |
| `0` | `B1_0` | $\alpha = 0,\; p \in P_s$ | $\ell_2(s)$ of row norm $\|[T_{0,p,s}]_{p \in P_s}\|_{\mathrm{row}}$ | $8\sqrt{L}/d$ |
| `1` | `B1_self` | $\alpha = \tau_s,\; p \in P_s$ | $\ell_2(s)$ of row norm $\|[T_{\tau_s,p,s}]_{p \in P_s}\|_{\mathrm{row}}$ | $8\sqrt{L}/d$ |
| `2` | `B1_prev` | $\alpha \prec_\tau \tau_s\,(\alpha\ne 0),\; p \in P_s$ | $\ell_2(s)$ of op norm $\|[T_{\alpha,p,s}]_{\alpha\prec s;\, p \in P_s}\|_{\mathrm{op}}$ | $8\sqrt{L}/d$ |
| `3` | `B2_self` | $\alpha = \tau_s,\; p \prec_\tau \tau_s$ | $\ell_2(s)$ of row norm $\|[T_{\tau_s,p,s}]_{p\prec s}\|_{\mathrm{row}}$ | $8\sqrt{L}/d$ |
| `4` | `C_0` | $\alpha = 0,\; s > s_{\min}(0, p)$ | **$\ell_1(s)$** of row norm $\|[T_{0,p,s}]_{p\prec s}\|_{\mathrm{row}}$ | $8 L\sqrt{L}/d^2$ |
| `5` | `C_prev` | $\alpha \prec_\tau \tau_s\,(\alpha\ne 0),\; s > s_{\min}(\alpha, p)$ | **$\ell_1(s)$** of op norm $\|[T_{\alpha,p,s}]_{\alpha\prec s;\, p\prec s}\|_{\mathrm{op}}$ | $8 L\sqrt{L}/d^2$ |
| `6,7,8` | $v_s$ norms | Causal trace $v_s(T) := \big\|\frac{1}{d}\operatorname{Tr}_{\tau_{s,O}}[\sum_p T_p T_p^\dagger]\big\|_{\mathrm{op}}^{1/2}$ for `0, 2, 4` | $\ell_2(s)$ across $s \in [L]$ | $8 K / d^2$ |
| `9,10` | `C_0/prev` $\ell_2$ | Same keys as `4, 5` | **$\ell_2(s)$** across $s \in [L]$ | $8 L / d^2$ |

*Base RHS verification:* By Lemma 4.1(3), same-pair terms in $b_1$ vanish identically; cross-pairs at $s = r$ satisfy $|(d-2)/(d^{5/2}(d+1))|$ per pair, giving $\|b_{1,s}\|_{\mathrm{row}} \le O(K/d_a) \le 8/d$. By Lemma 4.1(6) and Bell monogamy on $f$ in $L_{\mathrm{op}}^\dagger L_{\mathrm{op}}$ for `C_prev` (`b_{5,s} \le 8\sqrt{L}/d^2`), all base norms $b_0, \dots, b_{10}$ satisfy the bounds above (with $b_4 = L\, b_{C,s}, b_9 = \sqrt{L}\, b_{C,s}$, $b_{C,s} := 8\sqrt{L}/d^2$). Routing every residual $\mathcal A_{\alpha, p}(X_{\mathrm{base}, r})$ and cross-error $\mathcal A_{\alpha, p}(H_r)$ ($r \le s$) to tag $s := \max(r, s_{\min}(\alpha, p))$ makes $\mathbf T = \mathbf b - \mathcal E(\mathbf T)$ strictly triangular in prefix length $s$ and preserves both prefix-measurability and $\operatorname{Tr}_{\tau_{s, O}}[T_{\alpha, p, s}] = 0$ on all C-blocks.

#### Step 4: Repaired Multi-Slot Parameters and Explicit 6×6 Contraction Matrix $E$

For the multi-slot $Q$-sums $Q_s := \mathcal P_{\tau_{s, O}}(Z_s)$, block Cauchy–Schwarz with the signal operator on the right and Lemma 4.1(4) + Bell monogamy $\sum_s \Pi_{\Phi^+}^{P_T s_I} \preceq (1 + K/d) I$ eliminates any extra $\sqrt{L}$ factor with arbitrary ancilla $\mathcal H_{\mathrm{aux}}$:
$$\Big\|\sum_{s=1}^L Q_{0,s}(X_s)\Big\|_{\mathrm{op}} \;\le\; \kappa\Big\|\sum_{s,p,f} V_0(f) X_{s,p} X_{s,p}^\dagger V_0(f)^\dagger\Big\|_{\mathrm{op}}^{1/2}\Big\|\sum_{s=1}^L\frac{1}{d}\operatorname{Tr}_{\tau_{s,O}}\!\Big[\sum_{p\in P_s}\rho_{S_0,p}\Big]\Big\|_{\mathrm{op}}^{1/2} \;\le\; q_0\,\|\mathbf X\|_{\ell_2,\mathrm{row}}, \tag{4.10}$$
where $r_Q := K\big(\frac{1}{2 d_a}(1 + \frac{K}{d}) + \frac{K}{2 d d_a}\big)$ and $q_0 := 2\sqrt{2 r_Q}$. Define the complete set of **repaired exact scalar parameters** (retaining the exact $d^2/(2 d_a)$ leading term in $\rho_M$, the full additive term $(K/d_a)(1/d + K/d_a)$ in $\rho_{S_0,\mathrm{all}}$, and the factor **`2`** in $g_{\mathrm{same}}, g_{\mathrm{rect}}, g_{\mathrm{all}}$ for $S_- = S_0 - S_1$ combining $D_{00}$ and $D_{01}$):
$$\begin{aligned}
\rho_M &:= \frac{d^2}{2 d_a} + \frac{d L}{2 d_a}, &
\rho_{S_0,\mathrm{all}} &:= \frac{d^3}{2 d_a^2}\!\left(1 + \frac{K}{d}\right)^{\!2} + \frac{K}{d_a}\!\left(\frac{1}{d} + \frac{K}{d_a}\right), &
\rho_{P,\mathrm{all}} &:= 2 d\,\rho_{S_0,\mathrm{all}}, \\
\mathrm{trPT}_{\mathrm{all}} &:= \frac{4 K d^2}{d_a^2}\!\left(1 + \frac{K}{d}\right) + \frac{4 K^2}{d_a^2}, &
\mathrm{trPT}_s &:= \frac{2 d^2}{d_a^2}\!\left(1 + \frac{K}{d}\right) + \frac{2 K}{d_a^2}, &
v_{0,\mathrm{all}} &:= 4\,\mathrm{trPT}_{\mathrm{all}},\;\; v_{0,s} := 4\,\mathrm{trPT}_s, \\
v_{M,\mathrm{all}} &:= 16\!\left(\frac{1}{2}\mathrm{trPT}_{\mathrm{all}} + \frac{K}{2 d_a} + \frac{L\rho_{P,\mathrm{all}}}{d_a}\right), &
v_{M,s} &:= 16\!\left(\mathrm{trPT}_s + \frac{K}{2 d_a} + \frac{L}{d_a}\right), &
f_p &:= \sqrt{2\rho_M}, \\
g_{\mathrm{same}} &:= \frac{2 K d^2}{d_a^2}, &
g_{\mathrm{rect}} &:= \frac{2\sqrt{(K^2+L)K}\, d^2}{d_a^2}, &
g_{\mathrm{all}} &:= \frac{2 K^2 d^2}{d_a^2}, \\
c_{\mathrm{raw}} &:= \sqrt{1 + \frac{1}{d_a} + g_{\mathrm{all}}}, &
c_M &:= \sqrt{1 + \frac{L}{d_a}}, &
q_{1s} &:= \frac{2\sqrt{2K}}{d_a},\;\; q_{1p} := 4\sqrt{\rho_M r_Q},
\end{aligned}$$
$$q_{2s} := 4\sqrt{\frac{d}{2 d_a}\!\left(1+\frac{K}{d}\right) + \frac{K}{2 d d_a}}\sqrt{\frac{\rho_{P,\mathrm{all}}}{d}} + \frac{4\sqrt{K\rho_{P,\mathrm{all}}}}{d\sqrt{2 d_a}}, \qquad
c_{\mathrm{dbl}} := 4 d\sqrt{\frac{L}{4 d d_a} + \frac{L^2}{4 d_a^2}}\sqrt{\frac{\rho_{P,\mathrm{all}}(1 + d_a^{-1} + g_{\mathrm{all}})}{d}}. \tag{4.11}$$

Putting $s_{0} := c_{\mathrm{raw}}\sqrt{v_{0,s}}$, $a_0 := c_{\mathrm{raw}}\sqrt{v_{0,\mathrm{all}}}$, $s_M := c_{\mathrm{raw}}\sqrt{v_{M,s}}$, $a_M := c_{\mathrm{raw}}\sqrt{v_{M,\mathrm{all}}}$, and writing $E_{i,j} = M_{i,j}$ ($0 \le i, j \le 5$), the **36 explicit entries** of the $6\times 6$ contraction matrix $E$ (combining same-slot and up-routed direct, adjoint, and $Q$-terms, with exact $a = f$ locking from [`13`](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-5) Lemma 3.5 for $q_{1s}, q_{2s}$) are:
- **Column $j = 0$ (`B1_0`):** $E_{0,0} = g_{\mathrm{same}} + s_0 + 2 c_{\mathrm{raw}} q_0 + \sqrt{L}(g_{\mathrm{rect}} + a_0 + 2 c_{\mathrm{raw}} q_0)$; $E_{1,0} = E_{3,0} = s_M + 2 c_{\mathrm{raw}} q_0 + \sqrt{L}(a_M + 2 c_{\mathrm{raw}} q_0)$; $E_{2,0} = s_M + 2 c_M c_{\mathrm{raw}} q_0 + \sqrt{L}(a_M + 2 c_M c_{\mathrm{raw}} q_0)$; $E_{4,0} = \sqrt{L}(g_{\mathrm{rect}} + s_0 + 2 c_{\mathrm{raw}} q_0)$; $E_{5,0} = \sqrt{L}(s_M + 2 c_M c_{\mathrm{raw}} q_0)$.
- **Column $j = 1$ (`B1_self`):** $E_{0,1} = s_0 + 2 c_{\mathrm{raw}} q_{1s} + \sqrt{L}(a_0 + 2 c_{\mathrm{raw}} q_{1s})$; $E_{1,1} = g_{\mathrm{same}} + s_M + 2 c_{\mathrm{raw}} q_{1s} + \sqrt{L}(a_M + 2 c_{\mathrm{raw}} q_{1s})$; $E_{2,1} = \frac{\sqrt L}{d_a} + s_M + 2 c_M c_{\mathrm{raw}} q_{1s} + \sqrt{L}(g_{\mathrm{rect}} + a_M + 2 c_M c_{\mathrm{raw}} q_{1s})$; $E_{3,1} = g_{\mathrm{rect}} + s_M + 2 c_{\mathrm{raw}} q_{1s} + \sqrt{L}(\frac{d}{d_a} + a_M + 2 c_{\mathrm{raw}} q_{1s})$; $E_{4,1} = \sqrt{L}(s_0 + 2 c_{\mathrm{raw}} q_{1s})$; $E_{5,1} = \sqrt{L}(\frac{\sqrt L}{d_a} + g_{\mathrm{rect}} + s_M + 2 c_M c_{\mathrm{raw}} q_{1s})$.
- **Column $j = 2$ (`B1_prev`):** $E_{0,2} = f_p s_0 + 2 c_{\mathrm{raw}} q_{1p} + \sqrt{L}(f_p a_0 + 2 c_{\mathrm{raw}} q_{1p})$; $E_{1,2} = \frac{2\sqrt L}{d_a} + f_p s_M + 2 c_{\mathrm{raw}} q_{1p} + \sqrt{L}(f_p a_M + 2 c_{\mathrm{raw}} q_{1p})$; $E_{2,2} = \frac{L}{d_a} + g_{\mathrm{same}} + c_{\mathrm{dbl}} + f_p s_M + 2 c_M c_{\mathrm{raw}} q_{1p} + \sqrt{L}(g_{\mathrm{rect}} + c_{\mathrm{dbl}} + f_p a_M + 2 c_M c_{\mathrm{raw}} q_{1p})$; $E_{3,2} = \frac{2\sqrt L}{d_a} + f_p s_M + 2 c_{\mathrm{raw}} q_{1p} + \sqrt{L}(\frac{2\sqrt L}{d_a} + f_p a_M + 2 c_M c_{\mathrm{raw}} q_{1p})$; $E_{4,2} = \sqrt{L}(f_p s_0 + 2 c_{\mathrm{raw}} q_{1p})$; $E_{5,2} = \sqrt{L}(g_{\mathrm{rect}} + c_{\mathrm{dbl}} + f_p s_M + 2 c_M c_{\mathrm{raw}} q_{1p})$.
- **Column $j = 3$ (`B2_self`):** $E_{0,3} = (1 + \sqrt{L})(a_0 + 2 c_{\mathrm{raw}} q_{2s})$; $E_{1,3} = g_{\mathrm{rect}} + (1 + \sqrt{L})(a_M + 2 c_{\mathrm{raw}} q_{2s})$; $E_{2,3} = \frac{2\sqrt L}{d_a} + (1 + \sqrt{L})(a_M + 2 c_M c_{\mathrm{raw}} q_{2s})$; $E_{3,3} = g_{\mathrm{all}} + \frac{\sqrt{L}\, d}{d_a} + (1 + \sqrt{L})(a_M + 2 c_{\mathrm{raw}} q_{2s})$; $E_{4,3} = \sqrt{L}(a_0 + 2 c_{\mathrm{raw}} q_{2s})$; $E_{5,3} = \sqrt{L}(\frac{2\sqrt L}{d_a} + a_M + 2 c_M c_{\mathrm{raw}} q_{2s})$.
- **Column $j = 4$ (`C_0`):** $E_{0,4} = (1 + \sqrt{L})(g_{\mathrm{rect}} + a_0)$; $E_{1,4} = E_{2,4} = E_{3,4} = (1 + \sqrt{L}) a_M$; $E_{4,4} = g_{\mathrm{all}} + a_0$; $E_{5,4} = a_M$.
- **Column $j = 5$ (`C_prev`):** $E_{0,5} = (1 + \sqrt{L}) f_p a_0$; $E_{1,5} = \frac{2\sqrt L}{d_a} + (1 + \sqrt{L}) f_p a_M$; $E_{2,5} = \frac{L}{d_a} + (1 + \sqrt{L})(g_{\mathrm{rect}} + c_{\mathrm{dbl}} + f_p a_M)$; $E_{3,5} = \frac{2\sqrt L}{d_a} + (1 + \sqrt{L})(\frac{2\sqrt L}{d_a} + f_p a_M)$; $E_{4,5} = f_p a_0$; $E_{5,5} = \frac{L}{d_a} + g_{\mathrm{all}} + c_{\mathrm{dbl}} + f_p a_M$.

In exact symbolic `Fraction` arithmetic ($K = c_K d$), $\max_{0 \le i,j \le 5}\deg_d(E_{i,j}) = 0$, and **every** $d^0$ entry carries at least $c_K^1$. Hence $\|E\|_1 \le \mathbf{0.2325} < \frac{1}{2}$ at $c_K = 1/400$, and $\|E\|_1 \le \mathbf{6.475\times 10^{-4}}$ at the Lemma 3.1 floor $c_K = 6.99048\times 10^{-6}$ (all $d \ge 4\times 10^{10}$). Therefore $\mathbf T^* = (I + \mathcal E)^{-1}\mathbf b$ exists, is unique, is prefix-measurable, annihilates $\mathcal A_{\alpha, p}(X_{\mathrm{base}}^{(\tau)} - H(\mathbf T^*)) = 0$ identically for all $(\alpha, p)$, and obeys $\|H(\mathbf T^*)\|_{\mathrm{op}} = O(1/\sqrt{d}) \to 0$.

#### Step 5: Fully Repaired 11×11 Causal Variance Matrix $M$ and Complete 12-Term $V_0$

Define the coherent trivial-slot norm factor via Lemma 4.1(5):
$$\mathrm{triv}_{v,\mathrm{single}} := \sqrt{\frac{d^2}{d_a^2}\!\left(1 + \frac{K}{d}\right) + \frac{K}{d d_a^2}}, \qquad \mathrm{triv}_v := \mathbf{2}\,\mathrm{triv}_{v,\mathrm{single}}, \qquad \mathrm{self}_{\mathrm{adj}, v} := s_0, \qquad \mathrm{self}_{\mathrm{adj}, vM} := s_M.$$
Four subtle pitfalls in naive variance estimates are **explicitly repaired** inside rows `6, 7, 8` of $M$:
1. **$S_0^\dagger S_1$ up-routing (no false $g_{\mathrm{rect}}/d$):** Because $\operatorname{Tr}_{P_T, A_{i,O}}[\rho_{S_1}]$ leaves $\Pi_{\Phi^+}^{A_{i,I} B_{j,O}}$ untraced, $v_s(G_{d_{01}})/\|G_{d_{01}}\| \to 1$ (`0.6872, 0.8406, 0.9078` at $d = 2, 3, 4$). We instead use exact `dir_up_v` $= \sqrt{2}\, c_{\mathrm{raw}}\,\mathrm{triv}_v = 2\sqrt{2}\, c_{\mathrm{raw}}\,\mathrm{triv}_{v,\mathrm{single}}$ (since $\sum_f S_0(f)^\dagger S_0(f) = \frac{1}{2}$ gives $\frac{\kappa}{2d}\sqrt{1/2} = \sqrt{2}\frac{d_a}{d^2} \le \sqrt{2}$), and in our conservative headline ceilings below even use **`dir_up_v` $= 2 c_{\mathrm{raw}}\,\mathrm{triv}_v = 4 c_{\mathrm{raw}}\,\mathrm{triv}_{v,\mathrm{single}}$**.
2. **Non-commuting `c_dbl` and `M[8,6] -> M[8,0]`:** We drop the invalid $1/d$ factor from `c_dbl` in $M_{7,2}, M_{7,5}$ (shifting $x_7$ symbolically to $d^{-1/2} c_K^{3/2}$, while leaving $x_6, x_8 = \Theta(c_K / d)$!) and conservatively move `g_rect` from $M_{8,6}$ to $M_{8,0}$.
3. **No invalid same-slot ($r = s$) $s_O$-pullout:** When $r = s$, an operator $X_4$ acting non-trivially on $s_{O,\mathrm{out}}$ violates $v_s(X_4 G) \le \|X_4\|_{\mathrm{op}}\, v_s(G)$: the explicit traceless counterexample $X_{\mathrm{copy}} := \sum_{a=1}^{d-1}|a\rangle\langle 0|_{s_O}\otimes |0\rangle\langle a|_{\mathrm{aux}}$ ($\|X_{\mathrm{copy}}\|_{\mathrm{op}} = 1, \operatorname{Tr}_{s_O}[X_{\mathrm{copy}}] = 0$) with $G = |0\rangle\langle 0|_{s_O}\otimes I_{\mathrm{aux}}$ ($v_s(G) = 1/\sqrt{d}$) yields $v_s(X_{\mathrm{copy}} G) = \sqrt{(d-1)/d}$ (violation $\sqrt{d-1}$!). Hence in **$M_{6,9}, M_{6,10}, M_{6,3}, M_{7,9}, M_{7,10}, M_{7,3}, M_{7,4}, M_{7,5}$**, same-slot C-block inputs use **raw operator-norm bounds on $x_9, x_{10}$** (while up-routed $r < s$ inputs use $\mathrm{triv}_v$ on $x_4, x_5$), same-slot `B2_self` ($j = 3$) uses raw operator norms, and row 7 uses $\mathrm{self}_{\mathrm{adj}, vM} = c_{\mathrm{raw}}\sqrt{v_{M,s}}$. *(By contrast, $Q$-terms in $M_{6,6}, M_{6,7}, M_{7,6}, M_{7,7}, M_{8,6}, M_{8,7}$ are exact because $Q_s = \mathcal P_{s_O}(Z_s)$ is trivial on $s_O$, and right-multiplication $X G$ in $M_{6,6}, M_{7,7}, M_{8,8}$ commutes with $\frac{1}{d}\operatorname{Tr}_{s_O}$ by CP monotonicity.)*
4. **Remaining rows `6..10` of $M$ (zero entries omitted):**
   - **Rows `9, 10` (`C_0`, `C_prev` $\ell_2(s)$):** $M_{9,j} = E_{4,j}/\sqrt{L}$, $M_{10,j} = E_{5,j}/\sqrt{L}$ ($0 \le j \le 3$); $M_{9,9} = E_{4,4}$, $M_{9,10} = E_{4,5}$, $M_{10,9} = E_{5,4}$, $M_{10,10} = E_{5,5}$.
   - **Row `6` ($v_s(\text{B1\_0})$):** $M_{6,0} = s_0 + \sqrt{L}(\mathrm{dir}_{\mathrm{up},v} + \mathrm{triv}_v a_0)$, $M_{6,6} = g_{\mathrm{same}} + 2(1+\sqrt{L})\mathrm{triv}_v q_0$, $M_{6,1} = s_0 + 2(1+\sqrt{L})\mathrm{triv}_v q_{1s} + \sqrt{L}\,\mathrm{triv}_v a_0$, $M_{6,2} = f_p s_0 + \sqrt{L}\, f_p\mathrm{triv}_v a_0$, $M_{6,7} = 2(1+\sqrt{L})\mathrm{triv}_v q_{1p}$, $M_{6,3} = (a_0 + 2 c_{\mathrm{raw}} q_{2s}) + \sqrt{L}(\mathrm{triv}_v a_0 + 2\mathrm{triv}_v q_{2s})$, $M_{6,9} = g_{\mathrm{rect}} + a_0$, $M_{6,4} = \sqrt{L}(\mathrm{dir}_{\mathrm{up},v} + \mathrm{triv}_v a_0)$, $M_{6,10} = f_p a_0$, $M_{6,5} = \sqrt{L}\, f_p\mathrm{triv}_v a_0$.
   - **Row `7` ($v_s(\text{B1\_prev})$):** $M_{7,0} = s_M + \sqrt{L}\,\mathrm{triv}_v a_M$, $M_{7,6} = 2(1+\sqrt{L}) c_M\mathrm{triv}_v q_0$, $M_{7,1} = \frac{\sqrt L}{d_a} + s_M + 2(1+\sqrt{L}) c_M\mathrm{triv}_v q_{1s} + \sqrt{L}(\mathrm{dir}_{\mathrm{up},v} + \mathrm{triv}_v a_M)$, $M_{7,2} = f_p s_M + \sqrt{L}(\mathrm{dir}_{\mathrm{up},v} + c_{\mathrm{dbl}} + f_p\mathrm{triv}_v a_M)$, $M_{7,7} = \frac{L}{d_a} + g_{\mathrm{same}} + c_{\mathrm{dbl}} + 2(1+\sqrt{L}) c_M\mathrm{triv}_v q_{1p}$, $M_{7,3} = \frac{2\sqrt L}{d_a} + (a_M + 2 c_M c_{\mathrm{raw}} q_{2s}) + \sqrt{L}(\mathrm{triv}_v a_M + 2 c_M\mathrm{triv}_v q_{2s})$, $M_{7,9} = a_M$, $M_{7,4} = \sqrt{L}\,\mathrm{triv}_v a_M$, $M_{7,10} = \frac{L}{d_a} + g_{\mathrm{rect}} + c_{\mathrm{dbl}} + f_p a_M$, $M_{7,5} = \sqrt{L}(\mathrm{dir}_{\mathrm{up},v} + c_{\mathrm{dbl}} + f_p\mathrm{triv}_v a_M)$.
   - **Row `8` ($v_s(\text{C\_0})$):** $M_{8,6} = 2 c_{\mathrm{raw}} q_0$, $M_{8,0} = g_{\mathrm{rect}} + s_0$, $M_{8,1} = s_0 + 2 c_{\mathrm{raw}} q_{1s}$, $M_{8,2} = f_p s_0$, $M_{8,7} = 2 c_{\mathrm{raw}} q_{1p}$, $M_{8,3} = 2 c_{\mathrm{raw}} q_{2s} + a_0$, $M_{8,8} = g_{\mathrm{all}}$, $M_{8,9} = a_0$, $M_{8,10} = f_p a_0$.

**Complete all-12-term $V_0$ variance bound.** Applying martingale orthogonality (2.4) with $\Pi = \Pi_0$ and Cauchy–Schwarz across all **13** summands ($X_{\mathrm{base}} - \sum_{j=0}^5 (Z_j + Z_j^\dagger)$), together with exact Pythagorean drop of $\mathcal P_{\tau_{s,O}}$, gives $V_0 \le 13\big(V_{0,\mathrm{base}} + V_{0,\mathrm{full}}\big)$, where the **complete 12-term** correction sum (including the factor `4` on $x_6^2 + x_8^2$, all $Z_j^\dagger Z_j$ terms including $\frac{4K}{d_a} x_9^2$ for $Z_4^\dagger Z_4$ and $\frac{4\rho_M K}{d_a}(x_3^2 + x_{10}^2)$, and the factors $L$ on $Z_2 Z_2^\dagger$ and $Z_5 Z_5^\dagger$) is:
$$\begin{aligned}
V_{0,\mathrm{full}} \;:=\;& 4(x_6^2 + x_8^2) + 4\!\left(\frac{K}{d^3} + \frac{1}{d_a}\right) x_0^2 + \frac{4K}{d_a} x_9^2 + 4\rho_M\!\left(\frac{K}{d^3} + \frac{1}{d_a}\right)(x_1^2 + x_2^2) \\
&+ \frac{4\rho_M K}{d_a}(x_3^2 + x_{10}^2) + \frac{4\rho_M}{d_a}\big(x_1^2 + L x_2^2 + x_3^2 + L x_{10}^2\big).
\end{aligned} \tag{4.12}$$
Every single term is $O(t)$ where $t := K^2 / d^4$ (for reference, Table 4.1 also reports the legacy reduced sum $V_{0,\mathrm{red}} := x_6^2 + x_8^2 + \frac{2}{d_a}(x_1^2 + x_2^2 + x_3^2 + x_5^2)$ and the martingale single-oracle sum $V_A := \sum_{j=0}^3 x_j^2 + x_9^2 + x_{10}^2$ normalized by $t_A := K/d^2$).

#### Table 4.1 — Pure 50-Digit `mpmath` Solve of $(I - M)\mathbf x = \mathbf b$ (`dir_up_v = 4 c_raw triv_{v,single}`, Strict Ceilings)

| Regime | Quantity | $d = 4\times 10^{10}$ ($d_0$) | $d = 10^{12}$ | $d = 10^{40} \dots 10^{200}$ (flat!) | **Strict Ceiling ($\forall\, d \ge 4\times 10^{10}$)** |
| :--- | :--- | :---: | :---: | :---: | :---: |
| $c_K = 1/400,\; K = \lfloor c_K d\rfloor$ | $\|E\|_1$ | `0.23241120` | `0.23240281` | `0.23240071` | **`0.2325`** |
| $c_K = 1/400,\; K = \lfloor c_K d\rfloor$ | $V_{0,\mathrm{red}} / t$ | `22,223.333` | `22,216.666` | `22,214.999` *(asymp. `22,215.0`)* | **`22,224.0`** |
| $c_K = 1/400,\; K = \lfloor c_K d\rfloor$ | **$V_{0,\mathrm{full}} / t$** *(12-term)* | `89,982.928` | `89,956.234` | `89,949.562` | **`89,983.0`** |
| $c_K = 1/400,\; K = \lfloor c_K d\rfloor$ | $V_A / t_A$ | `693.2672` | `693.2538` | `693.2504` | **`693.3`** |
| **$c_K = 6.99048\times 10^{-6},\; K = \lfloor c_K d\rfloor$** | $\|E\|_1$ | `6.474752e-4` | `6.470335e-4` | `6.469229e-4` | **`6.475e-4`** |
| **$c_K = 6.99048\times 10^{-6},\; K = \lfloor c_K d\rfloor$** | $V_{0,\mathrm{red}} / t$ | `16,700.472` | `16,617.656` | `16,596.990` *(asymp. `16,597.0`)* | **`16,701.0`** |
| **$c_K = 6.99048\times 10^{-6},\; K = \lfloor c_K d\rfloor$** | **$V_{0,\mathrm{full}} / t$** *(12-term)* | `67,570.561` | `67,239.302` | `67,156.635` | **`67,570.6`** |
| **$c_K = 6.99048\times 10^{-6},\; K = \lfloor c_K d\rfloor$** | $V_A / t_A$ | `512.3871` | `512.3867` | `512.3866` | **`512.4`** |
| **Uniform $1 \le K \le c_K d$ ($K = 1$ max)** | $V_{0,\mathrm{red}} / t$ | `123,115.868` | `123,115.867` | `123,115.867` | **`123,116.0`** |
| **Uniform $1 \le K \le c_K d$ ($K = 1$ max)** | **$V_{0,\mathrm{full}} / t$** *(12-term)* | `491,695.472` | `491,695.469` | `491,695.469` | **`491,695.5`** |
| **Uniform $1 \le K \le c_K d$ ($K = 1$ max)** | $V_A / t_A$ | `512.0000` | `512.0000` | `512.0000` | **`512.1`** |

*(With the tighter exact `dir_up_v = 2 sqrt(2) c_raw triv_{v,single}`, $V_{0,\mathrm{red}}/t$ at $d = 4\times 10^{10}$ drops to `16,814.3` / `12,641.6` / `113,072.9`, and $V_{0,\mathrm{full}}/t$ to `68,346.6` / `51,335.1` / `451,523.5`. All solution vectors satisfy $x_i > 0$ via pure-`mpmath` LU solve with zero floating-point underflow, certifying that $I - M$ is a nonsingular $M$-matrix.)*

By martingale orthogonality (2.4) with $\Pi = I$, $\sum_{s=1}^L \|H_s\|_{\mathrm{op}}^2 \le C'\, V_A \le O(K/d^2)$, and the base variances on $V_A, V_B$ obey $O(K/d^2)(E_A + E_B)$ ([`13`](13-unrestricted-multi-unitary-joint-bounds.md) Prop. 4.1). Also $\|M_{\mathrm{tot}}^{(\tau)}\|_{\mathrm{op}} \le 6$ for all $d \ge d_0$. *(Live finite-$d$ check: on an independent 24-branch non-unitary Kraus-rank-2 dynamic-order Wechsler comb at $d = 2, (2, 2)$, true traced early marginal $\|\operatorname{Tr}_{s_1, s_2, s_3}[W_p] - \mathrm{dep}_{s_{0,O}}\|_2 = 1.1309\times 10^{-2} > 0$, max branch $2.8065\times 10^{-3}$, and causal sum $|\sum_\tau \operatorname{Tr}[M_{\mathrm{tot}}^{(\tau)}\hat W^{(\tau)}]| = 4.2285\times 10^{-18}$; at $d = 3, (1, 1)$ full fixed point, cross-block residual $\le 9.41\times 10^{-15}$ and $\mathrm{sig}_{\mathrm{tot}} = 0.517987 > 0$.)*

#### Step 6: Signal Extraction and Deduction of (4.2)–(4.4)

Since $\sum_{\tau \in S_L}\operatorname{Tr}[M_{\mathrm{tot}}^{(\tau)}\hat W^{(\tau)}] = 0$ and every cross-block $V_\alpha \times V_S$ vanishes identically, Cauchy–Schwarz against $P_\perp$ yields
$$\frac{1}{2} E_S \;\le\; 2\sqrt{E_\perp \cdot C_{\mathrm{var}}\!\left(\frac{K^2}{d^4} + \frac{K}{d^2} E_A + \frac{K}{d^2} E_B + \frac{K}{d^2}(E_S + E_\perp)\right)} + 12\, E_\perp.$$
On $\mathcal E_{\mathrm{all}}$, substituting $E_\perp \le 4 e \varepsilon$, $E_A \le C_3(K\lambda + \varepsilon)$, $E_B \le C_3(K\mu + \varepsilon)$, and $E_S \ge c_0 K^2\lambda\mu - C_E\varepsilon$ (via [`13`](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-2) Lemma 3.2 with single-probe $\Pi_{\Phi^-}$ and Schur-complement POVMs on $G_{\mathrm{all}} \in [\frac{3}{4}, \frac{5}{4}]$), absorbing $\frac{1}{4} E_S$ via Young's inequality, absorbing the $\mathcal E_{\mathrm{all}}^c$ tail $\sqrt{20}\, e^{-13.4918 d}$, and dividing by $K^2$ yields **(4.2)**, and solving for $\varepsilon$ gives **(4.3)**.

For **(4.4)**, set $\lambda = \mu = 1/q$:
- If $q \ge K = \lfloor c_K d\rfloor$: (4.2) gives $\frac{1}{q^2} \le C'\big(\frac{\sqrt\varepsilon}{d^3} + \frac{\sqrt\varepsilon}{d^2\sqrt q} + \frac{\varepsilon}{d^2}\big)$, so $q \ge c\min(d^{3/2}\varepsilon^{-1/4},\; d^{4/3}\varepsilon^{-1/3},\; d/\sqrt\varepsilon)$. Exact weighted AM–GM eliminates the middle term: $d^{4/3}\varepsilon^{-1/3} = (d/\sqrt\varepsilon)^{1/3}(d^{3/2}\varepsilon^{-1/4})^{2/3}$.
- If $1 \le q < K$: invoke **(4.2)** directly with $K' := q \le \lfloor c_K d\rfloor$ and $\lambda = \mu = 1/q = 1/K'$, yielding
  $$\frac{1}{q^2} \;\le\; C\!\left(\frac{\sqrt\varepsilon}{d^2 q} + \frac{2\sqrt\varepsilon}{d q^{3/2}} + \frac{\varepsilon}{q^2}\right) \;\iff\; 1 \;\le\; C\!\left(\frac{q\sqrt\varepsilon}{d^2} + \frac{2\sqrt{q\varepsilon}}{d} + \varepsilon\right).$$
  If $\varepsilon \le \frac{1}{2C}$, then $\max\big(\frac{q\sqrt\varepsilon}{d^2}, \frac{2\sqrt{q\varepsilon}}{d}\big) \ge \frac{1}{4C}$, forcing $q \ge c\min(d^2/\sqrt\varepsilon,\, d^2/\varepsilon) \ge c\, d/\sqrt\varepsilon$ (already $\ge c\min(\varepsilon^{-1}, d/\sqrt\varepsilon, d^{3/2}\varepsilon^{-1/4})$); if $\varepsilon > \frac{1}{2C}$, trivially $q \ge 1 > \frac{1}{2C}\varepsilon^{-1}$. $\square$

---

<a id="5-theorem-2-single-oracle"></a>
## 5. Single-Oracle Unrestricted Adaptive `QC-CC(M, N)` at $(5/9, 5/9)$: Lemmas 5.1–5.2, Theorem 2 & Corollary 2A (**ASB-83**)

In the **single-oracle** model, all $M$ calls to $A$ query the **same** mixed-unitary channel $\Lambda_A$ and all $N$ calls to $B$ query the **same** mixed-unitary channel $\Lambda_B$. Rather than handling birthday collisions on **both** $A$ and $B$, we adopt an **asymmetric dictionary** with **equal active query counts** at exponent $(a, b) = \mathbf{(5/9,\, 5/9)}$:
$$K_A = K_B = K := \lfloor c_K d^{5/9}\rfloor, \qquad r_A := \lceil 400 K^2\rceil = 400 K^2 = \Theta(d^{10/9}), \qquad r_B := \lfloor c_0 d^{8/9}\rfloor \le 0.05\, d, \tag{5.1}$$
so $r_A r_B \le 401\, c_K^2 c_0\, d^2 \le c_{0,\mathrm{gram}}\, d^2$. Because $K^2/r_A \le \frac{1}{400}$, **$A$ has zero collisions** ($R_A(\mathbf s_A) = \emptyset$, discarded by univariate Bernstein), while $B$ has a **tiny repeated set** $|R_B(\mathbf s_B)| \le m := \lfloor C_R K^2 / r_B\rfloor = \Theta(c_K^2 d^{2/9})$, avoiding $V_{A,R}$, $V_{S,RR}$, $\mathcal Q_{RR}^{P_T}$, and Kerov–Young resolvents completely.

### 5.1 Strict Non-Circular Quantifier Order and Dimension Thresholds

1. Fix $c_{0,\mathrm{gram}} = 4.886688\times 10^{-11}$, $c_1 = 26.983707$, and $d_{0,\mathrm{gram}} = 39{,}481{,}393{,}588$ from [Lemma 3.1](#lemma-3-1).
2. Fix $c_0 := 0.05$ (for [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-2) Lemma 2.2 on $r_B = \lfloor c_0 d^{8/9}\rfloor \le 0.05\, d$).
3. Fix $C_R := 200$ (universal Bernstein collision cap from [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-5-3) Lemma 5.3).
4. Let $c_{13} > 0$ be the universal constant in [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Corollary 1A. Choose $c_K := \min\!\big(\mathbf{1.56116\times 10^{-6}},\; c_{13}/5\big)$, strictly obeying **both**:
   - $c_K < \sqrt{c_{0,\mathrm{gram}}/(401 c_0)} = 1.5611698466\times 10^{-6}$ (even including `+1` ceiling slack: $401\, c_K^2 c_0 - c_{0,\mathrm{gram}} \le -6.164\times 10^{-16} < 0$), and
   - $c_K < c_{13}/4$ (needed for pure padding removal in Corollary 2A). *(All numeric operator/variance norms below are reported at the upper value $c_K = 1.56116\times 10^{-6}$; shrinking $c_K$ only tightens every contraction norm and non-base variance term.)*
5. Fix the subset-$T$ boost parameter and dimension threshold $d_0$:
   - Note $K \ge 4$ (required by [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-5-3) Lemma 5.3) holds for all $d \ge \lceil(4/c_K)^{9/5}\rceil = \mathbf{343{,}164{,}723{,}383}$ ($\approx 3.44\times 10^{11} > d_{0,\mathrm{gram}}$ at $c_K = 1.56116\times 10^{-6}$).
   - To absorb the repeated-switch overlap $C' E_{S,R} \le \frac{1}{16}\frac{K^2}{M'N'} + O(\varepsilon)$ in Step 5 with $\|M_{\mathrm{tot}}^{(\tau)}\|_{\mathrm{op}} \le 7$, Young's inequality gives $C' = 7 + 8\cdot 7^2 = 399$, requiring $399\cdot\frac{25}{2k} \le \frac{1}{16} \iff \mathbf{k \ge 79{,}800}$ (or $k \ge 41{,}000$ under $\|M_{\mathrm{tot}}\|_{\mathrm{op}} \le 5, C' = 205$).
   - Setting **$k := \lfloor d^{1/9}\rfloor$**, fix **$\mathbf{d_0 := \max\!\big(2\times 10^{44},\; \lceil(4/c_K)^{9/5}\rceil\big)}$** (since $\lceil 79{,}800^9\rceil \approx 1.312\times 10^{44} < 2\times 10^{44}$).
   - *(Tighter alternative: the strictly legal choice **$k := \lfloor d^{1/6}\rfloor$** lowers the absorption threshold to **$\mathbf{d_0 = \max(3\times 10^{29},\, \lceil(4/c_K)^{9/5}\rceil)}$**, since $\lceil 79{,}800^6\rceil \approx 2.582\times 10^{29}$, while still satisfying $r_B/(16 K) \approx 2001.7\, d^{1/3} \implies m_T = \lfloor r_B/k^2\rfloor \approx 2001.7\cdot 16 K \gg 16 K$, $kK/r_B \approx 3.12\times 10^{-5} d^{-1/6} \ll \frac{1}{4}$, and $r_A m_T / d_a \le c_{0,\mathrm{gram}}\frac{d^2}{d_a k^2} \ll 1/k$.)*

### 5.2 Formal Statements of Theorem 2 and Corollary 2A

<a id="theorem-2"></a>
> **Theorem 2 (`ASB-83` — Single-Oracle Unrestricted Adaptive `QC-CC(M, N)` Lower Bound) [`PROVED`].**
> *With $c_0 = 0.05$, $C_R = 200$, $c_K \le \mathbf{1.56116\times 10^{-6}}$, and $d_0$ from §5.1, there exists a universal constant $C > 0$ such that for **all** integers $d \ge 2$, **all** $\varepsilon \in (0, \frac{1}{2})$, and **all** integers $M, N \ge 1$, setting $K := \max(1, \lfloor c_K d^{5/9}\rfloor)$, $M' := \max(M, \lceil 4K\rceil)$, and $N' := \max(N, \lceil 4K\rceil)$, every dynamic-order adaptive Wechsler comb $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ simulating $\mathcal S_d$ to single-probe full-control error $\le \varepsilon$ satisfies (**100% log-free, cutoff-free, Bisio-free**):*
> $$\frac{1}{M' N'} \;\le\; C\!\left(\frac{\sqrt{\varepsilon}}{d^{23/9}} + \frac{\sqrt{\varepsilon}}{d^{14/9}\sqrt{M'}} + \frac{\sqrt{\varepsilon}}{d^{14/9}\sqrt{N'}} + \frac{\varepsilon}{d^{10/9}}\right). \tag{5.2}$$

<a id="corollary-2a"></a>
> **Corollary 2A (`ASB-83` — Unrestricted Adaptive Quantum-Switch Query Complexity) [`PROVED`].**
> *There exists a universal constant $c_* > 0$ such that for **all** integers $d \ge 2$ and **all** $\varepsilon \in (0, \frac{1}{2})$, every unrestricted adaptive `QC-CC` protocol simulating $\mathcal S_d$ with total query budget $q \ge 0$ (including outcome-dependent adaptive splits $m_h + n_h \le q$, and including $M = 0$ or $N = 0$) to single-probe full-control error $\le \varepsilon$ satisfies (**100% log-free, cutoff-free, Bisio-free**):*
> $$Q_\varepsilon(\mathcal S_d) \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; \frac{d^{5/9}}{\sqrt{\varepsilon}},\;\; d^{23/18}\,\varepsilon^{-1/4}\right) \qquad \big(d^{1.2778}\,\varepsilon^{-1/4}\big). \tag{5.3}$$
> *Combined with [`14`](14-depth2-exact-d2-and-log-free-unrestricted.md) `ASB-52`, this yields (1.1), strictly improving [`13`](13-unrestricted-multi-unitary-joint-bounds.md) (`ASB-46`) for **all** $\varepsilon \in (0, d^{-1})$.*

### 5.3 Step 1: Mixed-Unitary Channels, Subset-$T$ Bayes Swap, and Lemma 5.1

For $2 \le d < d_0$, (5.2) follows directly from [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Theorem 1 (using $1/\sqrt{M} \le \sqrt{4K}/\sqrt{M'}$, $1/\sqrt{N} \le \sqrt{4K}/\sqrt{N'}$, and 4-unitary pinched mixtures on both $A$ and $B$ for odd $3 \le d \le 15$), absorbing a finite constant $O(d_0^{23/9})$ into $C$.

Assume now $d \ge d_0$. Pad $\mathcal Q$ with discarded dummy $|0\rangle$ queries to $\mathrm{QC\text{-}CC}(M', N')$ (identical error $\le \varepsilon$). Draw $U_1, \dots, U_{r_A}, V_1, \dots, V_{r_B} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(\mathrm{SU}(d))$.
- **Channel $A$ (uniform, collision-free):** $x_a := \frac{K}{r_A M'}$ ($a \in [r_A]$), $x_{\mathrm{tot}} = \frac{K}{M'} \le \frac{1}{4}$.
- **Channel $B$ (fixed-size Subset-$T$, [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-5-3) Lemma 5.3):** With $k = \lfloor d^{1/9}\rfloor$ (or $\lfloor d^{1/6}\rfloor$) and $m_T := \lfloor r_B / k^2\rfloor \in [\frac{r_B}{2 k^2}, \frac{r_B}{k^2}] \ge 16 K$, sample $T \subseteq [r_B]$ uniformly of size $m_T$ and set $y_b^{(T)} := k y_0$ ($b \in T$), $y_0$ ($b \notin T$) with $y_0 := \frac{K}{r_B N'}$. Then:
  1. $t_{\mathrm{tot}, B} = \frac{K}{N'}\big(1 + \frac{(k-1)m_T}{r_B}\big) \in [\frac{K}{N'}, \frac{2K}{N'}]$ is deterministic (in fact $\le \frac{5K}{4N'} \le \frac{5}{16}$ since $k \ge 4$, so $\frac{t_{-\ell}}{1 - t_{-\ell}} < \frac{2K}{N'}$); $\max_b \lambda_b^{(T)} = \frac{kK}{r_B} \le \frac{1}{4}$; $\sum_b (\lambda_b^{(T)})^2 \le \frac{2K^2}{r_B}$.
  2. For every $\mathbf s_B$ with $K_{\mathrm{nz}}(\mathbf s_B) \le 8K$ and every repeated label $b \in R_B(\mathbf s_B)$ ($n_b(\mathbf s_B) \ge 2$), $\mathbb P(b \in T \mid \mathbf s_B) \ge \frac{1}{5}$ (valid since $K \ge 4$).

Define $\mathrm{good}_1$ to be the set of query-label strings $\mathbf s = (\mathbf s_A, \mathbf s_B)$ such that:
- $1 \le K_{\mathrm{nz}}(\mathbf s_A) \le 8K$ and **$R_A(\mathbf s_A) = \emptyset$**;
- $1 \le K_{\mathrm{nz}}(\mathbf s_B) \le 8K$, $|R_B(\mathbf s_B)| \le m := \lfloor C_R K^2 / r_B\rfloor$, **$\Phi(\mathbf s_B) := \sum_{b \in R_B} 2\, n_b \ln(4 n_b) \le \frac{c_1}{4} d$** (note the exact factor **`2`** matching [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-1) Lemma 2.1(3)!), and $\max_b n_b(\mathbf s_B) \le d/4$.

<a id="lemma-5-1"></a>
> **Lemma 5.1 (`ASB-83` — Zero-Inflation Signal & Bad-String Bounds) [`PROVED`].** *Under $\bar p(\mathbf s) = p_A(\mathbf s_A)\mathbb E_T[p_{\vec y^{(T)}}(\mathbf s_B)]$, for all $d \ge d_0$:*
> 1. **Repeated-switch overlap $E_{S,R}$:** Testing $\Pi_{\Phi^-}^{P_C F_C}\otimes P_{S,T}$ on $\rho^{(T)}$, where $P_{S,T}$ projects onto $\operatorname{span}\{[\mathring U_a, \mathring V_b] : a \in [r_A], b \in T\}$, kills $V_0, V_{B,R}, V_{A_S}, V_{B_S}$ identically and obeys
>    $$E_{S, R} \;\le\; \frac{25}{2}\,\frac{K^2}{k M' N'} + \frac{25}{4}\,\varepsilon. \tag{5.4}$$
> 2. **Good-string simple-switch signal:** Using $C_3(\lambda) := \sum_{m=2}^\infty \frac{\lambda^{m-2}}{m!} 6 m^{3/2}$ with exact values $C_3(1/400) = 8.498284\ldots < \mathbf{8.5}$ and $C_3(1/4) = 9.918555\ldots < \mathbf{10}$, together with the $\mathcal E_{\mathrm{all}}^c$ tail rate **`10.1188`** from (3.3),
>    $$E_{S, S} \;\ge\; \frac{1}{4}\,\frac{K^2}{M' N'} - C_E\,\varepsilon.$$
> 3. **Single-oracle & orthogonal weights ([`13`](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-2) Lemma 3.2):** $E_{A_S} \le C_3'(\frac{K}{M'} + \varepsilon)$, $E_{B_S} + E_{B,R} \le C_3'(\frac{K}{N'} + \varepsilon)$, and $E_\perp \le 4 e \varepsilon$.

*Proof.* For (1): on $b \in T$, the ideal switch weight is at most $\frac{K}{M'}\cdot m_T k y_0 \le \frac{K^2}{k M' N'}$. For $b \notin T$, $V_b$ is independent of $(V_T, \vec U)$; for any normalized traceless matrix $X$ ($\frac{1}{d}\operatorname{Tr}(X^\dagger X) = 1$, so $\|X\|_F^2 = d$), using $\mathbb E_{\mathrm{SU}(d)}[(V_b)_{ij}(V_b)_{kl}^*] = \frac{1}{d}\delta_{ik}\delta_{jl}$ and tracelessness of $[X^\dagger, U_a]$ gives
$$\mathbb E_{V_b}\!\left[\Big|\big\langle X \,\big|\, \tfrac{1}{2}[U_a, V_b]\big\rangle\Big|^2\right] \;=\; \frac{1}{4 d^3}\big\|[X^\dagger, U_a]\big\|_F^2 \;\le\; \frac{1}{d^2}\|X\|_F^2 \;<\; \frac{1}{d_a}\|X\|_F^2.$$
Summing over an orthonormal basis of $\operatorname{ran}(P_{S,T})$ ($\dim \le r_A m_T$) gives $\mathbb E[\operatorname{Tr}(P_{S,T}|\psi_{a,b}^-\rangle\langle\psi_{a,b}^-|)] \le \frac{r_A m_T}{d_a} \le \frac{401 c_K^2 c_0 d^2}{k^2 d_a} \le \frac{1}{k}$. Dividing by $\mathbb P(b \in T \mid \mathbf s_B) \ge \frac{1}{5}$ and using $\|G_{\mathrm{all}} - I\|_{\mathrm{op}} \le \frac{1}{4}$ ($\frac{5}{4}\cdot 5 = \frac{25}{4}$) yields (5.4).

For (2): testing $\Pi_{\Phi^-}^{P_C F_C}$ gives ideal value $\frac{1}{2}(1 - O(d^{-2})) x_{\mathrm{tot}} t_{\mathrm{tot}, B} \ge \frac{1}{2}(1 - O(d^{-2}))\frac{K^2}{M'N'}$. Bad strings contribute:
- On $A$: $K_{\mathrm{nz}}(\mathbf s_A) > 8K$ gives $\le 10^{-3}(\frac{K^2}{M'N'} + \varepsilon)$; $R_A(\mathbf s_A) \ne \emptyset$ via univariate Bernstein on $g_{A,a}(z) \le \frac{1}{2}(z + \frac{K}{M'})\frac{2K}{N'} + \varepsilon$ gives $\le \frac{C_3(1/400) K^2}{r_A}(\frac{K^2}{M'N'} + \varepsilon) \le 0.021246(\frac{K^2}{M'N'} + \varepsilon) < 0.025(\frac{K^2}{M'N'} + \varepsilon)$.
- On $B$: [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-5-3) Lemma 5.3 on $g_{B,b}^{(T)}(z) \le \frac{1}{2}\frac{K}{M'}(z + \frac{2K}{N'}) + \varepsilon$ gives $\le \frac{2 C_3(1/4)}{C_R}(\frac{K^2}{M'N'} + \varepsilon) \le 0.099186(\frac{K^2}{M'N'} + \varepsilon) \le 0.10(\frac{K^2}{M'N'} + \varepsilon)$ for $|R_B| > m$; for $\Phi(\mathbf s_B) > \frac{c_1}{4} d$, Markov's inequality yields $\le O\big(\frac{K^2}{d r_B}\big)(\frac{K^2}{M'N'} + \varepsilon) = O(d^{-7/9})(\frac{K^2}{M'N'} + \varepsilon)$.
- Event $\mathcal E_{\mathrm{all}}^c$: by (3.3) with exact factor-`2` $\Phi(\mathbf s_B)$, the tail is at most $\sqrt{20}\, e^{-10.1188\, d} \ll 10^{-100}$.

Subtracting all bad-string slices leaves $E_{S,S} \ge \frac{1}{4}\frac{K^2}{M'N'} - C_E\varepsilon$. Part (3) is [`13`](13-unrestricted-multi-unitary-joint-bounds.md#lemma-3-2) Lemma 3.2 (no $1/k$ factor is needed on $E_{B,R}$). $\square$

### 5.4 Step 2: Frozen-$V_{R_B}$ Subspaces, Four Algebraic Engines (Lemma 5.2), and Exhaustive Partition

Fix $\mathbf s \in \mathrm{good}_1$ (with $K_A' := |S_A| \le 8K$ simple $A$-slots, $K_B' := |S_B| \le 8K$ simple $B$-slots, $L := K_A' + K_B'$, and $|R_B| \le m$) and freeze $V_{R_B}$ satisfying [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md#lemma-2-2) Lemma 2.2 ($\|G_{R_B}^\circ - I\|_{\mathrm{op}} \le \frac{1}{4}$, $\|G_{0R} - I\|_{\mathrm{op}} \le \frac{1}{4}$, $\|H_{R_B}^\circ\|_{\mathrm{op}} \le \frac{1}{4}$, $\max_{b \in R_B}\frac{|\operatorname{Tr} V_b|}{d} \le \frac{1}{4}$, hence $\|\mathring V_b\|_{\mathrm{op}} \le \frac{5}{4}$). Let $\mathcal U_{R_B}^{\mathrm{sym},0} := \operatorname{span}\{\hat v_b^*, \hat v_b^\top : b \in R_B\}$ ($\dim D \le 2m$) with trace-orthonormal basis $\{q_u\}_{u=1}^D$ satisfying $\sum_{u=1}^D q_u q_u^\dagger \preceq 12 m I_d$. Average over the independent simple Haar unitaries $\{U_a : a \in S_A\}, \{V_b : b \in S_B\}$. On each branch $\tau \in S_L$ of the frozen-$V_{R_B}$ comb $\hat W_{\mathbf s}^{(\tau)}(V_{R_B})$, there are **6 canonical subspaces**:
- **Non-signal (on $|+\rangle_{P_C}$):**
  - $V_{0R} := V_0 \oplus V_{B,R}$ ($M_1 := 1 + |R_B| \le 1 + m$): $V_c(f) := \frac{1}{\sqrt{2d}}(v_c^\top |f\rangle)_{P_T}$ ($v_0 := I_d$, $v_b := \mathring V_b$ for $b \in R_B$).
  - **$V_{A_i}^{\mathrm{bare}}$** ($i \in S_A$): $V_{A_i}^{\mathrm{bare}}(f) := \frac{1}{\sqrt{2d}}|\Phi^+\rangle_{P_T A_{i,I}}|f\rangle_{A_{i,O}}$. Crucially, $V_0 \oplus V_{A_i}^{\mathrm{adj}} = V_0 \oplus V_{A_i}^{\mathrm{bare}}$ span the **exact same subspace**, and $V_{A_i}^{\mathrm{bare}}$ preserves exact same-pair cancellation $\mathcal A_{A_i^{\mathrm{bare}}, (i,j)}(X^{(i,j)}) = 0$ on both $S_0$ and $S_1$.
  - $V_{B_j}$ ($j \in S_B$): standard adjoint $V_{B_j}(f)$.
- **Signal (on $|-\rangle_{P_C}$):**
  - $V_{S,S}$ ($p = (i, j) \in S_A \times S_B$, born at $\max(\mathrm{pos}(A_i), \mathrm{pos}(B_j))$): standard $S_{-,p}(f)$.
  - $V_{S,R}$ ($i \in S_A, b \in R_B$, born at $\mathrm{pos}(A_i)$):
    $$S_{0,(i,b)}(f) := \frac{1}{\sqrt{2d}}|\Phi^+\rangle_{P_T A_{i,I}}(\mathring V_b^\top |f\rangle)_{A_{i,O}}, \qquad S_{1,(i,b)}(f) := \frac{1}{\sqrt{2d}}|\mathring V_b\rangle_{P_T A_{i,I}}|f\rangle_{A_{i,O}}, \qquad S_{-,(i,b)} := S_{0,(i,b)} - S_{1,(i,b)}. \tag{5.5}$$
    With $P_i := \sum_{b \in R_B}|\mathring V_b\rangle\langle\mathring V_b|_{P_T A_{i,I}}$, exact pairwise overlap $\|P_i P_{i'}\|_{\mathrm{op}} \le \frac{25}{16}\frac{m}{d}$ ($i \ne i'$) yields $\|\sum_{i \in S_A} P_i\|_{\mathrm{op}} \le \frac{5}{4} p_{\mathrm{sum}}$, where $p_{\mathrm{sum}} := 1 + \frac{25}{16}\frac{K_A' m}{d} = 1 + O(d^{-2/9}) = O(1)$. (Similarly put $p_{\mathrm{sum}, M_1} := 1 + \frac{25}{16}\frac{K_A' M_1}{d}$.)

Write $g_0 := g_R := \frac{4}{3}$ and $g_K := \frac{16}{9}$ for the inverse-Gram upper bounds $\|G_{0R}^{-1}\|_{\mathrm{op}}, \|(G_{R_B}^\circ)^{-1}\|_{\mathrm{op}} \le \frac{4}{3}$ and $\|(G_{0R}\otimes (G_{R_B}^\circ)^\top)^{-1}\|_{\mathrm{op}} \le \frac{16}{9}$.

<a id="lemma-5-2"></a>
> **Lemma 5.2 (`ASB-83` — Four Frozen-Collision Algebraic Engines, Arbitrary $\mathcal H_{\mathrm{aux}}$) [`PROVED`].**
> 1. **Exact Kronecker $S_{1,b}$ synthesizer (zero 4-point Weingarten):** For $\mathbf X = [X_{c,b}]_{c \in 0R,\, b \in R_B}$, set
>    $$Z_{0R, SR, i}(\mathbf X) \;:=\; -4d\sum_{c \in 0R}\sum_{b \in R_B}\sum_{f=0}^{d-1} V_c(f)\, X_{c,b}\, S_{1,(i,b)}(f)^\dagger. \tag{5.6}$$
>    Since $\operatorname{Tr}(\mathring V_b) = 0 \implies \langle\mathring V_b|\Phi^+\rangle = 0$, $Z_{0R, SR, i}$ vanishes **identically** on $S_{0,(i,b')}$, and its action on $S_{-,(i,b')}$ is the exact Kronecker product $G_{0R}\otimes (G_{R_B}^\circ)^\top \in [\frac{9}{16}, \frac{25}{16}]$ (ordered $(G_{R_B}^\circ)^\top \otimes G_{0R}$ under row-major vectorization on $(c, b)$). Pre-multiplying $\mathbf X$ by its inverse gives an exact right inverse obeying $\|Z_{0R, SR, i}\|_{\mathrm{op}} \le 4 g_K\sqrt{3 M_1}\,\|\mathbf X\|_{\mathrm{op}}$ for arbitrary $\mathcal H_{\mathrm{aux}}$.
> 2. **Exact 3-regime $V_{A_i}^{\mathrm{bare}} \times V_{S, R_i}$ annihilation (including 12th block `C_{sf_SR}`):**
>    - *$r = \mathrm{pos}(A_i)$:* $\mathcal A_{A_i^{\mathrm{bare}}, SR_i}(\mathcal Q_{R_B}^{A_{i,O}}(H)) = 0$ identically (as $\mathcal Q_{R_B}^{A_{i,O}}$ kills $I_{A_{i,O}}$ and $\mathring V_b^\top$).
>    - *$r < \mathrm{pos}(A_i)$ ($H$ trivial on $A_i$):* $\mathcal A_{A_i^{\mathrm{bare}}, S_{0,(i,b)}}(H) = \frac{\operatorname{Tr}(\mathring V_b^\top)}{2 d^2}\operatorname{Tr}_{P_T}[H] = 0$ always, and $\mathcal A_{A_i^{\mathrm{bare}}, S_{1,(i,b)}}(H) = \frac{1}{2d}\operatorname{Tr}_{P_T}[(\mathring V_b^*)^\dagger H] = 0$ identically whenever $H \in \operatorname{im}(\widetilde{\mathcal Q}_{R_B}^{P_T})$.
>    - *$r > \mathrm{pos}(A_i)$ (causal wire $Y_r \ne A_{i,O}$ — 12th block **`C_{sf_SR}`**):* Define
>      $$Z_{A_i, SR_i, r}(\mathbf T) \;:=\; -4d\sum_{b \in R_B, f} V_{A_i}^{\mathrm{bare}}(f)\, T_b\, S_{1,(i,b)}(f)^\dagger \;=\; -2\,|\Phi^+\rangle_{P_T A_{i,I}}\sum_{b \in R_B} T_b\langle\mathring V_b|_{P_T A_{i,I}}\otimes I_{A_{i,O}}. \tag{5.7}$$
>      Pre-inverting by $(G_{R_B}^\circ)^\top$: (i) $\mathcal A_{A_i^{\mathrm{bare}}, SR_i}(Z_{A_i, SR_i, r}(\mathbf T)) = +\mathbf T$ (since $S_- = S_0 - S_1$, so subtracting $Z$ cancels $\mathbf T$), (ii) $\|Z_{A_i, SR_i, r}\|_{\mathrm{op}} \le 2 g_R\sqrt{5/4}\,\|\mathbf T\|_{\mathrm{row}}$, (iii) $\mathcal A_{A_i^{\mathrm{bare}}, SR_i}(Z^\dagger) = 0$ identically (since $\langle\Phi^+|\mathring V_b\rangle = 0$), and (iv) since $Y_r \notin \{P_T, A_{i,I}, A_{i,O}\}$, both $\operatorname{Tr}_{Y_r}[Z] = 0$ and $\mathcal Q_{R_B}^{A_{i',O}}(Z) = Z$ hold automatically whenever $\mathbf T$ satisfies them.
> 3. **Exact Parseval & Pythagorean identity (any wire $w$, arbitrary $\mathcal H_{\mathrm{aux}}$):** With $M_u := \frac{1}{d}\operatorname{Tr}_w[q_u^\dagger Z]$ and $M_0 := \frac{1}{d}\operatorname{Tr}_w[Z]$,
>    $$\frac{1}{d}\operatorname{Tr}_w[Z Z^\dagger] = \frac{1}{d}\operatorname{Tr}_w\!\big[\mathcal Q_R^w(Z)\mathcal Q_R^w(Z)^\dagger\big] + \frac{1}{d}\operatorname{Tr}_w\!\big[\mathcal P_R^w(Z)\mathcal P_R^w(Z)^\dagger\big] + M_0 M_0^\dagger, \qquad \sum_{u=1}^D M_u^\dagger M_u \preceq \frac{1}{d}\operatorname{Tr}_w[Z^\dagger Z], \tag{5.8}$$
>    and by block Cauchy–Schwarz + $\sum_{u=1}^D q_u q_u^\dagger \preceq 12 m I_d$,
>    $$\|\mathcal P_R^w(Z)\|_{\mathrm{op}} \;\le\; \sqrt{12 m}\,\Big\|\frac{1}{d}\operatorname{Tr}_w[Z^\dagger Z]\Big\|_{\mathrm{op}}^{1/2}. \tag{5.9}$$
> 4. **3-line CP-map multi-slot $\mathcal P_{R_B}^{A_{i,O}}$ bounds (arbitrary $\mathcal H_{\mathrm{aux}}$, zero extra $\sqrt m$ or $\sqrt{K_A'}$):** Let $P_{xy,ab} := \frac{1}{d}\sum_{u=1}^D (q_u)_{xy}(q_u^*)_{ab}$ and $(K_{y,b})_{x,a} := P_{xy,ab}$. The CP map $\Phi(Y) := \sum_{y,b} K_{y,b} Y K_{y,b}^\dagger$ satisfies $[\Phi(I)]_{x,x'} = \frac{1}{d}\sum_u (q_u q_u^\dagger)_{x,x'} \preceq \frac{12 m}{d} I_d$, and the kernel $S_{xf, x'f'} := \sum_{y,a} P_{xy,af} P_{x'y,af'}^*$ obeys $\langle\Psi|S|\Psi\rangle = \frac{1}{d^2}\|\sum_u q_u^\dagger \Psi q_u\|_F^2 \le \frac{(12 m)^2}{d^2}\|\Psi\|_F^2$. Applying Cauchy–Schwarz with $\sum_{c \in 0R}\sum_f V_c(f) V_c(f)^\dagger \preceq \frac{M_1}{d} I$, (4.7), and $\|\sum_i P_i\|_{\mathrm{op}} \le \frac{5}{4} p_{\mathrm{sum}}$ yields:
>    $$\Big\|\sum_{i \in S_A}\mathcal P_{R_B}^{A_{i,O}}(Z_{0R, SS, i})\Big\|_{\mathrm{op}} \;\le\; 4\sqrt{6}\, g_0\,\frac{\sqrt{m M_1 K_B'}}{d}\sqrt{1 + \frac{2 K_A'}{d}}\,\|\mathbf X\|_{\ell_2}, \tag{5.10}$$
>    $$\Big\|\sum_{i \in S_A}\mathcal P_{R_B}^{A_{i,O}}(Z_{0R, SR, i})\Big\|_{\mathrm{op}} \;\le\; 12\sqrt{10}\, g_K\,\frac{\sqrt{M_1}\, m\,\sqrt{p_{\mathrm{sum}}}}{d}\,\|\mathbf X\|_{\ell_2}. \tag{5.11}$$
>    *(In (5.11), the tighter constant $15\sqrt{5} < 12\sqrt{10}$ also holds.)* $\square$

**Exhaustive causal-comb linear equation partition (`0..11`).** Every cross-block equation $\mathcal A_{\alpha, \mathrm{sig}}(D_r) = 0$ for $\alpha \in \{0R, A_i^{\mathrm{bare}}, B_j\}$, $\mathrm{sig} \in \{SS = (i', j'),\, SR = (i', b)\}$, and tag $r \ge s_{\min}(\alpha, \mathrm{sig})$ is assigned **uniquely**:

| Signal | Non-signal $\alpha$ | Regime of tag $r$ | Handled by Block |
| :--- | :--- | :--- | :--- |
| `SS` ($s_p := \max(\mathrm{pos}(A_{i'}), \mathrm{pos}(B_{j'}))$ ) | `0R` | $r = s_p$ / $r > s_p$ | `0`: `B1_0R_SS` ($\ell_2$) / `4`: `C_0R_SS` ($\ell_1 + \ell_2$) |
| `SS` | $\tau_r$ (self) | $s_p = r$ / $s_p < r$ | `1`: `B1_sf_SS` ($\ell_2$) / `3`: `B2_sf_SS` ($\ell_2$) |
| `SS` | $< r$ ($\ne 0R$) | $s_p = r$ / $s_p < r$ | `2`: `B1_pr_SS` ($\ell_2$) / `5`: `C_pr_SS` ($\ell_1 + \ell_2$) |
| `SR` ($s_{i'} := \mathrm{pos}(A_{i'})$) | `0R` | $r = s_{i'}$ / $r > s_{i'}$ | `6`: `B1_0R_SR` ($\ell_2$) / `9`: `C_0R_SR` ($\ell_1 + \ell_2$) |
| `SR` | $A_{i'}^{\mathrm{bare}}$ (same $i'$) | $r < s_{i'}$ / $r = s_{i'}$ / $r > s_{i'}$ | Auto $0$ via $\widetilde{\mathcal Q}_{R_B}^{P_T}$ / Auto $0$ via $\mathcal Q_{R_B}^{A_{i',O}}$ / **`11`: `C_sf_SR`** ($\ell_1 + \ell_2$) |
| `SR` | $\tau_r \ne A_{i'}^{\mathrm{bare}}$ ($r > s_{i'}$) | $r > s_{i'}$ (both $A_i$ & $B_j$) | `8`: `B2_sf_SR` ($\ell_2$) |
| `SR` | $< r$ ($\ne 0R, A_{i'}^{\mathrm{bare}}$) | $r = s_{i'}$ / $r > s_{i'}$ | `7`: `B1_pr_SR` ($\ell_2$) / `10`: `C_pr_SR` ($\ell_1 + \ell_2$) |

### 5.5 Step 3: Coupled 17×17 Operator-Norm Contraction $I - E_{17}$

Project the tagged base witness by $D_{\mathrm{base}, s}^{(\tau)} := \widetilde{\mathcal Q}_{R_B}^{P_T}\mathcal Q_{R_B}^{A_{i,O}}(X_{\mathrm{base}, s}^{(\tau)})$ for $\tau_s = A_i$, and $\widetilde{\mathcal Q}_{R_B}^{P_T}(X_{\mathrm{base}, s}^{(\tau)})$ for $\tau_s = B_j$. Apply the same projector at every tag $s$ to the 12-block correction sum (on C-blocks `4, 5, 9, 10, 11`, $\mathcal P_{\tau_{s,O}}$ and $\mathcal P_{R_B}^{A_{i,O}}$ vanish automatically). To avoid the decoupled $\ell_1 \to \ell_2$ leak documented in §6.3, **couple** the 5 $\ell_2(r)$ C-block norms (`12..16`, corresponding to `4, 5, 9, 10, 11`) directly into a single **17×17 linear system $(I - E_{17})\mathbf x = \mathbf b_{17}$**: every same-slot coupling (`C -> B` and `C -> C_{\ell_2}`) multiplies $x_{C,\ell_2}$ (`12..16`), whereas only up-routing ($r < s$) multiplies $x_{C,\ell_1}$ (`4, 5, 9, 10, 11`).

**Seven exact arbitrary-$\mathcal H_{\mathrm{aux}}$-safe operator-norm sub-lemmas built into $E_{17}$** (never using a false $O(1/d)$ trivial-slot bound on `i = 0, 1, 2`, where $Y = \mathrm{SWAP}_{P_T, B_{j,O}}$ achieves $\frac{d}{2\sqrt{d^2-1}} \to \frac{1}{2}$!):
1. **Direct $\mathcal P_{R_B}^{P_T}$ bound (3 lines):** $\|\mathcal A_{0R, P_s}(\mathcal P_{R_B}^{P_T}(Y))\|_{\mathrm{op}} \le 4\sqrt{12 m}\,\frac{\sqrt{M_1}}{d}\|\frac{1}{d}\operatorname{Tr}_{P_T}[Y Y^\dagger]\|_{\mathrm{op}}^{1/2}$ (keeping $\operatorname{Tr}_{P_T}[Y Y^\dagger]$ distinct from $\operatorname{Tr}_{P_T}[Y^\dagger Y]$ for non-Hermitian $Y$!). Crucially, we use the **exact** bound `trPT_ZZH_u[j] = z_sum[j]` (**no** false $1/\sqrt{d}$ factor, which fails by exact $\sqrt{d}$ on DFT $\mathrm{SU}(d)$ unitaries!).
2. **Direct `SR -> SS` up-routing (5 lines):** For $W_{c',(c,f,g)} := (v_{c'}^* v_c)_{g,f}$, $\|W\|_{\mathrm{op}} \le \sqrt{\|\sum_c v_c^\top v_c^*\|_{\mathrm{op}}\, d\,\|G_{0R}\|_{\mathrm{op}}} \le \frac{5\sqrt 5}{8}\sqrt{M_1 d}$, combined with $\sum_g S_c(g)^\dagger P_{i'} S_c(g) = \frac{1}{2d}\operatorname{Tr}_{P_T}[P_{i'}]$, yielding $C_{\mathrm{dir}, SR}\, m_j (\sqrt{K_A' m} + \sqrt{K_B'\,\mathrm{bell}_B})/d$ with $C_{\mathrm{dir}, SR} := 4 g_K (\frac{25}{16})\sqrt{5}$ and $\mathrm{bell}_B := 1 + 2 K_B'/d$.
3. **Double Bell-monogamy adjoint $Z_{9,r}^\dagger \to \text{SS}$ (4 lines; includes $\sum_{i'<s} Z_{6,i'}^\dagger$ as a special case):**
   - For $\tau_s = A_i, S_0$: (i) $|\Phi_g\rangle = \sum_{j \in S_{B,<s}, q}|q\rangle_{A_{i,O}} P_{\mathrm{adj}}^{B_j}|q, g\rangle_{B_j}|\phi_j\rangle$ satisfies $\sum_g \|\Phi_g\|^2 \le d^2\mathrm{bell}_B\|\phi\|^2$ by Bell monogamy on $A_{i,O}$ (zero $K_B'$!); (ii) $|\omega_{i',b,c,g}\rangle = X_{c,i',b}^\dagger|\Phi_g\rangle$ obeys $\sum_{i',b,c,g}\|\omega\|^2 \le M_1\|\mathbf X\|_{\mathrm{op}}^2 d^2\mathrm{bell}_B\|\phi\|^2$; (iii) in the outer map, $\widetilde Q_{i'} := \sum_c |v_c^\dagger\rangle\langle v_c^\dagger|_{A'_{i',O} A_{i,I}}$ commutes with $P_{i'}$ and satisfies $\|\sum_{i'}\widetilde Q_{i'}\|_{\mathrm{op}} \le \frac{5}{4} p_{\mathrm{sum}, M_1}$ by Bell monogamy on $A_{i,I}$ (zero $K_A'$!), while $\operatorname{Tr}_{P_T}[(v_{c'}^\top v_{c'}^*) P_{i'}] \preceq (\frac{25}{16})^2 \frac{m}{d} I$. Thus
     $$\big\|\mathcal A_{0R, P_s}^{S_0}(Z_{9,r}^\dagger)\big\|_{\mathrm{op}} \;\le\; \frac{25\sqrt 5}{32}\frac{d}{d_a} M_1\sqrt{m}\,\sqrt{p_{\mathrm{sum}, M_1}\,\mathrm{bell}_B}\,\|\mathbf X\|_{\mathrm{op}}. \tag{5.12}$$
   - For $\tau_s = A_i, S_1$ (and symmetrically $\tau_s = B_j, S_0$): Bell monogamy on $A_{i,I}$ kills $K_B'$ and Bell monogamy on $A_{i,O}$ via $R_{i',c'} = \sum_b |\mathring V_b v_{c'}^\dagger\rangle\langle\mathring V_b v_{c'}^\dagger|$ kills $K_A'$, yielding $O(\frac{d}{d_a} M_1^{3/2}\sqrt{p_{\mathrm{sum}, M_1}\mathrm{bell}_B})\|\mathbf X\|_{\mathrm{op}}$ (with prefactor $C_{\mathrm{adj}, SR} := 2 g_K (\frac{25}{16})^2\sqrt{5}\,\frac{d}{d_a}$). For $i = 2$, Cauchy–Schwarz over $k \in [L]$ multiplies by $\sqrt{L}$.
4. **Exact zero-$M_1$ identity (when $f = f'$ is equated):**
   $$\sum_{f=0}^{d-1} V_c(f)^\dagger V_{c'}(f) \;=\; \frac{1}{2}(G_{0R})_{c,c'} \qquad (\forall\, c, c' \in 0R). \tag{5.13}$$
5. **Tight single-slot $\mathcal P_{R_B}^{A_{i,O}}$ for $j = 3, 8$:** Replacing naive $\sqrt{m}/d$ (violated by exact DFT diagonal $\mathrm{SU}(d)$ unitaries achieving $4m/d$), we set $q_s[3] = (4 + 24 m)\sqrt{2\rho_{P,\mathrm{all}}}/d$, $q_s[8] = g_R(4 + 24 m)\sqrt{2 p_{\mathrm{sum}}}/d$, and $q_u[3, 8] = \sqrt{K_A'}\, q_s[3, 8]$.
6. **Exact composed projectors:** Expanding $\widetilde{\mathcal Q}_{R_B}^{P_T}\mathcal Q_{R_B}^{A_{i,O}} = I - \mathcal P_{A_O} - \mathcal P_{R_B}^{A_O} - \mathcal P_{R_B}^{P_T} + \mathcal P_{A_O}\mathcal P_{R_B}^{P_T} + \mathcal P_{R_B}^{P_T}\mathcal P_{R_B}^{A_O}$, we retain **`2 p_pt + p_comp`** in both `qs_t` and `qu_t` (bounding `p_comp_s[j]` by $4 g\cdot 12 m\sqrt{2 M_1 K_{\max}}/d_a$ for `j=0,1,2`, $4 g\cdot 12 m^2\sqrt{2 M_1}/d_a$ for `j=6,7`, and $\sqrt{12 m}\, q_s[j]$ for `j=3,8`).
7. **Direct $V_{0R}^\dagger V_{A_i}^{\mathrm{bare}}$ overlap & repaired `z_self[11]`, `sq_t_s`:** Direct contraction gives
   $$\sum_{f=0}^{d-1} V_c(f)^\dagger V_{A_i}^{\mathrm{bare}}(f) \;=\; \frac{1}{2d}|v_c^\dagger\rangle_{A_{i,I} A_{i,O}} \;\implies\; v_{0R, A_b} := \frac{5}{4}\frac{\sqrt{M_1 K_A'}}{d}$$
   whenever $i_{0R} \ne j_{0R}$. We also include the exact factor $\sqrt{\mathrm{bell}_A p_{\mathrm{sum}}}$ in $z_{\mathrm{sum}}[11] = 2 g_R\sqrt{\frac{5}{4}\mathrm{bell}_A p_{\mathrm{sum}}}$ ($\mathrm{bell}_A := 1 + 2 K_A'/d$) and the exact row factor $\sqrt{\rho_{P,\mathrm{all}}}$ ($i \in \{4, 5\}$), $\sqrt{p_{\mathrm{sum}}}$ ($i \in \{9, 10\}$), $\sqrt{\mathrm{bell}_A p_{\mathrm{sum}}}$ ($i = 11$) in `sq_t_s`.

With conservative base vector $\mathbf b_{12} = \big[\frac{8\sqrt{L M_1}}{d},\, \frac{8\sqrt L}{d},\, \frac{8\sqrt L}{d},\, \frac{8\sqrt L}{d},\, \frac{8 L\sqrt{L M_1}}{d_a},\, \frac{8 L\sqrt L}{d_a},\, \frac{8\sqrt{K_A' M_1}}{d},\, \frac{8\sqrt{K_A'}}{d},\, \frac{8\sqrt{K_A' K_B' m}}{d_a},\, \frac{8 L\sqrt{K_A' M_1 m}}{d_a},\, \frac{8 L\sqrt{K_A' m}}{d_a},\, \frac{8 L\sqrt{K_A' m}}{d_a}\big]$ and $b_{12+r} = b_{c_r}/\sqrt{L}$, exact symbolic `Fraction` arithmetic at $b = \mathbf{5/9}$ gives:
- **Strictly negative maximal degree:** $\max_{0 \le i,j \le 16}\deg_d(E_{17}[i,j]) = \mathbf{-\frac{2}{9} < 0}$!
- **Converged block exponents:** $x_0, x_6 = \Theta(d^{-11/18} c_K^{3/2})$; $x_1, x_2, x_3, x_7 = \Theta(d^{-13/18} c_K^{1/2})$; $x_4, x_5, x_9, x_{10}, x_{11} = \Theta(d^{-5/6} c_K^{9/2})$; $x_8, x_{12}, \dots, x_{16} = \Theta(d^{-10/9} c_K^4)$.
- For all $d \ge 2\times 10^{44}$: $\|E_{17}\|_1 \le 2.22\times 10^{-20}$ ($\le 1.59\times 10^{-15}$ for $d \ge 3\times 10^{29}$) and $\|H_{\mathrm{corr}}\|_{\mathrm{op}} \le 5.10\times 10^{-31} \ll 1$, so $P_{S,S} M_{\mathrm{tot}}^{(\tau)} P_{S,S} \succeq \frac{3}{4} P_{S,S}$ and $\|M_{\mathrm{tot}}^{(\tau)}\|_{\mathrm{op}} \le 7$ (in fact $\le 5.01$). *(Live 6-branch non-unitary dynamic-order Wechsler comb verified at $d = 2$, 3 slots $(A_0, A_1, B_0)$, Kraus rank 2, frozen $V_1$: true traced early marginal $8.8245\times 10^{-3} > 0$, `|SUM| = 4.4669e-17`.)*

### 5.6 Step 4: Full Coupled All-$c$ 4×4 Variance System $I - W$ (Pure Elementary Cauchy–Schwarz!)

**Why all $c \in \{0, 1, \dots, m\}$ rows must be bounded together.** Because $M = I_{F_T}\otimes Z_{P_C}\otimes X$ acts trivially on $F_T$, projecting $D_r^2$ onto $V_0$ gives $P_0(I_{F_T}\otimes D_r^2)P_0 = P_0 \otimes \frac{1}{2d}\operatorname{Tr}_{P_T}[D_r^2]$. Inside $Z_{0,4,6,9}$, the summation index $f'$ on $V_c(f')$ differs from $f$ on $|f\rangle_{F_T}$, so **every** row $c = 0, 1, \dots, m$ enters $V_0$ with $\Theta(1)$ weight (bounding only $c = 0$ fails completely on $X_{c,b} = \delta_{c, b+1}$).

Accordingly, define the **all-$c$** $\ell_2(s)$ causal-trace norms $w_0, w_4, w_6, w_9$ for the four $0R$-blocks (`0: B1_0R_SS`, `4: C_0R_SS`, `6: B1_0R_SR`, `9: C_0R_SR`):
$$w_j \;:=\; \left(\sum_{s=1}^L \Big\|\frac{1}{d}\operatorname{Tr}_{\tau_{s, O}}\!\Big[\sum_{c \in 0R}\sum_{\mathrm{sig}} X_{j, s, c, \mathrm{sig}}\, X_{j, s, c, \mathrm{sig}}^\dagger\Big]\Big\|_{\mathrm{op}}\right)^{\!1/2} \qquad (j \in \{0, 4, 6, 9\}). \tag{5.14}$$
Using Minkowski's inequality in each norm $w_j$ yields a linear $4\times 4$ inequality $(I - W)\mathbf w \le \mathbf b_w$ with **zero Blocks 18–19 (`x_{1,\infty}, v_{2,\ell_2}`), zero $u$-blocks, and zero $K_B'$ Bell-monogamy removal**!

1. **4×4 Contraction matrix $W$:** With $f_0 := \frac{5}{4} g_0 = \frac{5}{3}$, $f_6 := \frac{5}{4} g_K = \frac{20}{9}$, $g_{RS} := 4 g_K\sqrt{(m + K_B')/d_a}$, row factors $\mathrm{fac}_{\mathrm{row}} = \big[\frac{5}{4}\sqrt{\rho_{P,\mathrm{all}}},\, \frac{5}{4}\sqrt{\rho_{P,\mathrm{all}}},\, \frac{5}{4}\sqrt{M_1 p_{\mathrm{sum}}},\, \frac{5}{4}\sqrt{M_1 p_{\mathrm{sum}}}\big]$ (including the **extra $M_1$ factor on $w_6, w_9$** arising from $\frac{1}{d}\operatorname{Tr}_{A_{i,O}}[\sum_b S_{0,(i,b)}(g) S_{0,(i,b)}(g')^\dagger] \preceq \frac{25 m}{32 d^2} I$!), and column projector factors (factor `2` absorbing composed $\mathcal P_{R_B}^{P_T}\mathcal P_{R_B}^{A_{i,O}}$)
   $$q_{w,0} = 2 f_0\sqrt{\frac{48 M_1^2(m+1)K_{\max}}{d_a}}, \quad q_{w,4} = 2 f_0\sqrt{\frac{48 M_1^2 m K_A' K_B'}{d_a}}, \quad q_{w,6} = 2 f_6\sqrt{\frac{48 M_1^2(m+1)^2}{d_a}}, \quad q_{w,9} = 2 f_6\sqrt{\frac{48 M_1^2 m^2 K_A'}{d_a}},$$
   set $W_{ri, cj} := (\mathrm{dir}_G)_{ri, cj} + \mathrm{fac}_{\mathrm{row}}[ri]\, q_{w, cj}$, where
   $$\mathrm{dir}_G \;:=\; \begin{pmatrix} g_{\mathrm{same}} f_0 & g_{\mathrm{rect}} f_0 & g_{RS} f_6 & g_{RS} f_6 \\ g_{\mathrm{rect}} f_0 & g_{\mathrm{all}} f_0 & g_{RS} f_6 & g_{RS} f_6 \\ g_{RS} f_0 & g_{RS} f_0 & 0 & \frac{2\sqrt{K_A' m}}{d_a} f_6 \\ g_{RS} f_0 & g_{RS} f_0 & \frac{2\sqrt{K_A' m}}{d_a} f_6 & \frac{2 K_A' m}{d_a} f_6 \end{pmatrix}. \tag{5.15}$$
   *Exponent check at $b = 5/9$:* Every entry satisfies $\deg_d(W_{ri, cj}) \le 0$; the **sole** $d^0$ entries are $W_{2,1}, W_{3,1} = \Theta\big(\sqrt{M_1^3 m K^2 / d^2}\big) = \Theta(c_K^5\, d^0)$, giving flat asymptotic $\|W\|_1 = \mathbf{6.853\times 10^{-20}}$ ($\le 7.85\times 10^{-20}$ for all $d \ge 2\times 10^{44}$, $\le 2.76\times 10^{-16}$ for $d \ge 3\times 10^{29}$).

2. **Complete forcing vector $\mathbf b_w$ (all 5 groups of restored terms, all verified at $d = 3, 5, 7, 9$ on DFT $\mathrm{SU}(d)$):**
   Let $\mathrm{tgt}_{V_0} := K_A' K_B' / d^4 \le 64 K^2 / d^4$ and $\mathrm{tgt}_{V_M} := K_B' / d^2 \le 8 K / d^2$, and denote same-slot solution norms $x_{\mathrm{sl}}[j] := x_{c(j)}$ for C-blocks and $x_j$ for B-blocks.
   - *(i) All-$c$ base RHS:* $12\sqrt{\mathrm{tgt}_{V_0}}$ ($w_0$, strictly $m$-independent because $\sum_{c\in 0R}|\hat v_c^*\rangle\langle\hat v_c^*| \preceq \frac{5}{4} I$), $12\sqrt{L K_A' K_B'}/d^3$ ($w_4$), $12\sqrt{K_A' K_B'^2 M_1 m / d^5}$ ($w_6$ — even with worst-case $K_B'^2$, $\mathrm{gap}_d = 0, \mathrm{gap}_{c_K} = +5$!), $12\sqrt{L K_A' K_B' M_1 m}/d^3$ ($w_9$).
   - *(ii) Same-slot $V_{0R}^\dagger V_{A_k}^{\mathrm{bare}}$ direct overlaps into $w_0$ ($j = 2$) and $w_6$ ($j = 7$) — exact 3-line zero-$M_1$ Loewner bound:* Writing $M_{c, k} := \sum_f V_c(f)^\dagger V_{A_k}^{\mathrm{bare}}(f) = \frac{1}{2d}|v_c^\dagger\rangle_{A_k}$, for each fixed $c \in 0R$ set $B_c := [M_{c,0}, \dots, M_{c, K_A'-1}]$ and $Y := [X_{k,p}]_{k;p}$ ($Y Y^\dagger \preceq \|Y\|_{\mathrm{op}}^2 I$). Then $\sum_p A_{c,p} A_{c,p}^\dagger = B_c (Y Y^\dagger) B_c^\dagger \preceq \|Y\|_{\mathrm{op}}^2 \sum_k M_{c,k} M_{c,k}^\dagger$. **Summing over $c = 0, \dots, m$** and using $\sum_{c=0}^m |v_c^\dagger\rangle\langle v_c^\dagger|_{A_k} \preceq \frac{5}{4} I_{A_k}$ gives (**zero $M_1$ factor!**):
     $$\sum_{c=0}^m \sum_p A_{c,p} A_{c,p}^\dagger \;\preceq\; \frac{5}{16}\frac{K_A'}{d^2}\|Y\|_{\mathrm{op}}^2\, I \tag{5.16}$$
     (preserved under the CP map $\frac{1}{d}\operatorname{Tr}_{s_O}$, zero $X_{\mathrm{copy}}$ issue!), applicable to diagonal pairs because $S_{0,p}(f)^\dagger S_{-,p}(g) = \frac{d}{2 d_a}\delta_{f,g}$ and $S_{1,(i,b)}(f)^\dagger S_{-,(i,b')}(g) = -\frac{1}{2d}\delta_{f,g}(G_{R_B}^\circ)_{b,b'}$ are strictly diagonal in $(f, g)$ (`err <= 1.25e-16`!). Off-diagonal pairs carry extra $g_{\mathrm{same}}/g_{\mathrm{rect}}/g_{RS}$ (`gap_d <= -11/9`), safely retaining $\sqrt{M_1}\, v_{0R, A_b}$. (This single $O(1)$ restored overlap accounts for the exact constant `2,332,917.6` in Table 5.2!)
   - *(iii) Same-slot adjoints $Z_j^\dagger$ (all 12 blocks):* Non-$0R$ blocks use raw $\sqrt{M_1}\cdot 4 g_K m_f / d\cdot x_{\mathrm{sl}}[j]$ ($m_f = \sqrt{M_1 m}$ for $j=11$, $\sqrt{M_1}$ else); $0R$ C-blocks $j = 4, 9$ use raw $4 g_K M_1^{3/2}/d\cdot x_{\mathrm{sl}}[j]$; $0R$ B-blocks $j = 0, 6$ use exact bounds `w4_same_adj6` ($M_1^2 m / d_a^2$ per SS pair, `gap_d = -5/9`), `w9/w6_same_adj6` ($\|Q_\Phi\|_{\mathrm{op}} = m M_1/(4 d^3) \implies M_1^2 m^2/d^4$ per SR slot, even $\times m$: `gap_d = -2/3`), and $Z_0^\dagger$ ($M_1^2 K_B'/d_a^2$ per SS pair, $M_1^2 m K_B'/d_a^2$ per SR slot).
   - *(iv) Same-slot projector adjoints (all 12 blocks):* Using exact $Z_{0,s}^\dagger Z_{0,s} \implies \frac{1}{d^2}\operatorname{Tr}_{P_T, s_O}[Z_{0,s}^\dagger Z_{0,s}] \preceq 4 g_0^2 (M_1 K_B' d / d_a^2) x_0^2$ (**no $1/d_a$ term!** — note $Z_{0,s}$ uses $S_0$, not $S_-$; it is $Z_{4,r}(S_0)$ with disjoint $r_O$ that carries $4 K_A' M_1 / d_a$), $\mathcal P_R^{A_{i,O}}(Z_{6,7})^\dagger \le C M_1 m^3/d^4$ (`gap_d <= -1`), $\mathcal P_R^{P_T}(Z_6)^\dagger \le C M_1^2 m^2/d^4$, $\mathcal P_R^{A_{i,O}}(Z_3)^\dagger \le 4 K_A' m / d^4$, and for inner-wire $\mathcal P_R^{P_T}(Z_{4,9})^\dagger$ the CP-monotonicity drop of $M_1$ (since $S_0$ enters $r_{O,\mathrm{in}}$ disjoint from outer traced $r_{O,\mathrm{out}}$).
   - *(v) Up-routing ($r < s$) into $w_0, w_6$ via elementary CS (zero $K_B'$ removal!):* Including `triv_w6` with the extra $M_1$ from $S_{0,(i,b)}$, direct non-$0R$ up-routing, and **naive** $0R$ direct up-routing (`w0_up_dir6`: $8 g_K\sqrt{L K_A' K_B' M_1^2 m}/d_a\cdot x_6$ [`gap_d = 0, gap_{c_K} = +10`]; `w0_up_dir0,4,9`; `w6_up_dir0`: $8 g_0\sqrt{K_A' L K_{\max} M_1^2 m}/d_a\cdot x_0$ — confirmed **one** $K_B'$ factor, not $K_B'^2$, since $\|\sum_{j=0}^{K_B'-1} S_{0,j}(f,p) S_{0,j}(f,p)^\dagger\|_{\mathrm{op}} \le \frac{K_B'}{2 d_a}$ and $\sum_j X_{c,j} X_{c,j}^\dagger \preceq x_{0,r}^2 I$ [`gap_d = 0, gap_{c_K} = +10`]; `w6_up_dir4,6,9`).

3. **Complete all-block $V_0, V_M, V_{BR}, c_S$ bounds (restoring every exact partial-trace norm):**
   Let $\mathrm{off}_0 := 1 + \frac{25}{16}\frac{M_1 K_{\max}}{d_a}$, $\mathrm{off}_4 := 1 + \frac{25}{16}\frac{M_1 K_A' K_B'}{d_a}$, $\mathrm{off}_9 := 1 + \frac{25}{16}\frac{M_1 K_A' m}{d_a}$.
   - **$V_0$ (`25x` CS over `1` base + `12` $Z_j$ + `12` $Z_j^\dagger$; exact Pythagorean (5.8) drops $\mathcal Q_R^{A_O}$ and $\widetilde{\mathcal Q}_R^{P_T}$):**
     $$V_0 \;\le\; 25\big(8\,\mathrm{tgt}_{V_0} + V_{0, Z Z^\dagger}^{(0R)} + V_{0, Z^\dagger Z} + V_{0, Z Z^\dagger}^{(\mathrm{ms})}\big), \tag{5.17}$$
     where $V_{0, Z Z^\dagger}^{(0R)} = 5 g_0^2(\mathrm{off}_0 w_0^2 + \mathrm{off}_4 w_4^2) + 5 g_K^2(w_6^2 + \mathrm{off}_9 w_9^2)$,
     $$\begin{aligned}
     V_{0, Z^\dagger Z} =\;& 4 g_0^2\!\left(\frac{M_1 K_B'}{d^3} + \frac{1}{d_a}\right) x_{\mathrm{sl}}[0]^2 + \frac{4 g_0^2 K_A' M_1}{d_a} x_{\mathrm{sl}}[4]^2 + \frac{4 g_K^2 m}{d_a} x_{\mathrm{sl}}[6]^2 + \frac{4 g_K^2 K_A' M_1 m}{d_a} x_{\mathrm{sl}}[9]^2 \\
     &+ 4\rho_M\!\left(\frac{K_B'}{d^3} + \frac{1}{d_a}\right)(x_{\mathrm{sl}}[1]^2 + x_{\mathrm{sl}}[2]^2) + \frac{4\rho_M K_A'}{d_a}(x_{\mathrm{sl}}[3]^2 + x_{\mathrm{sl}}[5]^2) \\
     &+ \frac{4 g_R^2\rho_M m}{d_a} x_{\mathrm{sl}}[7]^2 + \frac{4 g_R^2\rho_M K_A' m}{d_a}\big(x_{\mathrm{sl}}[8]^2 + x_{\mathrm{sl}}[10]^2 + x_{\mathrm{sl}}[11]^2\big),
     \end{aligned}$$
     and $V_{0, Z Z^\dagger}^{(\mathrm{ms})} = \frac{4\rho_M}{d_a}\big(x_{\mathrm{sl}}[1]^2 + L x_{\mathrm{sl}}[2]^2 + x_{\mathrm{sl}}[3]^2 + L x_{\mathrm{sl}}[5]^2 + L g_R^2 x_{\mathrm{sl}}[7]^2 + g_R^2 x_{\mathrm{sl}}[8]^2 + L g_R^2 x_{\mathrm{sl}}[10]^2 + K_A' g_R^2 p_{\mathrm{sum}} x_{\mathrm{sl}}[11]^2\big)$.
   - **$V_M, V_{BR}$ (`50x` CS because $\widetilde{\mathcal Q}_{R_B}^{P_T}(Z) = Z - \mathcal P_{R_B}^{P_T}(Z)$, plus explicit $q_s$ in $V_M$ since $V_{A_i}^{\mathrm{bare}}$ touches $A_{i,O}$):**
     $$V_M \le 50\!\left(8\,\mathrm{tgt}_{V_M} + \frac{8 m K_A' K_B'}{d^4} + V_{M, Z Z^\dagger}^{(0R)} + V_{M, 04} + V_{M, 69} + V_{M,\mathrm{ms}} + V_{M,\mathrm{proj}}\right),$$
     with $V_{M, Z Z^\dagger}^{(0R)} = 16 L M_1\big(g_0^2(\mathrm{off}_0 w_0^2 + \mathrm{off}_4 w_4^2) + g_K^2(w_6^2 + \mathrm{off}_9 w_9^2)\big)$, $V_{M, 04} = 10 g_0^2\big((\frac{K_A' K_B'}{d_a} + \frac{1}{d})x_{\mathrm{sl}}[0]^2 + M_1 K_A'(\frac{K_A' K_B'}{d_a} + \frac{1}{d})x_{\mathrm{sl}}[4]^2\big)$, $V_{M, 69} = \frac{20 g_K^2 M_1 m L}{d_a}(x_{\mathrm{sl}}[6]^2 + K_A' x_{\mathrm{sl}}[9]^2)$, $V_{M,\mathrm{ms}} = 16\rho_M\big(x_{\mathrm{sl}}[1]^2 + x_{\mathrm{sl}}[2]^2 + x_{\mathrm{sl}}[3]^2 + x_{\mathrm{sl}}[5]^2 + g_R^2(x_{\mathrm{sl}}[7]^2 + x_{\mathrm{sl}}[8]^2 + x_{\mathrm{sl}}[10]^2 + \mathrm{bell}_A p_{\mathrm{sum}} x_{\mathrm{sl}}[11]^2)\big)$, and $V_{M,\mathrm{proj}} = 4\sum_{j=0}^{11}(q_s[j] + 2 p_{\mathrm{pt}, s}[j] + p_{\mathrm{comp}, s}[j])^2 x_{\mathrm{sl}}[j]^2$. Analogously, $V_{BR}$ replaces $8\,\mathrm{tgt}_{V_M}$ by $0$ (using $\frac{8 m K_A' K_B'}{d^4}$ from $\|V_{B,R}^\dagger \Pi_{\Phi^+} V_{B,R}\|_{\mathrm{op}} \le \frac{2m}{d^2}$), drops the factor $L$ in $V_{BR, Z Z^\dagger}^{(0R)}$, uses $10 g_0^2 M_1\big((\frac{M_1 K_B'}{d^3} + \frac{1}{d_a})x_{\mathrm{sl}}[0]^2 + \frac{K_A' M_1}{d_a} x_{\mathrm{sl}}[4]^2\big)$, and replaces $L$ by $M_1$ in $V_{BR, 69}$. Finally $c_S := 50\big(10 g_K^2 M_1(x_{\mathrm{sl}}[6]^2 + p_{\mathrm{sum}} x_{\mathrm{sl}}[9]^2) + 10 g_0^2(\mathrm{bell}_B x_{\mathrm{sl}}[0]^2 + M_1 K_A' x_{\mathrm{sl}}[4]^2) + 8\rho_M\mathrm{bell}_B\sum_{j \notin 0R} x_{\mathrm{sl}}[j]^2\big) \to 0$.

#### Table 5.1 — Exact Symbolic Exponent Gaps $\deg_d(\text{term}) - (2b - 4)$ in $V_0$ (Zero/Negative = Valid; Bold Positive = Blowup)

| $V_0$ Term | Exact Scaling | $b = 1/2$ (`ASB-46`) | **$b = 5/9$ (`ASB-83`, `PROVED`)** | $b = 4/7$ (`OPEN`) | $b = 3/5$ (`OPEN`) |
| :--- | :--- | :---: | :---: | :---: | :---: |
| $\max_{i,j}\deg_d(E_{17})$ | Contraction | $-1/2$ | **$-2/9$** | $-1/7$ | $0$ ($c_K^3$) |
| $Z_0^\dagger Z_0$ | $(M_1 K_B'/d^3) x_0^2$ | $-1$ | $-7/9$ | $-4/7$ | $-1/5$ |
| $Z_4^\dagger Z_4$ | $(K_A' M_1/d^2) x_{4,\ell_2}^2$ | $-1$ | $-5/9$ | $-2/7$ | **`+1/5`** |
| $Z_6^\dagger Z_6$ | $(m/d^2) x_6^2$ | $-1/2$ | $-1/9$ | $0$ ($c_K^3$) | **`+1/5`** |
| $Z_9^\dagger Z_9$ | $(K_A' M_1 m/d^2) x_{9,\ell_2}^2$ | $-3/2$ | $-1/3$ | $0$ ($c_K^{11}$) | **`+3/5`** (`+1/5` w/ $v_L$) |
| $Z_{8,10,11}^\dagger Z_{8,10,11}$ | $(K_A' m/d^2) x^2$ | $-3/2$ | $-5/9$ | $0$ ($c_K^9$) | **`+1/5`** |
| $Z_{2,7} Z_{2,7}^\dagger$ | $(L/d^2) x_{2,7}^2$ | $0$ | $0$ | $0$ | $0$ |
| `w0_q0` / `w0_ptH6` | $L(M_1/d^2) q_{s,0}^2 x_0^2$ | $-1$ | $-5/9$ | $-2/7$ | **`+1/5`** |
| `w0_ptD6` / `w6_dir6` | $K_A'^2(M_1^2 m^2/d^4) x_6^2$ | $-1$ | $-1/3$ | $0$ ($c_K^{10..11}$) | **`+3/5`** |
| **`w0_dir6` / `w6_dir0` (naive CS)** | $L K_A' K_B' M_1^2 m/d^4\cdot x^2$ | $-1$ | **$0$ ($c_K^{10}$!)** | **`+2/7`** | **`+4/5`** |
| `w0_dir6` / `w6_dir0` (w/ $K_B'$ trick) | $L K_A' M_1^2 m/d^4\cdot x^2$ | $-3/2$ | $-5/9$ | $-2/7$ | **`+1/5`** |

#### Table 5.2 — Exact 100-Digit `mpmath` Full Coupled Solve at $b = 5/9$ ($c_K = 1.56116\times 10^{-6}$, `25x` $V_0$, `50x` $V_M, V_{BR}$)

| $d$ | $\|E_{17}\|_1$ | $\|W\|_1$ | $\|H_{\mathrm{corr}}\|_{\mathrm{op}}$ | $V_0 / \mathrm{tgt}_{V_0}$ | $V_M / \mathrm{tgt}_{V_M}$ | $V_{BR} / \mathrm{tgt}_{V_M}$ | $c_S$ | `w0_d6`$^2/\mathrm{tgt}_{V_0}$ | `w6_d0`$^2/\mathrm{tgt}_{V_0}$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $3.44\times 10^{11}$ *(floor $m=1$)* | `2.822e-7` | `2.633e-8` | `1.02e-8` | `4.407e+8` | `199,511.15` | `199,111.15` | `1.95e-16` | `1.79e-15` | `2.02e-15` |
| $10^{12}$ *(floor $m=1$)* | `1.486e-7` | `1.579e-8` | `4.65e-9` | `2.602e+8` | `199,511.13` | `199,111.13` | `4.04e-17` | `6.50e-16` | `7.31e-16` |
| $10^{20}$ *(floor $m=1$)* | `2.599e-11` | `4.497e-12` | `7.90e-15` | `2,518,614.5` | `199,511.11` | `199,111.11` | `1.16e-28` | `5.39e-23` | `6.06e-23` |
| $3\times 10^{29}$ *(alt. $k=\lfloor d^{1/6}\rfloor$)* | `1.590e-15` | `2.760e-16` | `1.13e-21` | `2,333,332.0` | `199,511.11` | `199,111.11` | `2.38e-42` | `2.03e-31` | `2.28e-31` |
| $10^{40}$ | `2.086e-19` | `1.108e-19` | `8.91e-29` | `2,332,919.4` | `199,511.11` | `199,111.11` | `1.76e-56` | `5.30e-38` | `5.96e-38` |
| **$2\times 10^{44}$ ($d_0$, $k=\lfloor d^{1/9}\rfloor$)** | `2.213e-20` | `7.847e-20` | `5.10e-31` | `2,332,918.4` | `199,511.11` | `199,111.11` | `6.28e-61` | `3.81e-38` | `4.29e-38` |
| $10^{100}$ | `9.157e-33` | `6.853e-20` | `7.00e-59` | **`2,332,917.6`** | **`199,511.11`** | **`199,111.11`** | `1.20e-116` | `3.65e-38` | `4.10e-38` |
| $10^{300}$ | `3.291e-77` | `6.853e-20` | `7.00e-159` | **`2,332,917.6`** | **`199,511.11`** | **`199,111.11`** | `1.20e-316` | `3.65e-38` | `4.10e-38` |
| **$10^{1000}$** | **`9.157e-233`** | **`6.853e-20`** | **`7.00e-509`** | **`2,332,917.6`** | **`199,511.11`** | **`199,111.11`** | **`1.20e-1016`** | **`3.65e-38`** | **`4.10e-38`** |

**Certified strict ceilings for all $d \ge d_0 = 2\times 10^{44}$** (converting $\mathrm{tgt}_{V_0} = K_A' K_B'/d^4 \le \mathbf{64}\, K^2/d^4$ and $\mathrm{tgt}_{V_M} = K_B'/d^2 \le \mathbf{8}\, K/d^2$):
$$\frac{V_0}{\mathrm{tgt}_{V_0}} \le \mathbf{2{,}332{,}920} \;\implies\; V_0 \le \mathbf{149{,}306{,}880}\,\frac{K^2}{d^4}, \qquad
\frac{V_M}{\mathrm{tgt}_{V_M}} \le \mathbf{199{,}512} \;\implies\; V_M \le \mathbf{1{,}596{,}096}\,\frac{K}{d^2}, \qquad
\frac{V_{BR}}{\mathrm{tgt}_{V_M}} \le \mathbf{199{,}112} \;\implies\; V_{BR} \le \mathbf{1{,}592{,}896}\,\frac{K}{d^2}. \tag{5.18}$$
*(Under the alternative $k = \lfloor d^{1/6}\rfloor$ with $d_0 = 3\times 10^{29}$, $V_0/\mathrm{tgt}_{V_0} \le \mathbf{2{,}333{,}333}$, while $V_M/\mathrm{tgt}_{V_M} \le 199{,}512$ and $V_{BR}/\mathrm{tgt}_{V_M} \le 199{,}112$ are unchanged.)*

### 5.7 Step 5: Closing Theorem 2 and Complete Proof of Corollary 2A

On $\sum_{\tau \in S_L}\operatorname{Tr}[M_{\mathrm{tot}}^{(\tau)}\hat W_{\mathbf s}^{(\tau)}(V_{R_B})] = 0$, every cross-block $(V_{0R}\oplus V_{A_S}^{\mathrm{bare}}\oplus V_{B_S}) \times (V_{S,S}\oplus V_{S,R})$ is **identically zero**. Using $\|M_{\mathrm{tot}}^{(\tau)}\|_{\mathrm{op}} \le 7$, we bound $|(V_{S,R}, V_{S,R})| \le 7 E_{S,R}$ and $|(V_{S,S}, V_{S,R})| \le 2\cdot 7\sqrt{E_{S,S} E_{S,R}} \le \frac{1}{8} E_{S,S} + 392 E_{S,R}$, giving $C' = 7 + 392 = 399$. Summing over $\mathbf s \in \mathrm{good}_1$ and $V_{R_B}$:
$$\frac{5}{8} E_{S,S} - 399\, E_{S,R} \;\le\; 2\sqrt{E_\perp \cdot C_{\mathrm{var}}\!\left(\frac{K^2}{d^4} + \frac{K}{d^2}(E_{A_S} + E_{B_S} + E_{B,R}) + c_S(E_{S,S} + E_{S,R} + E_\perp)\right)} + 14\, E_\perp.$$
By [Lemma 5.1](#lemma-5-1)(1) and $k \ge 79{,}800$ (which holds for all $d \ge d_0$), $399\, E_{S,R} \le 399\cdot\frac{25}{2k}\frac{K^2}{M'N'} + \frac{399\cdot 25}{4}\varepsilon \le \frac{1}{16}\frac{K^2}{M'N'} + 2493.75\,\varepsilon$, while $\frac{5}{8} E_{S,S} \ge \frac{5}{32}\frac{K^2}{M'N'} - \frac{5}{8} C_E\varepsilon$ (leaving net positive signal $\ge \frac{3}{32}\frac{K^2}{M'N'}$). Absorbing the $c_S E_{S,S}$ term via Young's inequality (since $c_S \ll 10^{-40}$) and substituting $E_{A_S} \le C_3'(\frac{K}{M'} + \varepsilon)$, $E_{B_S} + E_{B,R} \le C_3'(\frac{K}{N'} + \varepsilon)$, $E_\perp \le 4 e \varepsilon$, and $K = \Theta(d^{5/9})$ divides through by $K^2$ to yield **(5.2)**. $\square$

**Proof of Corollary 2A.** Let $\mathcal Q$ be any unrestricted adaptive `QC-CC` protocol with total query budget $q \ge 0$ (possibly outcome-dependent query splits $m_h + n_h \le q$) achieving single-probe full-control error $\le \varepsilon \in (0, \frac{1}{2})$.
- **Zero-query edge case ($M = 0$ or $N = 0$, hence $q = 0$):** Take the traceless diagonal unitary $U_2 := e^{i\phi_d}\operatorname{diag}(1, \omega, \dots, \omega^{d-1}) \in \mathrm{SU}(d)$, where $\omega := e^{2\pi i/d}$ and $\phi_d := 0$ for odd $d$, $\phi_d := \pi/d$ for even $d$ (so $\det U_2 = 1$ and $\operatorname{Tr} U_2 = 0$ for **all** $d \ge 2$). Then $J_{\mathrm{state}}(\mathcal S_d[\mathcal I, \mathcal I])$ and $J_{\mathrm{state}}(\mathcal S_d[\mathrm{Ad}_{U_2}, \mathcal I])$ are orthogonal (since $\langle I_d | U_2\rangle = 0$), forcing $\max\mathrm{TD} \ge \mathbf{\frac{1}{2}} > \varepsilon$ whenever $M = 0$ (and symmetrically whenever $N = 0$). Hence $q \ge 2$ (both $M, N \ge 1$ on at least one branch).
- **Embedding outcome-dependent splits:** Exactly as in [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Corollary 1A, pad every branch leaf with discarded dummy $|0\rangle$ calls to $A$ and $B$ so that $\mathcal Q \in \mathrm{QC\text{-}CC}(q, q)$ with unchanged output error $\le \varepsilon$.
- **Case 1 ($q \ge \lceil 4K\rceil$, so $M' = N' = q$):** Theorem 2 (eq. (5.2)) gives
  $$\frac{1}{q^2} \;\le\; C\!\left(\frac{\sqrt\varepsilon}{d^{23/9}} + \frac{2\sqrt\varepsilon}{d^{14/9}\sqrt q} + \frac{\varepsilon}{d^{10/9}}\right) \;\implies\; q \;\ge\; c\,\min\!\left(d^{23/18}\,\varepsilon^{-1/4},\;\; d^{28/27}\,\varepsilon^{-1/3},\;\; \frac{d^{5/9}}{\sqrt\varepsilon}\right).$$
  The middle term is the **exact weighted geometric mean** of the outer two:
  $$\left(\frac{d^{5/9}}{\sqrt\varepsilon}\right)^{\!1/3}\!\left(d^{23/18}\,\varepsilon^{-1/4}\right)^{\!2/3} \;=\; d^{5/27 + 23/27}\,\varepsilon^{-1/6 - 1/6} \;=\; d^{28/27}\,\varepsilon^{-1/3},$$
  so it drops out identically, leaving $q \ge c\min\big(d^{5/9}\varepsilon^{-1/2},\; d^{23/18}\varepsilon^{-1/4}\big) \ge c\min\big(\varepsilon^{-1},\; d^{5/9}\varepsilon^{-1/2},\; d^{23/18}\varepsilon^{-1/4}\big)$.
- **Case 2 ($1 \le q < \lceil 4K\rceil$, pure padding removal without external tools):** Assume $d \ge d_0$ (for $2 \le d < d_0$, rescale the constant from [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Cor. 1A). By [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Cor. 1A, $q \ge c_{13}\min(\varepsilon^{-1},\; d^{1/2}\varepsilon^{-1/2},\; d^{5/4}\varepsilon^{-1/4})$.
  - If $\varepsilon \le d^{-5/9}$: substituting $\varepsilon \le d^{-5/9}$ gives exponents $\big(\frac{5}{9},\; \frac{1}{2} + \frac{5}{18} = \frac{7}{9},\; \frac{5}{4} + \frac{5}{36} = \frac{25}{18}\big)$, whose exact minimum is $\frac{5}{9}$, so $q \ge c_{13} d^{5/9}$. Since $K \ge 4$ and $c_K < c_{13}/4$, $\lceil 4K\rceil = 4K \le 4 c_K d^{5/9} < c_{13} d^{5/9} \le q$, a contradiction!
  - If $\varepsilon > d^{-5/9}$: then $d^{5/9}\varepsilon^{-1/2} > \varepsilon^{-1}$ and $d^{23/18}\varepsilon^{-1/4} > \varepsilon^{-1}$, so the RHS of (5.3) collapses identically to $c_*\varepsilon^{-1}$, which already holds by [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Cor. 1A.
- **Exact breakpoints, crossovers, and strict improvement over [`13`](13-unrestricted-multi-unitary-joint-bounds.md) (`ASB-46`):**
  - $\varepsilon^{-1} = d^{5/9}\varepsilon^{-1/2}$ at **$\varepsilon_1 = d^{-10/9} \approx d^{-1.1111}$**;
  - $d^{5/9}\varepsilon^{-1/2} = d^{23/18}\varepsilon^{-1/4}$ at **$\varepsilon_2 = d^{-26/9} \approx d^{-2.8889}$** (where $Q_\varepsilon = \Omega(d^2)$);
  - $\varepsilon^{-1} = d^{23/18}\varepsilon^{-1/4}$ at $\varepsilon = d^{-46/27} \approx d^{-1.7037}$;
  - $d^{23/18}\varepsilon^{-1/4} = \varepsilon^{-1/2}$ (crossover against the $\varepsilon^{-1/2}$ reference line; see Table 1.3 footnote) at **$\varepsilon = d^{-46/9} \approx d^{-5.1111}$**.
  - Comparing ratio $f_{\mathrm{new}}(\varepsilon)/f_{\mathrm{ASB\text{-}46}}(\varepsilon)$ (suppressing constants; `ASB-46` has breakpoints $d^{-1}$ and $d^{-3}$):
    - $\varepsilon \in (d^{-10/9}, d^{-1})$: $\varepsilon^{-1} / (d^{1/2}\varepsilon^{-1/2}) = d^{-1/2}\varepsilon^{-1/2} > 1$;
    - $\varepsilon \in (d^{-26/9}, d^{-10/9}]$: $d^{5/9}/d^{1/2} = \mathbf{d^{+1/18}}$;
    - $\varepsilon \in (d^{-3}, d^{-26/9}]$: $(d^{23/18}\varepsilon^{-1/4})/(d^{1/2}\varepsilon^{-1/2}) = d^{7/9}\varepsilon^{1/4} \ge d^{7/9 - 3/4} = \mathbf{d^{+1/36}}$;
    - $\varepsilon \in (0, d^{-3}]$: $d^{23/18}/d^{5/4} = \mathbf{d^{+1/36}}$. $\square$

---

<a id="6-consistency-open-and-refuted"></a>
## 6. Simulator Consistency, Partial Resolvent Analysis, `OPEN` Refinements & `REFUTED` Candidates

<a id="61-prop-2-1"></a>
### 6.1 Extended 11-Simulator Ceiling Consistency Grid — **Proposition 2.1 [`PROVED`]**

For $\theta_A, \theta_B \in [-1, 1]$ with $K_A = \Theta(d^{1+\theta_A})$ and $K_B = \Theta(d^{1+\theta_B})$, consider the candidate two-sided master inequality on $\mathrm{QC\text{-}CC}(M, N)$ ($M \ge 4 K_A, N \ge 4 K_B$):
$$\frac{1}{MN} \;\le\; C\!\left(\frac{\sqrt\varepsilon}{d^2\sqrt{K_A K_B}} + \frac{\sqrt\varepsilon}{d\sqrt{K_A K_B M}} + \frac{\sqrt\varepsilon}{d\sqrt{K_A K_B N}} + \frac{\varepsilon}{K_A K_B}\right). \tag{6.1}$$
Tested exhaustively over **30,000 parameter points** against all **11 known simulators** (definite-order $B\circ A$ and $A\circ B$, flagged identity-skipping [`13`](13-unrestricted-multi-unitary-joint-bounds.md) Prop. 2.1 on each side, flagged split-and-relabel [`04`](04-omega-d-unrestricted-lower-bound.md) Prop. 7.1 `ASB-13`, weak $K$-port pPBT, one-branch dPBT [`02`](02-optimized-pbt-upper-bound.md) `ASB-06`, symmetric balanced dPBT, trivial depolarizer, classical-mixture switch, and asymmetric [`05`](05-precision-and-joint-lower-bounds.md) Prop. 7.2), (6.1) is consistent whenever $K_A K_B \le c\, d^2$, with exact global maximum $\mathrm{LHS}/\mathrm{RHS}$ ratio **`4.0000`**. Negative controls — such as dropping $\varepsilon/(K_A K_B)$ or pushing $(K_A, K_B) = (d^{1.25}, d^{1.25})$ and $(d^{1.50}, d^{1.50})$ past $d^2$ against dPBT — are cleanly violated with ratios **`14.14`** and **`141.42`**. Both Theorem 1 ($K_A = K_B = c_K d$) and Theorem 2 ($K_A = K_B = c_K d^{5/9}$) are special cases of (6.1).

<a id="62-prop-6-1"></a>
### 6.2 One-Sided Kerov–Young Double-Resolvent Analysis — **Proposition 6.1 [`PARTIAL`]**

Pairing the Kerov–Young PBT resolvent $\varphi_c(\rho_{[t]})$ of [`12`](12-kerov-young-resolvent-and-qcc1n-d95.md) (`ASB-42`) with one-sided $(1, c_K d^{1+\theta})$ causal $V_0$ dominance produces two numerical/structural findings (tagged **`PARTIAL`** — full written proofs are omitted, and **no end-to-end single-oracle lower bound is claimed**):
1. **Post-$A$ causal resolvent witness $X_{A,\mathrm{raw}}^{(s)}$ (`NUMERICAL / PARTIAL`):** Telescoping the Kerov–Young resolvent across post-$A$ slots $s > t$ yields a prefix-measurable operator with exact $\operatorname{Tr}_{B_{s,O}}[X_{A,\mathrm{raw}}^{(s)}] = 0$, numerically measured $\|X_{\mathrm{sum}}\|_{\mathrm{op}} \in [1.0, 1.7] \le 9$, and $d^2 v_{\max} \in [2.00, 3.69] = O(1)$ (zero $K_1$ factor even at $K_1 = c_K d^2$; note at tiny $d = 2, K = 3$, $\mathrm{sig}_{\min} = -0.0600$, so positive signal requires sufficiently small $c_K$).
2. **Pre-$A$ $V_B$ variance & 11-block LP barrier (`NUMERICAL / PARTIAL`):** For $\varphi_2(\rho_{[t]})$, worst-case pre-$A$ $V_B$ variance scales tightly as $\Theta(t^2/d^5) E_B$ (balanced $n_0 = t/2$ achieves $t^2/(64 d^5)$). The 11-block $K$-oracle diluted $(1, c_K d^{1+\theta})$ contraction LP attains max exponents `-0.5000` ($\theta = 0$), `-0.2500` ($\theta = 1/3$), `-0.1250` ($\theta = 1/2$), `-0.0500` ($\theta = 3/5$), **`0.0000` ($\theta = 2/3$)**, and hits an exact barrier `E[10, 3..6] = k - 1.5` for $\theta > 2/3$ (`+0.0625` at $\theta = 3/4$, `+0.2500` at $\theta = 1$).
3. **End-to-end status (`PARTIAL`):** Neither the $K$-oracle $(1, c_K d^{5/3})$ warmup nor the single-oracle $(1, c_K d^{1+\theta})$ extension is closed end-to-end (in the $K$-oracle model, Theorem 1 already supersedes $(1, c_K d^{5/3})$ by attaining $K_A K_B = c_K^2 d^2$ without resolvents; in the single-oracle model, arbitrary $\mathcal H_{\mathrm{aux}}$ hits the `adj_0R_up` barrier in §6.4).

<a id="63-open-refinements"></a>
### 6.3 `OPEN` Exponent Refinements (Explicitly **NOT** Claimed as Proved)

1. **Candidate I at `(4/7, 4/7)` $\implies Q_\varepsilon \ge c_*\min(\varepsilon^{-1},\, d^{4/7}\varepsilon^{-1/2},\, d^{9/7}\varepsilon^{-1/4})$ ($d^{9/7} \approx d^{1.2857}$) — `OPEN`:**
   As shown in Table 5.1, every $Z_j^\dagger Z_j$ and projector variance term closes at $b = 4/7$ ($\max\deg_d(E_{17}) = -1/7$, $r_B = \lfloor 0.05\, d^{6/7}\rfloor$, $k = \lfloor d^{1/7}\rfloor$, `ASB` $\varepsilon^{-1/2}$ crossover $d^{-36/7}$), **except** the naive direct up-routing terms `w0_dir6` and `w6_dir0`, which carry a hidden **$d^{+2/7}$ blowup** invisible at $d = 10^{100}$ (exploding to `2.74e+51` at $d = 10^{300}$ and `2.74e+251` at $d = 10^{1000}$!). Closing `(4/7, 4/7)` is conditional on rigorous analytical + finite-$d$ verification of a 3-line Bell-monogamy $K_B'$-removal on `w0_dir6` ($S_1$, including same $i' = i$ at $\tau_s = B_s$) and `w6_dir0` — specifically controlling the exact $P_{\mathrm{adj}}^{B_j}$ remainder $-\frac{1}{d}\Pi_{\Phi^+}^{B_j}$ (note $\|\sum_{j=1}^{K_B}\Pi_{\Phi^+}^{A_O B_{j,I}}\|_{\mathrm{op}} = 1 + (K_B-1)/d$ holds identically).

2. **Candidate I at `(3/5, 3/5)` $\implies Q_\varepsilon \ge c_*\min(\varepsilon^{-1},\, d^{3/5}\varepsilon^{-1/2},\, d^{13/10}\varepsilon^{-1/4})$ ($d^{13/10} = d^{1.3000}$) — `OPEN`:**
   Two distinct obstructions block closing `(3/5, 3/5)` with the current norm system:
   - *Decoupled 12-block blowup ($d^{+1/5}$ past $d \approx 10^{120}$):* Solving the 12-block operator-norm vector *decoupled* from the 5 $\ell_2(r)$ C-block norms feeds $\ell_1$-scaled $x_9 \sim c_K^3 d^{-1/2}$ into same-slot $E_{3,9} = p_{\mathrm{pt}, s}[9] \sim d^{-1/10}$, shifting $x_3$ from $d^{-7/10}$ to $c_K^7 d^{-3/5}$ and blowing up $V_0 / (K^2/d^4)$ and $V_M / (K/d^2)$ as **$d^{+1/5}$** — completely invisible at $d = 10^{60}$ (`6144`), ticking up at $d \approx 10^{120}$ ($c_K = 10^{-4}$; $\approx 10^{270}$ at the Gram-safe $c_K = 1.56116\times 10^{-6}$), and exploding to `3.75e+33` at $d = 10^{300}$ ($c_K = 10^{-4}$; `3.30e+6` at $c_K \approx 1.56\times 10^{-6}$). Coupling into the **17×17 matrix $E_{17}$ fixes the operator-norm contraction completely** (`max_d(E_17) = 0`, all 26 $d^0$ entries carry $c_K^3$, `||E_17||_1 = 1.527538e-10 < 1.528e-10` at $c_K = 1.56116\times 10^{-6}$!).
   - *All-$c$ `V_0` variance blowup (`+1/5` to `+4/5`):* With exact partial-trace norms restored (and confirmed to leak $100\%$ for $Z_6, Z_8, Z_9|\psi_0\rangle$ and $1 - M_1/d^2 \to 100\%$ for $Z_6^\dagger(c=1)|\psi_0\rangle$ into $V_\perp$!), generic $\|X_j\|_{\mathrm{op}}$-based estimates blow up at $b = 3/5$: $Z_4^\dagger Z_4, Z_6^\dagger Z_6, Z_{8,10,11}^\dagger Z_{8,10,11}$ give **`d^{+1/5}`**; $Z_9^\dagger Z_9$ (`4 K_A' M_1 m / d^2`) gives **`d^{+3/5}`** (`d^{+1/5}` even with $v_L(X_9)$ Parseval); and tracking the mandatory **$c = 1, \dots, m$ modes** in $V_0$ blows up all-$c$ $w_0^2$ by **`d^{+1/5}` to `d^{+4/5}`** (Table 5.1; even $c=0$-only coupling fails because $V_0^\dagger \mathcal P_R^{A_O}(Z_{0,s})$ depends on $c \ge 1$).
   - *Why `(3/5, 3/5)` is `OPEN` rather than `REFUTED`:* On the **actual first iterate** $Z_{6,i}(b_6)$ of the base witness (DFT $\mathrm{SU}(d)$, $K_B' = 1$, $d = 3, 5, 7$), $\|\frac{1}{d^2}\operatorname{Tr}_{P_T, A_{i,O}}[Z_6(b_6)^\dagger Z_6(b_6)]\|_{\mathrm{op}}$ scales as $4 m^2 M_1 / d^6 = \mathbf{d^{-4/5}\cdot\mathrm{tgt}_{V_0}} \to 0$! Thus `(3/5, 3/5)` remains open to a stronger correlation-tracking variance norm beyond raw $\|X_j\|_{\mathrm{op}}$.

3. **Symmetric two-sided collision Candidate II `(2/3, 2/3)` ($d^{4/3}\varepsilon^{-1/4}$) — `OPEN`:**
   With symmetric dictionaries $r_A = r_B = \lfloor c_0 d\rfloor$ allowing collisions on both $A$ and $B$ ($|R_A|, |R_B| = O(d^{2b-1})$), the operator-norm exponent LP passes up to $b = 2/3$ (`mx = 0.0000`, blocked past $2/3$ by `up_MSRR -> MSRR = 4.5b - 3`). Closing it requires full causal cancellation and all-$c$ variance closure across $V_{A,R}, V_{S,RR}$, and $\mathcal Q_{RR}^{P_T}$.

4. **Gap to $d^{3/2}\varepsilon^{-1/4}$ and dPBT $O(d^2/\sqrt{\varepsilon})$ — `OPEN`:**
   Reaching Theorem 1's $d^{3/2}\varepsilon^{-1/4}$ in the single-oracle model requires handling $|R_A| = |R_B| = \Theta(d)$ repeated unitaries under the $r_A r_B \le c\, d^2$ Gram cap; surpassing $d^{3/2}\varepsilon^{-1/4}$ toward dPBT's $O(d^2/\sqrt{\varepsilon})$ requires moving beyond single-probe two-sided Gram capacity $K_A K_B \le O(d^2)$.

<a id="64-refuted-candidates"></a>
### 6.4 `REFUTED` Candidates and Shortcuts

1. **Candidate I at `(5/8, 5/8)` ($d^{21/16}\varepsilon^{-1/4}$) under Parseval $\mathcal P_{R_B}^{P_T}$ — `REFUTED`:**
   Although weighted $(5/8, 5/8)$ ($w_C = d^{-1/8}$) appears contractive at $d = 10^{12}$ (`||E_w||_1 = 4.94e-4`) because small $c_K$ keeps $m \approx 39$, the exact Parseval norm $p_{\mathrm{pt}, s}[9] = O(m^{3/2}\sqrt{K_A}/d)$ at $m = d^{1/2}, K_A = d^{5/8}$ scales as **$d^{3/4 + 5/16 - 1} = d^{+1/16} = d^{+0.0625}$** ($d^{+1/8}$ including $\sqrt{p_{\mathrm{sum}}}$), blowing up to `1.51e-2` at $d = 10^{20}$ and **`84.8` at $d = 10^{40}$**. *(Note the exact Parseval zero crossing is $9b - \frac{11}{2} = 0 \implies b = \frac{11}{18}$ with $\sqrt{p_{\mathrm{sum}}}$, or $\frac{13}{2}b - 4 = 0 \implies b = \frac{8}{13}$ without it.)*
2. **Candidate I at `(9/14, 9/14)` — `REFUTED`:**
   Even before Parseval penalties, the Karp max-plus spectral radius of the unweighted/weighted 11×11 contraction graph is strictly positive: **`+3/28 = +0.1071 > 0`**.
3. **One-sided single-oracle Candidate III `(1, c_K d^{1+\theta})` without $v_{P_T}$ — `REFUTED` past $\theta = 1/5$:**
   With arbitrary coherent ancilla $\mathcal H_{\mathrm{aux}}$, the adversarial column norm $\|T_{\mathrm{adj}, BR0}\|_{\mathrm{col}} = M_1 / d$ yields exponent `adj_0R_up = (5\theta - 1)/2`, which turns strictly positive for every $\theta > 1/5$ (`+1/3` at $\theta = 1/3$).
4. **Naive $v_{P_T}$ $\sqrt{m}$-saving with arbitrary $\mathcal H_{\mathrm{aux}}$ — `REFUTED`:**
   Attempting to save a factor of $\sqrt{m}$ on $V_{0R}$ projections via a $P_T$-averaged norm $v_{P_T}$ fails against entangled ancillas: explicit adversarial states achieve $|\langle\Phi^+|\psi\rangle|/\|X\|_{\mathrm{col}} = \mathbf{\sqrt{M_1 d}}$ identically at $d = 2, 3, 4$. All bounds in Theorems 1 and 2 are 100% $v_{P_T}$-free and arbitrary-$\mathcal H_{\mathrm{aux}}$-safe.

### 6.5 Summary Status Matrix

| Claim / Candidate | Exponent / Quantity | Status | Bottleneck / Key Constant |
| :--- | :--- | :---: | :--- |
| **Lemma 3.1** (**ASB-81**) | Two-sided Gram, $r_A r_B \le c_{0,\mathrm{gram}} d^2$, $r_B \le 0.05\,d$ | **`PROVED`** | $d_{0,\mathrm{gram}} = 39{,}481{,}393{,}588$ (safe $4\times 10^{10}$), $c_1 = 26.983707$ |
| **Theorem 1** (**ASB-82**) | $K$-oracle $(c_K d, c_K d)$: $d^{3/2}\varepsilon^{-1/4}$ | **`PROVED`** | $c_K = 6.99048\times 10^{-6}$, $\|E\|_1 \le 6.475\times 10^{-4}$, $V_{0,\mathrm{full}}/t \le 67{,}570.6$ (`491,695.5` unif.) |
| **Theorem 2 & Cor. 2A** (**ASB-83**) | Single-oracle $(5/9, 5/9)$: $d^{23/18}\varepsilon^{-1/4}$ | **`PROVED`** | $c_K = 1.56116\times 10^{-6}$, $d_0 = 2\times 10^{44}$ (`3e29` w/ $k=\lfloor d^{1/6}\rfloor$), $V_0/\mathrm{tgt} \le 2{,}332{,}920$ |
| **Proposition 2.1** | 11-simulator grid (30,000 pts) | **`PROVED`** | Global max ratio `4.0000`; neg. controls `14.14, 141.42` |
| **Proposition 6.1** | One-sided Kerov–Young double-resolvent | **`PARTIAL`** | 11-block LP barrier at $\theta = 2/3$; `adj_0R_up` blocks single-oracle |
| Candidate I $(4/7, 4/7)$ | $d^{9/7}\varepsilon^{-1/4}$ (`1.2857`) | **`OPEN`** | Needs finite-$d$ verified $K_B'$ Bell-monogamy $P_{\mathrm{adj}}$ remainder |
| Candidate I $(3/5, 3/5)$ | $d^{13/10}\varepsilon^{-1/4}$ (`1.3000`) | **`OPEN`** | $E_{17}$ contracts, but all-$c$ $V_0$ blows up $d^{+1/5..+4/5}$ (`Z_6(b_6)` is $d^{-4/5}\mathrm{tgt}$) |
| Candidate II $(2/3, 2/3)$ | $d^{4/3}\varepsilon^{-1/4}$ (`1.3333`) | **`OPEN`** | Symmetric collisions $V_{A,R}, V_{S,RR}, \mathcal Q_{RR}^{P_T}$ unbuilt |
| Candidate I $(5/8, 5/8)$ | Parseval $P_{R_B}^{P_T}$ | **`REFUTED`** | $d^{+1/16}$ blowup (`84.8` at $d = 10^{40}$) |
| Candidate I $(9/14, 9/14)$ | 11×11 contraction graph | **`REFUTED`** | Karp max-plus spectral radius `+3/28 = +0.1071` |
| Candidate III $\theta > 1/5$ | One-sided without $v_{P_T}$ | **`REFUTED`** | `adj_0R_up = (5\theta - 1)/2 > 0` |
| Naive $v_{P_T}$ $\sqrt{m}$-saving | With arbitrary $\mathcal H_{\mathrm{aux}}$ | **`REFUTED`** | Exact ratio $\sqrt{M_1 d}$ at $d = 2, 3, 4$ |
