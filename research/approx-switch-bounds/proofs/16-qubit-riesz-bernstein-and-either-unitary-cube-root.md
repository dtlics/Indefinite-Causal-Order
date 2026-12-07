# Discrete Riesz–Bernstein $\mathbb T^2$ Precision Lower Bounds, Uniform Interior Disk Emulation, Log-Free $O(\varepsilon^{-1/3})$ Either-Unitary Switch Simulation, and Full-$\mathrm{CPTP}_2^2$ Hybrids

> **Status:** Exploratory, self-contained analytical proofs (with exact $\mathbb Q[i]$ and 60-digit interval/rational checks) and certified primal–dual SDP benchmarks (covering **ASB-58**, **ASB-59**, **ASB-60**, and **ASB-61** in [RESULTS.md](../RESULTS.md)), cross-checked by [`checks/verify_milestone3.py`](../checks/verify_milestone3.py) (with summary artifact [`evidence/validation_milestone3.json`](../evidence/validation_milestone3.json)). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.**

---

## Contents

1. [Summary, Rigor Tags, and Conventions](#1-summary-and-conventions)
2. [Discrete Riesz–Bernstein $\mathbb T^2$ 1-Pauli Precision Lower Bound, Witness Uniqueness, and All-$d$ Transfer (`ASB-58`)](#2-riesz-bernstein-lower-bound)
3. [Uniform Unknown-Radius Interior Disk Emulation on Full $\mathcal S_2$ (`ASB-59`)](#3-interior-disk-emulation)
4. [Coherent Commutator, Exponential $S_{\mathrm{circ}}$, Log-Free $O(\varepsilon^{-1/3})$ Either-Unitary Protocol, and Corner Reduction (`ASB-60`)](#4-either-unitary-cube-root)
5. [Fixed-Split $q = 3$ Full-$\mathrm{CPTP}_2^2$ Hybrid, Certified Continuous-$\mathbb D^2$ $q = 6$ Closure, Corner SDPs, and Refutations (`ASB-61`)](#5-hybrids-sdps-and-refutations)
6. [Open Problems, Literature Context, and Verification Reference](#6-open-problems-and-verification)

---

<a id="1-summary-and-conventions"></a>
## 1. Summary, Rigor Tags, and Conventions

This document advances the fixed-dimension qubit quantum switch precision problem $Q_\varepsilon(\mathcal S_2) \in [\Omega(\varepsilon^{-1/4}),\, O(\varepsilon^{-1/2})]$ initiated in [05-precision-and-joint-lower-bounds.md](05-precision-and-joint-lower-bounds.md) (`ASB-14`) and [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md) (`ASB-38`–`ASB-41`), establishing the **first polynomial exponent strictly beating the single-slot $\Theta(\varepsilon^{-1/2})$ scaling** on an entire noisy boundary of the $X$-Schur $\times$ $Z$-Schur bidisk $\mathbb D^2$, alongside sharpened universal lower bounds, uniform interior emulation, an exact full-disk corner reduction, a certified continuous-$\mathbb D^2$ separation at $q = 6$, and an improved universal $q = 3$ simulator on all of $\mathrm{CPTP}_2^2$.

### Headline Structural Resolution of the Slope-`-3.3` Mystery

1. At $q = 4, 5$, over **97%** of the full-disk minimax error lies on $S_{\mathrm{circ}} := (\{0\} \cup \mathbb T)^2$ (with $(0, 0)$ carrying dual weight `0.2011` at $q = 4$). Yet **$S_{\mathrm{circ}}$ is asymptotically exponentially easy**: symmetric-subspace projection $P_{\mathrm{sym}}$ plus exact 3-query $C_{u3}$ attains $\varepsilon \le (m_0 + 1)/2^{m_0} = O(q\,2^{-q/2})$ (`PROVED`, Theorem 3(2)). Thus small-$q$ hardness on $S_{\mathrm{circ}}$ is a **transient effect** — indeed, the dual weight on $(0, 0)$ plunges `0.2011 (q=4) -> 0.099 (q=5) -> 0.045 (q=6)` as interior points `(0.5, 0), (0, 0.5), (0.5, 0.5)` take over, and the either-unitary boundary share drops `93.8% (q=4) -> 88.0% (q=5)`.
2. Nevertheless, **even the entire noisy either-unitary boundary $\mathcal B_{\mathrm{EU}} := \{|c_A| = 1\} \cup \{|c_B| = 1\} \subset \mathbb D^2$ genuinely beats $\Theta(q^{-2})$**: we prove a completely self-contained, **log-free**, fixed-split `QC-CC(M, M)` protocol (in fact embeddable in fixed-order `A-B-A-B` `QC-FO(M, M)`) achieving full-control half-diamond error $\varepsilon = O(q^{-3})$, i.e., **$Q_\varepsilon(\mathcal S_2|_{\mathcal B_{\mathrm{EU}}}) = O(\varepsilon^{-1/3})$** (`PROVED`, Theorem 3(3)), strictly separating two-sided simulation from Theorem 1's single-slot bound `QC-CC(1, N) = \Omega(\varepsilon^{-1/2})` on the exact same domain $\mathcal B_{\mathrm{EU}}$!
3. On the entire interior $|c| \le 1 - \eta_0$, **Theorem 2** eliminates *both* the known-radius requirement and the $1/r^2$ blow-up of `ASB-40` Prop. 2.1, giving $N = O(\eta_0^{-1}\ln(1/\varepsilon))$ for arbitrary unknown $c \in \mathbb D$ on full $\mathcal S_2$. Combined with exact $\mathrm{U}(1) \times \mathrm{U}(1)$ switch covariance, **Corollary 3.1** reduces the full-disk $\mathbb D^2$ asymptotic exponent cleanly to the microscopic corner $\mathcal R(\lambda, \lambda)^2$ with $\lambda = \Theta(\eta_0)$. On matched corners $\lambda_A = 1/(M+1), \lambda_B = 1/(N+1)$, small-$q$ alternating/3-turn `mid / (lam_A lam_B)` values drop steeply (`AB: 0.2417 -> BAB: 0.1025 -> ABBA: 0.0433 -> ABAB: 0.0431 -> BABAB: 0.0240`; `cont` for `ABBA`: `0.0474`), consistent with $\varepsilon_{\mathrm{cor}} = O(\lambda^2 / m^\beta)$ for $\beta \in [1, 2]$, while the asymptotic value of $\beta \in [0, 2]$ remains **`OPEN`**.

### 1.1 Rigor Tags and Rounding Conventions

- **`PROVED`** — complete, self-contained analytical proof (cross-checked via exact $\mathbb Q[i]$ symbolic algebra, 60-digit `mpmath`, exact binomial summation, or literal circuit checks where noted).
- **`CERTIFIED SDP`** — valid primal–dual SDP bracket `[LB, UB]`, where dual `LB`s derive from ADMM weak duality (with strictly feasible projected dual variables) and primal `UB`s are evaluated on projected feasible combs (with independent full unreduced complex-space checks on saved `q = 6, 7` primal certificates).
- **`EMPIRICAL`** — dense continuum sampling plus multi-start Nelder–Mead / differential evolution (`adv_cont`), adversarial Watrous SDP surveys, or small-$q$ slope trends; **not** a global SOS/interval-arithmetic certificate over continuous $\mathbb D^2$ or a proved asymptotic exponent.
- **`REFUTED` / `OPEN`** — explicitly falsified conjecture or unresolved question.
- **Rounding precision note:** All 35 8-digit entries in §2.2 (and 5 10-digit ceilings), all analytic theorem upper bounds, and the saved `.npz` SDP brackets (`q = 6 ABABAB T = 76`, `q = 6 BBBBAB T = 74`, `q = 7 T = 72`) are **strictly truncated (`floor`) for lower bounds and strictly rounded up (`ceil`) for upper bounds**. The non-`.npz` auxiliary SDP tables in §5.3, §5.5, and §5.6 are printed in **round-to-nearest `:.6f`** format (up to `±5e-7`). Fixed-$|+\rangle_C$ switch $\mathcal S_+$ (2D input $P$) is strictly distinguished from full-control $\mathcal S_2$ (4D input $C \otimes T$); `ASB-39` Lemma 1 equates half-diamond norm with Choi trace distance **only** for $\mathcal S_+$ on unital qubit pairs.

### 1.2 Master Result Table

| ID | Result | Domain & Target | Headline Number / Scaling | Status | Sec. |
| :--- | :--- | :--- | :--- | :---: | :---: |
| **ASB-58** | **Thm. 1** (Riesz–Bernstein $\mathbb T^2$ LB) | 4 Pauli + $4MN$ unitary pairs ($\mathcal S_+$, all $d \ge 2$ via Cor. 1.1) | Eliminates `16 MN eps`; asymp sharp: `MN sqrt(eps) >= 0.14253695` (`5.41×` `ASB-14`, `+25.8%` `ASB-38`), `q_fix >= 0.75508133`, `q_var >= 0.37754066`, `M=1: 0.21511291` (`5.67×` to 1-br Schur); all-$\varepsilon$: `0.10729722` / `M=1: 0.14887674` (**`+83.0%`**) | **`PROVED`** | [§2.1–2.2](#21-theorem-1) |
| **ASB-58** | **§2.3 Witness uniqueness & Cor. 1.1** | $32 \times 32$ causal annihilators; all $d \ge 3$ transfer | `null_dim = 0` in 14-dim **pseudoreal** subspace (`null_dim = 4` in comp-real with explicit $N_1..N_4$; `null_dim = 8` in complex Herm.); $O_{03}$ residual $\sqrt{2}$ in all 3; odd-$d$ transfer for $\varepsilon \le \frac{d-1}{d}\varepsilon_0$ | **`PROVED`** | [§2.3–2.4](#23-witness-uniqueness) |
| **ASB-59** | **Thm. 2** (interior disk emulation) | $\mathrm{CPTP}_2 \times \{B_c : \vert c\vert \le 1 - \eta_0\}$, full $\mathcal S_2$ | `1` call to $A$, $N \le \lceil\frac{59.23}{\eta_0}\ln\frac{2}{\varepsilon}\rceil + 4$ (clean $\alpha = \frac{1}{2}$: `59.67`; $\eta_0 \to 0$: `47.60`, exact `47.595533...`), unknown $r$, zero $1/r^2$ blow-up | **`PROVED`** | [§3](#3-interior-disk-emulation) |
| **ASB-60** | **Thm. 3(1)–(2)** ($\mathcal C_{\mathrm{coh}}$ & $S_{\mathrm{circ}}$) | $\mathrm{U}(d)^2$, non-unital $\mathrm{CPTP}_d$, and $S_{\mathrm{circ}}$, full $\mathcal S_d$ | All-$d$ Schur $(1 - \frac{d^2}{d^2-1} e_A e_B) I_d$, rank-2 `t - t^2/4`, non-unital Kraus & polar lemma; $S_{\mathrm{circ}}$ err $\le (m_0+1)/2^{m_0} = O(q\,2^{-q/2})$ | **`PROVED`** | [§4.1–4.2](#41-theorem-3-1) |
| **ASB-60** | **Lem. 3.1 & Thm. 3(3)** (`KLY_adapt` & $\mathcal B_{\mathrm{EU}}$) | $\mathcal B_{\mathrm{EU}} = \{\vert c_A\vert = 1\} \cup \{\vert c_B\vert = 1\}$, full $\mathcal S_2$ | **Log-free $Q_\varepsilon(\mathcal S_2\vert_{\mathcal B_{\mathrm{EU}}}) = O(\varepsilon^{-1/3})$** in `QC-CC(M, M)` (even fixed-order `QC-FO(M, M)`), separating from `QC-CC(1, N) = \Omega(\varepsilon^{-1/2})`! | **`PROVED`** | [§4.3](#43-theorem-3-3) |
| **ASB-60** | **Cor. 3.1** (corner reduction) | Full $\mathbb D^2 \to \mathcal R(\lambda, \lambda)^2$, full $\mathcal S_2$ | Exact $\mathrm{U}(1)\times\mathrm{U}(1)$ covariance: corner err $O(\lambda^2/m^\beta) \implies Q_\varepsilon(\mathcal S_2\vert_{\mathbb D^2}) = \tilde O(\varepsilon^{-1/(2+\beta)})$ | **`PROVED`** | [§4.4](#44-corollary-3-1) |
| **ASB-61** | **Thm. 4** ($q = 3$ full-$\mathrm{CPTP}_2^2$ hybrid) | Full $\mathrm{CPTP}_2^2$ (incl. non-unital), $\mathcal S_+$ | Fixed-split $\mathcal M_2^{\mathrm{1br}}(\alpha) \in \mathrm{QC\text{-}CC}(1, 2)$: **`<= 0.310148`** (`-2.33%` vs. `ASB-41` `0.317540`), rational `27/100: <= 0.310149` | **`PROVED`** | [§5.1](#51-theorem-4) |
| **ASB-61** | **$q = 6$ continuous-$\mathbb D^2$ closure & SDPs** | Full $\mathbb D^2$, $\mathcal S_+$, $q = 4..7$, corners, SAR | `ABABAB` (`T=76`): `[0.005014, 0.006560]`, **`adv_cont = 0.006826 << 0.009472`** `BBBBAB` LB (**`27.94%`** margin!); `ABAB`/`BABAB` leakage anatomy; $q = 7$ bracket; corner & SAR SDPs; 153-pair $\mathcal S_2$ survey & 5 refutations | **`CERTIFIED SDP`** / **`EMPIRICAL`** | [§5.2–5.8](#52-pauli-exactness) |

### 1.3 Conventions

We follow [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md) (§1.3 & §3.1):
- Bloch rotations: $R_X(\theta) := e^{-i\theta X/2} = H\,\mathrm{diag}(e^{-i\theta/2}, e^{i\theta/2})\,H$, $R_Z(\theta) := e^{-i\theta Z/2} = \mathrm{diag}(e^{-i\theta/2}, e^{i\theta/2})$.
- For $c = u + iv = r e^{i\phi} \in \mathbb D := \{z \in \mathbb C : |z| \le 1\}$, the $X$-Schur channel $A_c$ and $Z$-Schur channel $B_c$ satisfy
  $$A_c(|+\rangle\langle -|) = c\,|+\rangle\langle -|, \quad A_c(|\pm\rangle\langle\pm|) = |\pm\rangle\langle\pm|; \qquad B_c(|0\rangle\langle 1|) = c\,|0\rangle\langle 1|, \quad B_c(|j\rangle\langle j|) = |j\rangle\langle j|.$$
- On the unit circle $\mathbb T := \{|c| = 1\}$, $c = e^{+i\theta}$ corresponds to $U_X(e^{i\theta}) := H\,\mathrm{diag}(1, e^{-i\theta})\,H = e^{-i\theta/2} R_X(-\theta)$ and $V_Z(e^{i\theta}) := \mathrm{diag}(1, e^{-i\theta}) = e^{-i\theta/2} R_Z(-\theta)$, with $\mathrm{Ad}_{R_Z(-\theta)} \circ B_c = B_{e^{i\theta} c}$ and $\mathrm{Ad}_{R_X(-\theta)} \circ A_c = A_{e^{i\theta} c}$.
- Single-copy probes: $B_{u+iv}(|+\rangle\langle +|) = \frac{1}{2}(I + u X - v Y)$ and $A_{u+iv}(|0\rangle\langle 0|) = \frac{1}{2}(I + u Z + v Y)$.
- Unnormalized diagonal slot Choi matrices: $J_{\mathrm{diag}}(e^{i\theta}) = \begin{pmatrix} 1 & e^{i\theta} \\ e^{-i\theta} & 1 \end{pmatrix}$, hence $J_{\mathrm{diag}}(e^{i\theta})^\top = \begin{pmatrix} 1 & e^{-i\theta} \\ e^{i\theta} & 1 \end{pmatrix}$ and $\frac{d}{d\theta} J_{\mathrm{diag}}(e^{i\theta})^\top\big|_{\theta=0} = +Y$.
- On $H_{XZ} := \mathrm{span}\big\{|+\rangle_C|I\rangle_{PT},\; |+\rangle_C i|X\rangle_{PT},\; |+\rangle_C i|Z\rangle_{PT},\; |-\rangle_C(-i|Y\rangle_{PT})\big\}$ ordered `(00, 10, 01, 11)`, the normalized Choi state $J_{\mathrm{state}}(\mathcal S_+[A_{c_A}, B_{c_B}]) = \frac{1}{2} J_{\mathrm{un}}(\mathcal S_+[A_{c_A}, B_{c_B}])$ equals $K(c_A) \otimes K(c_B)$ (with $A$ as the fast index) where $K(u + iv) = \frac{1}{2}\begin{pmatrix} 1+u & +v \\ +v & 1-u \end{pmatrix}$. *(Note on SDP coordinates: the numerical diagonal-slot solver parameterizes slots by the conjugate $\bar c$ consistently across both slot and target matrices; since every SDP grid enforces $\mathbb Z_2 \times \mathbb Z_2$ conjugation symmetry $(c_A, c_B) \mapsto (\bar c_A, c_B), (c_A, \bar c_B)$, all minimax optima are invariant, and reported worst-case points correspond to $(\bar c_A, \bar c_B)$ in the analytic label.)*
- Microscopic corner: $\mathcal R(\lambda, \delta) := \{r e^{i\phi} \in \mathbb D : 1 - r \le \lambda,\; |\phi| \le \delta\}$ for $\lambda, \delta \in (0, 1]$.
- Error metrics: $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$ and half-diamond distance $\frac{1}{2}\|\Phi - \Psi\|_\diamond$.

---

<a id="2-riesz-bernstein-lower-bound"></a>
## 2. Discrete Riesz–Bernstein $\mathbb T^2$ 1-Pauli Precision Lower Bound, Witness Uniqueness, and All-$d$ Transfer (`ASB-58`)

Prior precision lower bounds (`ASB-14`, `ASB-24`, and `ASB-38` in [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md)) extracted the mixed derivative $\partial_x\partial_y r(0, 0)$ via Markov's inequality on $[0, 1]^2$, paying a quadratic degree factor $4 M^2 N^2$ and producing an extra $16 MN \varepsilon$ term (`8 N eps` at $M = 1$). Evaluating on the **pure-unitary torus** $\mathbb T^2$ instead replaces Markov's inequality by the **discrete $2M$-angle M. Riesz–Bernstein trigonometric interpolation formula**, paying only $M \cdot N$ (linear in degree!) and eliminating `16 MN eps` completely.

<a id="21-theorem-1"></a>
### 2.1 Theorem 1 (Discrete Riesz–Bernstein $\mathbb T^2$ 1-Pauli Precision Lower Bound)

> **Theorem 1 (`PROVED` — Discrete Riesz–Bernstein $\mathbb T^2$ 1-Pauli Precision Lower Bound).**
> *Let $\varepsilon \in (0, 1/2)$ and let $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ be any adaptive (classically controlled) quantum comb querying $A$ exactly $M$ times and $B$ exactly $N$ times. Assume $M, N \ge 1$ — indeed, for $M = 0$ or $N = 0$, achieving $\mathrm{TD}\big(J_{\mathrm{state}}(\mathcal Q[A, B]),\, J_{\mathrm{state}}(\mathcal S_+[A, B])\big) \le \varepsilon < 1/2$ on $\{(I, I), (X, I), (I, Z)\}$ is already impossible — and assume $\mathrm{TD}\big(J_{\mathrm{state}}(\mathcal Q[A, B]),\, J_{\mathrm{state}}(\mathcal S_+[A, B])\big) \le \varepsilon$ on the finite set consisting of:*
> 1. *the **4 diluted Pauli leakage pairs** $\{(I, I),\; (I, B_{1/N}^{(Z)}),\; (A_{1/M}^{(X)}, I),\; (A_{1/M}^{(X)}, B_{1/N}^{(Z)})\}$, where $A_x^{(X)} := (1 - x)\mathrm{id}_2 + x\mathrm{Ad}_X$ and $B_y^{(Z)} := (1 - y)\mathrm{id}_2 + y\mathrm{Ad}_Z$, and*
> 2. *the **$4MN$ pure-unitary Riesz signal pairs** $\big\{(U_X(e^{i\theta_j}),\, V_Z(e^{i\phi_k})) : 1 \le j \le 2M,\; 1 \le k \le 2N\big\}$, where $\theta_j := \frac{(2j-1)\pi}{2M}$ and $\phi_k := \frac{(2k-1)\pi}{2N}$.*
>
> *Then:*
> $$\frac{1}{MN} \;\le\; \big(e + 2\sqrt{e} + 2\big)\sqrt{\varepsilon} + (3e + 4)\,\varepsilon. \tag{1}$$
> *More sharply, for every $M, N \ge 1$ and $\varepsilon \in (0, 1/2)$,*
> $$\frac{1}{MN} \;\le\; \left((\sqrt{e} + 1)^2 + \sqrt{3}\,e\sqrt{\frac{1}{M} + \frac{1}{N}}\right)\sqrt{\varepsilon} + (3e + 4)\,\varepsilon + \min\!\big(\sqrt{\varepsilon},\; \sqrt{6}\,e\,\varepsilon,\; 3e^2\varepsilon^{3/2}\big), \tag{2}$$
> *so as **both** $\min(M, N) \to \infty$ **and** $\varepsilon \to 0$, $\frac{1}{MN} \le \big((\sqrt{e} + 1)^2 + o(1)\big)\sqrt{\varepsilon}$.*
> *For single-slot $M = 1$ (where $A$ is queried **only** on the 4 pure Clifford unitaries $\{I, X, R_X(+\pi/2), R_X(-\pi/2)\}$, so all $4 + 4N$ test pairs lie in $\mathcal B_{\mathrm{EU}} = \{|c_A| = 1\} \cup \{|c_B| = 1\}$):*
> $$\frac{1}{N} \;\le\; \big(\sqrt{e} + 3\big)\sqrt{\varepsilon} + \big(6\sqrt{e} + 4\big)\,\varepsilon. \tag{3}$$

**Proof.**
1. ***Infeasibility of $M = 0$ or $N = 0$:*** If $M = 0$, then $\mathcal Q[I, I] = \mathcal Q[X, I]$, while $J_{\mathrm{state}}(\mathcal S_+[I, I]) = |+\rangle\langle +|_C \otimes |I\rangle\langle I|_{PT}$ and $J_{\mathrm{state}}(\mathcal S_+[X, I]) = |+\rangle\langle +|_C \otimes |X\rangle\langle X|_{PT}$ are orthogonal ($\mathrm{TD} = 1$), forcing $1 \le 2\varepsilon$, contradicting $\varepsilon < 1/2$. Comparing $(I, I)$ vs. $(I, Z)$ rules out $N = 0$ symmetrically. Hence $M, N \ge 1$.
2. ***Reduction to the 1-Pauli causal witness $W_{1,1}$:*** By diagonal-slot compression (`ASB-39` Prop. 1 in [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md)), evaluating $\mathcal Q$ on $(A_{c_A}, B_{c_B})$ acts via compressed Choi operators $W_\sigma \succeq 0$ on $(s_1, \dots, s_q, P, C, T)$ with slot matrix $J_{\mathrm{diag}}(c)^\top$. Forming the uniformly averaged 2-slot marginal $W_{1,1} = W_{AB} + W_{BA}$ (contracting all remaining $M - 1$ $A$-slots and $N - 1$ $B$-slots with $J_{\mathrm{diag}}(1)^\top = 2|+\rangle\langle +|$, normalized to $\operatorname{Tr}[W_{1,1}] = 2$), Steps 1–5 of `ASB-38` Theorem 1 ([11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md), §2.1) use **only** the 4 Pauli leakage pairs $\{(I, I), (I, B_{1/N}^{(Z)}), (A_{1/M}^{(X)}, I), (A_{1/M}^{(X)}, B_{1/N}^{(Z)})\}$ with the single-Pauli causal witnesses $M_{AB} = -Y_P Z_a Y_b I_C I_T$, $M_{BA} = +Y_P Y_a Z_b I_C I_T$ and gradient observable
   $$M_G \;:=\; Y_a \otimes Y_b \otimes O_{\mathrm{out}}, \qquad O_{\mathrm{out}} \;:=\; |+\rangle\langle +|_C \otimes \frac{X_P Z_T + Z_P X_T}{2}.$$
   This yields (exact over $\mathbb Q[i]$):
   $$|\operatorname{Tr}[M_G W_{1,1}]| \;\le\; \begin{cases} (e + 2\sqrt{e} + 2)\sqrt{\varepsilon} + 3e\,\varepsilon, & \text{all } M, N \ge 1, \\ (\sqrt{e} + 3)\sqrt{\varepsilon} + 6\sqrt{e}\,\varepsilon, & M = 1,\; N \ge 1. \end{cases} \tag{4}$$
   For the refined sharp-asymptotic bound (2), recall from `ASB-38` Thm. 1 Step 5 that the last three $V_{XZ} \times V_{XZ}^\perp$ matching rows satisfy $U_3 + U_{5,AB} + U_{5,BA} + U_6 \le \frac{1}{2}$ and $V_3 + V_{5,AB} + V_{5,BA} + V_6 \le \frac{\varepsilon}{2}$, together with the diluted ideal-weight bounds at $(A_{1/M}^{(X)}, B_{1/N}^{(Z)})$: $U_{5,AB} \le \frac{e^2}{2}(\frac{1}{N} + \varepsilon)$, $U_{5,BA} \le \frac{e^2}{2}(\frac{1}{M} + \varepsilon)$, and $U_6 \le \frac{e^2}{2}(\frac{1}{MN} + \varepsilon)$. Applying Cauchy–Schwarz **while explicitly retaining the $+\varepsilon$ terms inside $U_{5,AB}, U_{5,BA}$** yields
   $$
   \begin{aligned}
   2\big(\sqrt{U_3 V_3} + 2\sqrt{U_{5,AB} V_{5,AB}} + 2\sqrt{U_{5,BA} V_{5,BA}} + \sqrt{U_6 V_6}\big)
   &\;\le\; 2\sqrt{\big(U_3 + U_{5,AB} + U_{5,BA} + U_6 + 3 U_{5,AB} + 3 U_{5,BA}\big)\frac{\varepsilon}{2}} \\
   &\;\le\; \sqrt{1 + 3e^2\!\left(\tfrac{1}{M} + \tfrac{1}{N} + 2\varepsilon\right)}\,\sqrt{\varepsilon} \\
   &\;\le\; \left(1 + \sqrt{3}\,e\sqrt{\tfrac{1}{M} + \tfrac{1}{N}}\right)\sqrt{\varepsilon} + \min\!\big(\sqrt{\varepsilon},\; \sqrt{6}\,e\,\varepsilon,\; 3e^2\varepsilon^{3/2}\big),
   \end{aligned}
   $$
   using $\sqrt{1 + a + b} \le \sqrt{1+a} + \min(\sqrt{b}, b/2) \le 1 + \sqrt{a} + \min(\sqrt{b}, b/2)$ with $a = 3e^2(\frac{1}{M} + \frac{1}{N})$, $b = 6e^2\varepsilon$, together with the all-$(M, N)$ cap $2\sqrt{\varepsilon}$. Note that keeping the $+\varepsilon$ remainder shows $\varepsilon \to 0$ must accompany $\min(M, N) \to \infty$ when writing $((\sqrt{e}+1)^2 + o(1))\sqrt{\varepsilon}$ without the extra $\varepsilon$/$\varepsilon^{3/2}$ term.
3. ***Unitary torus trigonometric polynomial:*** For $(\theta_A, \theta_B) \in \mathbb T^2$, define
   $$r(\theta_A, \theta_B) \;:=\; \operatorname{Tr}\!\Big[O_{\mathrm{out}}\Big(J_{\mathrm{un}}\big(\mathcal Q[U_X(e^{i\theta_A}), V_Z(e^{i\theta_B})]\big) - J_{\mathrm{un}}\big(\mathcal S_+[U_X(e^{i\theta_A}), V_Z(e^{i\theta_B})]\big)\Big)\Big].$$
   In the $H_{XZ}$ basis, $O_{\mathrm{out}} = |+, iX\rangle\langle +, iZ| + |+, iZ\rangle\langle +, iX|$, with spectrum $\{-1, 0^6, +1\}$ ($\lambda_{\max} - \lambda_{\min} = 2$). Using $J_{\mathrm{un}} = 2 J_{\mathrm{state}}$ and $K(e^{i\theta}) = \frac{1}{2}\begin{pmatrix} 1+\cos\theta & \sin\theta \\ \sin\theta & 1-\cos\theta \end{pmatrix}$, the ideal contribution is $r_{\mathrm{id}}(\theta_A, \theta_B) = 2(K_{\mathrm{tot}}[1, 2] + K_{\mathrm{tot}}[2, 1]) = \sin\theta_A \sin\theta_B$, so $\partial_{\theta_A}\partial_{\theta_B} r_{\mathrm{id}}(0, 0) = 1$. Each $A$-slot contributes $J_{\mathrm{diag}}(e^{i\theta_A})^\top \in \mathrm{span}\{1, e^{i\theta_A}, e^{-i\theta_A}\}$ with $\frac{d}{d\theta_A} J_{\mathrm{diag}}(e^{i\theta_A})^\top\big|_0 = +Y_a$ (and similarly $+Y_b$ for each $B$-slot). Because $M, N \ge 1$, $r(\theta_A, \theta_B)$ is a real trigonometric polynomial of bidegree at most $(M, N)$ satisfying
   $$\partial_{\theta_A}\partial_{\theta_B} r(0, 0) \;=\; MN\operatorname{Tr}[M_G W_{1,1}] - 1.$$
4. ***Pointwise bound and discrete M. Riesz interpolation:*** For any normalized states $\rho, \sigma$ with $\mathrm{TD}(\rho, \sigma) \le \varepsilon$, decomposing $\rho - \sigma = P - Q$ ($P, Q \succeq 0$, $\operatorname{Tr} P = \operatorname{Tr} Q = \mathrm{TD}(\rho, \sigma)$) gives $|\operatorname{Tr}[O_{\mathrm{out}}(\rho - \sigma)]| \le (\lambda_{\max} - \lambda_{\min})\,\mathrm{TD}(\rho, \sigma) = 2\varepsilon$. Since $J_{\mathrm{un}} = 2 J_{\mathrm{state}}$, $|r(\theta_j, \phi_k)| \le 4\varepsilon$ for every $1 \le j \le 2M$ and $1 \le k \le 2N$. By the exact **M. Riesz trigonometric interpolation formula** for any trigonometric polynomial $T$ of degree $\le D$ ($D \ge 1$),
   $$T'(0) \;=\; \sum_{j=1}^{2D} w_j^{(D)}\, T\!\left(\frac{(2j-1)\pi}{2D}\right), \qquad w_j^{(D)} \;:=\; \frac{(-1)^{j-1}}{4D \sin^2\!\big(\frac{(2j-1)\pi}{4D}\big)}, \qquad \sum_{j=1}^{2D} \big|w_j^{(D)}\big| \;=\; D.$$
   *(Evaluating at $T(\theta) = \sin(D\theta)$, where $T(\theta_j) = (-1)^{j-1}$ and $T'(0) = D$, immediately gives $\sum_{j=1}^{2D} |w_j^{(D)}| = D$.)* Applying Riesz's identity in $\theta_A$ ($D = M$) and then in $\theta_B$ ($D = N$) yields
   $$\big|\partial_{\theta_A}\partial_{\theta_B} r(0, 0)\big| \;=\; \left|\sum_{j=1}^{2M}\sum_{k=1}^{2N} w_j^{(M)} w_k^{(N)}\, r(\theta_j, \phi_k)\right| \;\le\; \left(\sum_{j=1}^{2M} |w_j^{(M)}|\right)\!\left(\sum_{k=1}^{2N} |w_k^{(N)}|\right) \cdot 4\varepsilon \;=\; 4MN\varepsilon.$$
   At $M = 1$, $\theta_1 = \pi/2, \theta_2 = 3\pi/2$ ($w_1^{(1)} = +\frac{1}{2}, w_2^{(1)} = -\frac{1}{2}$), so $A$ is queried only on $R_X(\mp\pi/2)$ together with $\{I, X\}$ from the leakage pairs.
5. ***Conclusion:*** By the triangle inequality, $1 - 4MN\varepsilon \le MN|\operatorname{Tr}[M_G W_{1,1}]|$. Dividing by $MN > 0$ and substituting Step 2 yields (1)–(3). $\square$

*(In particular, at $M = 1$, all $4 + 4N$ test pairs lie in $\{|c_A| = 1\} \times \mathbb D \subset \mathcal B_{\mathrm{EU}}$, establishing **$Q_\varepsilon^{\mathrm{QC\text{-}CC}(1, N)}(\mathcal S_2|_{\mathcal B_{\mathrm{EU}}}) = \Omega(\varepsilon^{-1/2})$** unconditionally!)*

<a id="22-truncated-table"></a>
### 2.2 Strictly Truncated 8-Digit Lower-Bound Table (All 35 Entries)

Multiplying (1) by $MN\sqrt{\varepsilon}$ yields $MN\sqrt{\varepsilon} \ge (a_1 + a_2\sqrt{\varepsilon})^{-1}$. Combining with the trivial feasibility floor $MN \ge 1$ ($MN\sqrt{\varepsilon} \ge \sqrt{\varepsilon}$) raises the all-$\varepsilon$ constants via the unique positive crossover $s_* = \frac{-a_1 + \sqrt{a_1^2 + 4a_2}}{2a_2}$:
- General $(M, N)$: $s^*_{\mathrm{gen}} = 0.107297224630\ldots$ ($\varepsilon_* \approx 0.0115127$).
- Single-slot $M = 1$: $s^*_{M=1} = 0.148876744684\ldots$ ($\varepsilon_* \approx 0.0221643$).
- Fixed-split $q_{\mathrm{fix}} = M + N \ge 2$: AM–GM gives $q_{\mathrm{fix}}\varepsilon^{1/4} \ge 2\sqrt{MN\sqrt{\varepsilon}}$, and for $\sqrt{\varepsilon} > s^*_{\mathrm{gen}}$, $q_{\mathrm{fix}}\varepsilon^{1/4} \ge 2\varepsilon^{1/4} > 2\sqrt{s^*_{\mathrm{gen}}}$.
- Variable-split mixtures ($m_h + n_h \le q_{\mathrm{var}}$): padding unused slots embeds into $\mathrm{QC\text{-}CC}(q_{\mathrm{var}}, q_{\mathrm{var}})$, giving $q_{\mathrm{var}}\varepsilon^{1/4} \ge \sqrt{(a_1 + a_2\sqrt{\varepsilon})^{-1}}$; for $\sqrt{\varepsilon} > s^*_{\mathrm{gen}}$ and $\varepsilon < 1/2$, $q_{\mathrm{var}} \ge 1$ gives $q_{\mathrm{var}}\varepsilon^{1/4} \ge \varepsilon^{1/4} > \sqrt{s^*_{\mathrm{gen}}}$.

**Exact 10-digit rational ceilings** (`ceil(x * 10^10) / 10^10`, verified to 60 digits):
$$a_{1,\mathrm{sh}} = (\sqrt{e}+1)^2 \le 7.0157243699, \quad a_{1,\mathrm{si}} = e + 2\sqrt{e} + 2 \le 8.0157243699, \quad a_{2,g} = 3e + 4 \le 12.1548454854,$$
$$a_{1,M1} = \sqrt{e} + 3 \le 4.6487212708, \quad a_{2,M1} = 6\sqrt{e} + 4 \le 13.8923276243.$$

**All 35 8-digit entries below are strictly truncated (`floor(x * 10^8) / 10^8`, verified to 60 digits against both exact $e$ and the 10-digit rational ceilings):**

| Regime (`Theorem 1` + $M, N \ge 1$) | $MN\sqrt{\varepsilon} \ge$ | $q_{\mathrm{fix}}\varepsilon^{1/4} \ge$ | $q_{\mathrm{var}}\varepsilon^{1/4} \ge$ | $M = 1:\; N\sqrt{\varepsilon} \ge$ | Alg.-only $MN\sqrt{\varepsilon}$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Asymptotic sharp ($\min(M,N)\to\infty, \varepsilon\to 0$)**$^*$ | **`0.14253695`** | **`0.75508133`** | **`0.37754066`** | **`0.21511291`** | `0.14253695` |
| **Asymptotic simple (all $M, N \ge 1$, $\varepsilon \to 0$)** | `0.12475478` | `0.70641287` | `0.35320643` | `0.21511291` | `0.12475478` |
| **All $\varepsilon \in (0, 10^{-6}]$** | `0.12456590` | `0.70587789` | `0.35293894` | `0.21447198` | `0.12456590` |
| **All $\varepsilon \in (0, 10^{-4}]$** | `0.12289129` | `0.70111709` | `0.35055854` | `0.20887097` | `0.12289129` |
| **All $\varepsilon \in (0, 10^{-2}]$** | `0.10832817` | `0.65826491` | `0.32913245` | `0.16561901` | `0.10832817` |
| **All $\varepsilon \in (0, 1/4]$** | **`0.10729722`** | **`0.65512510`** | **`0.32756255`** | **`0.14887674`** | `0.07095647` |
| **All $\varepsilon \in (0, 1/2)$** | **`0.10729722`** | **`0.65512510`** | **`0.32756255`** | **`0.14887674`** | `0.06020289` |
| *Prior `ASB-38` (sharp asymp / all $< 1/2$)* | *0.11327445 / 0.06729987* | *0.67312541 / 0.51884438* | *0.33656270 / 0.25942219* | *0.16707533 / 0.08133812* | — |
| *Gain vs. `ASB-38` (sharp asymp / all $< 1/2$)* | **`+25.8%` / `+59.4%`** | **`+12.2%` / `+26.3%`** | **`+12.2%` / `+26.3%`** | **`+28.8%` / `+83.0%`** | — |
| *Gain vs. `ASB-14` / `ASB-24` (sharp asymp)* | **`5.41×` / `7.08×`** | **`2.33×` / `2.66×`** | **`2.33×` / `2.66×`** | **`4.99×` / `6.52×`** | — |

*$^*$Note `0.14887674 / 0.08133812 - 1 = +83.0344% -> +83.0%`. The sharp `MN` constant `0.14253695` assumes $\min(M, N) \to \infty$ and $\varepsilon \to 0$; `q_fix` (`0.75508133`) and `q_var` (`0.37754066`) hold **unconditionally** as $\varepsilon \to 0$ because fixed $M = O(1)$ forces $q = \Omega(\varepsilon^{-1/2}) \gg \varepsilon^{-1/4}$. At $M = 1$, the multiplicative gap to one-branch Schur (`1.22033 / sqrt(eps)`) narrows from `7.30×` to **`5.67×`**, and to one-branch dPBT (`2.44066 / sqrt(eps)`) narrows from `14.61×` to **`11.35×`**. Fairness decomposition on the all-$\varepsilon$ row: applying the $M, N \ge 1$ floor alone to `ASB-38` Eq. (1) yields `0.09662196` (`+43.6%`), and the Riesz–Bernstein upgrade contributes a further pure `+11.0%` to `0.10729722`.*

<a id="23-witness-uniqueness"></a>
### 2.3 Witness Uniqueness Across Pseudoreal, Computational-Real, and Complex Hermitian Spaces

Consider the linear space of $32 \times 32$ Hermitian adaptive $A \prec B$ causal annihilators ($\operatorname{Tr}[M_{AB} W_{AB}] = 0$ for all $A \prec B$ combs $W_{AB}$) constrained to satisfy $P_{V_{XZ}}(M_G - M_{AB})P_{V_{XZ}} = 0$ on the exact 9-dimensional kernel subspace $V_{XZ}$ (`ASB-38` Step 2). The nullspace dimension depends sharply on the ambient real structure:

| Ambient $32 \times 32$ space | Causal-annihilator dim | Rank on $V_{XZ}$ | `null_dim` | Description of nullspace |
| :--- | :---: | :---: | :---: | :--- |
| **Pseudoreal real-symmetric** (`U_slot^{\otimes 2} \otimes U_PCT`, `ASB-39` Lem. 1) | **`14`** *(15 incl. $I_{32}$)* | **`14`** | **`0`** | **$M_{AB} = -YZYII$ is strictly unique** |
| **Computational-basis real-symmetric** | `20` | `16` | **`4`** | Orthogonal basis $N_1, N_2, N_3, N_4$ below |
| **Full complex Hermitian** | `40` | `32` | **`8`** | $N_1, \dots, N_4$ plus $N_5, \dots, N_8$ below |

Explicit mutually orthogonal nullspace basis on wire order $(P, a, b, C, T)$ (stacked singular values `[8, 8, 8, 8]`, every $N_k$ satisfies $P_{V_{XZ}} N_k P_{V_{XZ}} = 0$ and $\operatorname{Tr}[N_k W_{AB}] = 0$ on all adaptive $A \prec B$ combs):
- **Computational real-symmetric (`null_dim = 4`):**
  $$N_1 = X_P(I_a + X_a)X_b I_{CT}, \quad N_2 = Y_P(I_a + X_a)Y_b I_{CT}, \quad N_3 = Y_P Y_a(I_b + X_b) I_{CT}, \quad N_4 = Z_P X_a(I_b + X_b) I_{CT}.$$
  Hence $M_{AB} = -YZYII + \sum_{k=1}^4 c_k N_k$ is a 4-parameter family of valid computational-real-symmetric witnesses (and symmetrically for $M_{BA} = +YYZII$).
- **Additional complex Hermitian directions (`null_dim = 8`):**
  $$N_5 = X_P(I_a + X_a)Y_b I_{CT}, \quad N_6 = Y_P(I_a + X_a)X_b I_{CT}, \quad N_7 = Y_P X_a(I_b + X_b) I_{CT}, \quad N_8 = Z_P Y_a(I_b + X_b) I_{CT}.$$

Every $N_1, \dots, N_8$ is purely imaginary antisymmetric in the pseudoreal `U_slot^{\otimes 2} \otimes U_PCT` basis, so anti-unitary time-reversal symmetrization (`ASB-39` Lem. 1) kills all eight directions. Finally, attempting to boost $O_{\mathrm{out}}$ with the complementary $v_A v_B$ coherence term $O_{03} := |+, I\rangle\langle -, -iY| + \mathrm{h.c.}$ (or $O_{12} \pm O_{03}$) admits **no** causal annihilator on $V_{XZ}$ in **any** of the three spaces (exact least-squares residual $\sqrt{2}$).

<a id="24-corollary-1-1"></a>
### 2.4 Corollary 1.1 (All-$d \ge 3$ Dimension Transfer)

> **Corollary 1.1 (`PROVED` — All-$d \ge 3$ Transfer).**
> *By the pinching embeddings of `ASB-14` Step 4 (cf. `ASB-38` Cor. 1.2 in [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md)), Theorem 1 transfers to every $d \ge 3$:*
> 1. ***Single-block pinching embedding ($\tilde\Phi(\rho) = J\Phi(J^\dagger\rho J)J^\dagger + \Pi_\perp \rho \Pi_\perp$):*** *The $4MN$ signal pairs lift to **2-unitary pinched mixtures** $\frac{1}{2}\mathrm{Ad}_{U\oplus I_\perp} + \frac{1}{2}\mathrm{Ad}_{U\oplus(-I_\perp)}$ and the 4 leakage pairs lift to **4-unitary pinched mixtures** (2-unitary for $A$ at $M = 1$). Every constant in §2.2 holds verbatim with **zero $d$-loss** under half-diamond error $\le \varepsilon$ (or trace distance $\le \varepsilon$ on $J|\Phi_2^+\rangle$). On full $|\Phi_d^+\rangle$, conditioning incurs a factor $d/2$ in $\varepsilon$.*
> 2. ***Block-replication embedding on full $|\Phi_d^+\rangle$ ($k = \lfloor d/2\rfloor$):***
>    - ***Even $d = 2k$:*** *Signal pairs are **pure unitaries** and leakage pairs are **2-unitary mixtures** (pure unitaries for $A$ at $M = 1$); every §2.2 constant holds verbatim for all $\varepsilon \in (0, 1/2)$.*
>    - ***Odd $d = 2k + 1$:*** *Signal pairs are **2-unitary pinched mixtures** and leakage pairs are **4-unitary pinched mixtures** (2-unitary for $A$ at $M = 1$). Conditioning $|\Phi_d^+\rangle$ on $P_{2k}$ maps $\varepsilon \mapsto \varepsilon' = \frac{d}{d-1}\varepsilon$, so Theorem 1 applies for all **$\varepsilon < \frac{d-1}{2d}$**, multiplying the $MN\sqrt{\varepsilon}$ (and $M = 1$) constants by $\sqrt{(d-1)/d} \ge \sqrt{2/3}$ and the $q_{\mathrm{fix}}, q_{\mathrm{var}}$ constants by $((d-1)/d)^{1/4}$. (Each intermediate finite-$\varepsilon$ row $\varepsilon' \le \varepsilon_0$ for $\varepsilon_0 \in \{10^{-6}, 10^{-4}, 10^{-2}, 1/4\}$ accordingly requires $\varepsilon \le \frac{d-1}{d}\varepsilon_0$.)*

---

<a id="3-interior-disk-emulation"></a>
## 3. Uniform Unknown-Radius Interior Disk Emulation on Full $\mathcal S_2$ (`ASB-59`)

In [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md) (`ASB-40` Prop. 2.1), exact interior emulation on $|c| = r < 1$ required the radius $r$ to be **known in advance** and incurred a $1/r^2$ query blow-up as $r \to 0$. Theorem 2 removes **both** limitations at once via two-stage eigenbasis alignment and a one-line perpendicular-distance lemma.

> **Theorem 2 (`PROVED` — Uniform Unknown-Radius Interior Disk Emulation on Full $\mathcal S_2$).**
> *Fix any noise margin $\eta_0 \in (0, 1]$ and any target accuracy $\varepsilon \in (0, 1/2)$. There exists a two-stage classically adaptive, **completely unentangled** single-copy protocol $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ calling $A$ once and $B$ at most*
> $$N \;\le\; \left\lceil\frac{59.23}{\eta_0}\ln\frac{2}{\varepsilon}\right\rceil + 4 \qquad \left(\text{clean rational }\alpha = \tfrac{1}{2},\; m_1 = m_3:\; \left\lceil\frac{59.67}{\eta_0}\ln\frac{2}{\varepsilon}\right\rceil + 4\right) \tag{5}$$
> *times such that for **every** arbitrary (possibly non-unital) $A \in \mathrm{CPTP}_2$ and **every** $Z$-Schur channel $B_c$ with **unknown** $c \in \mathbb D$, $|c| \le 1 - \eta_0$ (including $c = 0$), the **full-control** half-diamond error satisfies*
> $$\frac{1}{2}\big\|\mathcal Q[A, B_c] - \mathcal S_2[A, B_c]\big\|_\diamond \;\le\; 2(\sqrt{2} - 1)\,\varepsilon \;<\; 0.8285\,\varepsilon \;<\; \varepsilon.$$
> *As $\eta_0 \to 0^+$, the optimal prefactor improves to $\le 47.60$ (exact `47.595533...`). By $X \leftrightarrow Z$ symmetry, swapping roles emulates $A_{c_A}$ with $|c_A| \le 1 - \eta_0$ and arbitrary $B \in \mathrm{CPTP}_2$ using $1$ call to $B$ and $N$ calls to $A$.*

**Proof.** Set $L := \ln(2/\varepsilon) > 0$, write $c = u + iv = r e^{i\phi}$, $v_{\mathrm{vec}} := (u, v) \in \mathbb R^2$ ($r = \|v_{\mathrm{vec}}\|_2 \le 1 - \eta_0$), and pick integers $m_1, m_2, m_3 \ge 1$ below ($N = 2m_1 + m_2 + m_3$).

- **Protocol:**
  1. *Stage 1 (coarse phase axis, $2m_1$ calls to $B_c$):* Apply $B_c$ to $m_1$ copies of $|+\rangle$ measured in $X$ (outcomes in $\{-1, +1\}$, mean $\bar u_1$) and $m_1$ copies measured in $-Y$ (mean $\bar v_1$). Set $\hat v_1 := (\bar u_1, \bar v_1)$ and $\hat\phi := \operatorname{atan2}(\bar v_1, \bar u_1)$ (with $\hat\phi := 0$ if $\hat v_1 = (0, 0)$).
  2. *Stage 2 (fresh aligned unbiased estimate, $m_2 + m_3$ calls to $B_c$):* Form the de-rotated channel $\tilde B := \mathrm{Ad}_{R_Z(+\hat\phi)} \circ B_c = B_{\tilde c}$, where $\tilde c := c e^{-i\hat\phi} = r e^{i\delta}$ and $\delta := \phi - \hat\phi$. Measure $m_2$ fresh copies of $\tilde B(|+\rangle)$ in $X$ (mean $\bar x_2 \in [-1, 1]$) and $m_3$ fresh copies in $-Y$ (mean $\bar y_3 \in [-1, 1]$). Put $w := \bar x_2 + i\bar y_3$, truncate radially to $w_{\mathrm{tr}} := w / \max(1, |w|) \in \mathbb D$, and set $\hat c := w_{\mathrm{tr}} e^{i\hat\phi} \in \mathbb D$.
  3. *Stage 3 (exact switch on classical estimate, $1$ call to $A$, $0$ calls to $B$):* Decompose $B_{\hat c} = \frac{1+|\hat c|}{2}\,\mathrm{Ad}_{V_Z(e^{i\hat\gamma})} + \frac{1-|\hat c|}{2}\,\mathrm{Ad}_{Z V_Z(e^{i\hat\gamma})}$ ($\hat\gamma := \arg\hat c$). Sample the known unitary $V$ with these probabilities and execute controlled-$V$ before $A$ (on $|1\rangle_C$) and after $A$ (on $|0\rangle_C$). This realizes $\mathcal S_2[A, B_{\hat c}]$ **exactly** on full 4D input $C \otimes T$.

- **Step 1 (Stinespring 1-slot comb contractivity & truncation bias):** Conditional on $\hat\phi$, Stage 2 uses fresh calls, so $\mathbb E[w e^{i\hat\phi} \mid \hat\phi] = \tilde c e^{i\hat\phi} = c$; averaging over $\hat\phi$ yields $\mathbb E[w e^{i\hat\phi}] = c$ identically (including as $r \to 0^+$!). By linearity of $\mathcal S_2[A, \cdot]$, the average output channel is $\mathcal S_2[A, B_{\mathbb E[\hat c]}]$. For *any* fixed $A \in \mathrm{CPTP}_d$ with Stinespring isometry $V_A : \mathcal H_S \to \mathcal H_S \otimes \mathcal H_{E_A}$, the map $B \mapsto \mathcal S_d[A, B]$ is a 1-slot quantum comb: apply $W_{\mathrm{pre}} := |0\rangle\langle 0|_C \otimes V_A + |1\rangle\langle 1|_C \otimes (I_S \otimes |0\rangle_{E_A})$, then $\mathrm{id}_{C E_A} \otimes B$, then a unitary $U_{\mathrm{post}}$ acting as $I_{S E_A}$ on $|0\rangle_C$ and extending $|\psi\rangle_S |0\rangle_{E_A} \mapsto V_A|\psi\rangle$ on $|1\rangle_C$, then trace out $E_A$. Thus $\mathcal S_2[A, \cdot]$ is contractive in the diamond norm. By $Z$-covariance, $\frac{1}{2}\|B_{c'} - B_c\|_\diamond = \frac{1}{2}\|J_{\mathrm{state}}(B_{c'} - B_c)\|_1 = \frac{1}{2}|c' - c|$. Since $\bar x_2, \bar y_3 \in [-1, 1] \implies |w| \le \sqrt{2}$ and $|w_{\mathrm{tr}} - w| = \max(0, |w| - 1) \le (\sqrt{2} - 1)\mathbf{1}_{|w| > 1}$,
  $$\frac{1}{2}\big\|\mathcal Q[A, B_c] - \mathcal S_2[A, B_c]\big\|_\diamond \;\le\; \frac{1}{2}\big|\mathbb E[\hat c] - c\big| \;=\; \frac{1}{2}\big|\mathbb E[(w_{\mathrm{tr}} - w) e^{i\hat\phi}]\big| \;\le\; \frac{\sqrt{2} - 1}{2}\,\Pr\big[\bar x_2^2 + \bar y_3^2 > 1\big]. \tag{6}$$

- **Step 2 (1-line perpendicular-distance lemma — removes $1/r^2$):** For *all* $v_{\mathrm{vec}}, \hat v_1 \in \mathbb R^2$, $r|\sin\delta| \le \|\hat v_1 - v_{\mathrm{vec}}\|_2$. Indeed, if $\hat v_1 = (0, 0)$ then $r|\sin\phi| \le r = \|v_{\mathrm{vec}}\|_2$; if $\hat v_1 \ne (0, 0)$, let $\hat u_\perp := (-\sin\hat\phi, \cos\hat\phi) \perp \hat v_1$, so $r|\sin\delta| = |\langle\hat u_\perp, v_{\mathrm{vec}}\rangle| = |\langle\hat u_\perp, v_{\mathrm{vec}} - \hat v_1\rangle| \le \|\hat v_1 - v_{\mathrm{vec}}\|_2$ by Cauchy–Schwarz.

- **Step 3 (1-line linear-$p$ KL lemma):** For all $p_0 \in (0, 1)$ and $\alpha > 0$ with $\alpha p_0 \le 1$, set $g(\alpha) := 1 - \alpha + \alpha\ln\alpha \ge 0$ ($> 0$ for $\alpha \ne 1$). Applying $\ln x \ge 1 - x^{-1}$ at $x = \frac{1 - \alpha p_0}{1 - p_0} > 0$ (valid for both $\alpha < 1$ and $\alpha > 1$!) gives
  $$D_{\mathrm{KL}}(\alpha p_0 \,\|\, p_0) \;=\; \alpha p_0\ln\alpha + (1 - \alpha p_0)\ln\frac{1 - \alpha p_0}{1 - p_0} \;\ge\; \alpha p_0\ln\alpha + (1 - \alpha)p_0 \;=\; p_0\, g(\alpha). \tag{7}$$

- **Step 4 (Concentration and exact constants):** Fix $\alpha \in (0, 1)$ and set $t_1 := \sqrt{2L/m_1}$, $t_3 := \sqrt{2L/m_3}$.
  - *Stage 1 (4 tails):* By Hoeffding on $[-1, 1]$, $\Pr[|\bar u_1 - u| > t_1] \le 2 e^{-L}$ and $\Pr[|\bar v_1 - v| > t_1] \le 2 e^{-L}$. On the complement, $r|\sin\delta| \le \|\hat v_1 - v_{\mathrm{vec}}\|_2 \le \sqrt{2}\,t_1$.
  - *Stage 2 transverse (2 tails):* Conditional on $\hat\phi$, $\mathbb E[\bar y_3 \mid \hat\phi] = r\sin\delta$, so $\Pr[|\bar y_3 - r\sin\delta| > t_3 \mid \hat\phi] \le 2 e^{-L}$.
  - *Stage 2 radial (2 tails):* Conditional on $\hat\phi$, $\mu := \mathbb E[\bar x_2 \mid \hat\phi] = r\cos\delta$ obeys $|\mu| \le 1 - \eta_0$. Writing $\bar x_2 > 1 - \alpha\eta_0 \iff K_- < m_2(\alpha\eta_0/2)$ with $K_- \sim \mathrm{Bin}(m_2, p_+)$ and $p_+ = (1 - \mu)/2 \ge \eta_0/2$, Chernoff–Sanov, monotonicity of $p \mapsto D_{\mathrm{KL}}(q\|p)$ for $p \ge q$, and (7) give $\Pr[\bar x_2 > 1 - \alpha\eta_0 \mid \hat\phi] \le \exp(-m_2 D_{\mathrm{KL}}(\alpha\eta_0/2 \,\|\, \eta_0/2)) \le \exp(-m_2(\eta_0/2)g(\alpha))$, and identically for the lower tail $\bar x_2 < -(1 - \alpha\eta_0)$. Setting $m_2 := \lceil\frac{2L}{\eta_0 g(\alpha)}\rceil$ makes their sum $\le 2 e^{-L}$.
  - *Union bound & parameter optimization:* On the intersection of the complements (probability $\ge 1 - 8 e^{-L}$), $|\bar x_2| \le 1 - \alpha\eta_0$ and $|\bar y_3| \le \sqrt{2}\,t_1 + t_3$, so $\bar x_2^2 + \bar y_3^2 \le 1$ whenever $(\sqrt{2}\,t_1 + t_3)^2 \le \alpha\eta_0(2 - \alpha\eta_0)$. Since $2 - \alpha\eta_0 \ge 2 - \alpha$ for all $\eta_0 \in (0, 1]$, taking $m_1 = \lceil c_1 L/\eta_0\rceil$, $m_3 = \lceil c_3 L/\eta_0\rceil$ with $(2/\sqrt{c_1} + \sqrt{2}/\sqrt{c_3})^2 \le \alpha(2 - \alpha)$ yields $\Pr[|w| > 1] \le 8 e^{-L} = 4\varepsilon$, hence by (6) half-diamond error $\le 2(\sqrt{2} - 1)\varepsilon < 0.8285\,\varepsilon < \varepsilon$.
  - Minimizing $(2\rho + 1)(2/\sqrt{\rho} + \sqrt{2})^2$ gives exact ratio $\rho = c_1/c_3 = 2^{-1/3}$. At $\alpha = 0.504$, $2c_1 + c_2 + c_3 = 59.221269\ldots \le 59.23$ (global minimum `59.221263...` at $\alpha \approx 0.504133$). At clean rational $\alpha = 1/2$ and $m_1 = m_3$, $c_1 = c_3 = \frac{4}{3}(2 + \sqrt{2})^2 \approx 15.542472$, $c_2 = \frac{4}{1 - \ln 2} \approx 13.035565$, total $59.662982\ldots \le 59.67$. Because $2\lceil x\rceil + \lceil y\rceil + \lceil z\rceil \le \lceil 2x + y + z\rceil + 3 < \lceil 2x + y + z\rceil + 4$, the ceiling offset is at most $+4$ (even $+3$ suffices). As $\eta_0 \to 0^+$, replacing $2 - \alpha$ by $2$ yields **`47.595533...`** (exact `47.5955338256874` at $\alpha \approx 0.515957$) $\le 47.60$. $\square$

*(Cross-checked with zero Monte Carlo noise via exact 4D binomial summation across $(r, \phi) \in [0, 1 - \eta_0] \times [0, 2\pi)$ — e.g., at $\eta_0 = 0.50, \varepsilon = 0.10, m_1 = m_3 = 94, m_2 = 79$, exact bias error is `2.50e-42` at $r = 0$, `6.68e-17` at $r = 0.25$, and `2.79e-11 << 0.08285` at $r = 0.50$. For general $d$-dimensional interior channels with $J_{\mathrm{state}}(B) \succeq \frac{\eta_0}{d^2} I_{d^2}$, naive Choi tomography achieves $\mathrm{poly}(d)\,\eta_0^{-2}\ln(d/\varepsilon)$; achieving linear $\eta_0^{-1}$ via two-stage eigenbasis alignment in $d \ge 3$ is left open.)*

---

<a id="4-either-unitary-cube-root"></a>
## 4. Coherent Commutator, Exponential $S_{\mathrm{circ}}$, Log-Free $O(\varepsilon^{-1/3})$ Either-Unitary Protocol, and Corner Reduction (`ASB-60`)

<a id="41-theorem-3-1"></a>
### 4.1 Theorem 3(1): All-$d$ Coherent Group-Commutator Circuit $\mathcal C_{\mathrm{coh}}$

Given classical unitary estimates $(\hat U, \hat V) \in \mathrm{U}(d)^2$ of black-box channels $(A, B)$, define the **1-call-each coherent circuit** $\mathcal C_{\mathrm{coh}}^{(0)}(\hat U, \hat V)$ (schedule `AB`: $A$ before $B$) on $\mathcal H_C \otimes \mathcal H_S$:
- On $|0\rangle_C$: apply $A$, then $B$ (exact $B \circ A$).
- On $|1\rangle_C$: apply $\hat V$, then $A$, then $\hat U^\dagger$, then $\hat V^\dagger$, then $B$, then $\hat U$.

For pure unitaries $(A, B) = (\mathrm{Ad}_U, \mathrm{Ad}_V)$, the branch-$|1\rangle_C$ operator is
$$W_1 \;:=\; \hat U V \hat V^\dagger \hat U^\dagger U \hat V \;=\; U\,(g_A^\dagger g_B g_A g_B^\dagger)\,V, \qquad g_A := \hat U^\dagger U,\quad g_B := V \hat V^\dagger. \tag{8}$$
Crucially, $W_1$ is **strictly invariant under arbitrary global phases** $\hat U \mapsto e^{i\alpha}\hat U$, $\hat V \mapsto e^{i\beta}\hat V$, and equals $UV$ exactly whenever $g_A = I_d$ **or** $g_B = I_d$. Define the symmetrized 50/50 mixture $\bar{\mathcal C}_{\mathrm{coh}} := \frac{1}{2}\mathcal C_{\mathrm{coh}}^{(0)} + \frac{1}{2}\mathcal C_{\mathrm{coh}}^{(1)}$, where $\mathcal C_{\mathrm{coh}}^{(1)}$ (`BA`) applies $A \circ B$ on $|1\rangle_C$ and $W_0 := \hat V U \hat U^\dagger \hat V^\dagger V \hat U$ on $|0\rangle_C$. *(Whereas pure unitaries $\mathrm{U}(d)^2$ already admit exact 3-query $C_{u3}$, the power of $\bar{\mathcal C}_{\mathrm{coh}}$ is that its error is **bilinear** in the estimation errors of $A$ and $B$ and degrades smoothly under noise.)*

> **Theorem 3(1) (`PROVED` — All-$d$ Finite-Angle Schur, Rank-2, $X \times Z$, and Non-Unital Identities).**
> 1. ***General $\mathrm{U}(d)^2$ Haar-covariant estimates:*** *Let $g_A, g_B$ be independent with conjugation-invariant distributions ($g \stackrel{d}{=} W g W^\dagger$ for all $W \in \mathrm{U}(d)$) and infidelities $e_A := 1 - \mathbb E[|\operatorname{Tr} g_A|^2]/d^2$, $e_B := 1 - \mathbb E[|\operatorname{Tr} g_B|^2]/d^2$. Set $t := \frac{d^2}{d^2 - 1} e_A e_B \in [0, 1]$. Then*
>    $$\mathbb E\big[g_A^\dagger g_B g_A g_B^\dagger\big] \;=\; (1 - t)\, I_d, \tag{9}$$
>    *and the 50/50 simulator $\bar{\mathcal C}_{\mathrm{coh}}$ has full-control half-diamond error $\frac{1}{2}\|\mathbb E[\bar{\mathcal C}_{\mathrm{coh}}[U, V]] - \mathcal S_d[U, V]\|_\diamond \le t - \frac{t^2}{4}$. (At $d = 2$: exact $e_{\mathrm{eff}} = 1 - p_I = \frac{8}{3} e_A e_B - \frac{32}{15} q_A q_B$ and exact half-diamond error $\frac{4}{3} e_A e_B - \frac{8}{15} q_A q_B$, where $q := \mathbb E[\sin^4(\theta/2)] \ge e^2$.)*
> 2. ***$X$-Schur $\times$ $Z$-Schur exact Pauli formula:*** *For $U = U_X(e^{i\phi_A})$, $V = V_Z(e^{i\phi_B})$, $\hat U = U_X(e^{i\hat\phi_A})$, $\hat V = V_Z(e^{i\hat\phi_B})$ with independent **symmetric** errors $\delta_A := \hat\phi_A - \phi_A \stackrel{d}{=} -\delta_A$, $\delta_B := \hat\phi_B - \phi_B \stackrel{d}{=} -\delta_B$, $e_S := \mathbb E[\sin^2(\delta_S/2)]$, $q_S := \mathbb E[\sin^4(\delta_S/2)]$: $\mathbb E[\mathrm{Ad}_{g_A^\dagger g_B g_A g_B^\dagger}]$ is a Pauli channel with $p_I = 1 - 4 e_A e_B + 4 q_A q_B$, $\mathbb E[g_A^\dagger g_B g_A g_B^\dagger] = (1 - 2 e_A e_B) I_2$, and $\bar{\mathcal C}_{\mathrm{coh}}$ has exact full-control half-diamond error $2 e_A e_B - q_A q_B \le 2 e_A e_B$.*
>    *Moreover, if $A = \mathrm{Ad}_{U_X(e^{i\phi_A})}$ is pure unitary and $B = B_{r_B e^{i\phi_B}}$ ($r_B = 1 - \eta_B \in [0, 1]$) is **noisy** $Z$-Schur, then*
>    $$\frac{1}{2}\big\|\mathbb E[\bar{\mathcal C}_{\mathrm{coh}}[A, B]] - \mathcal S_2[A, B]\big\|_\diamond \;\le\; 2 e_A\big(e_B(r_B) + \tfrac{1}{2}\eta_B\big). \tag{10}$$
> 3. ***Non-unital Kraus identity & polar-unitary lemma (all $d \ge 2$):*** *For arbitrary $B(\rho) = \sum_\beta L_\beta \rho L_\beta^\dagger \in \mathrm{CPTP}_d$, fixed $\hat V \in \mathrm{U}(d)$, and conjugation-invariant $g_A$ with $p_A := 1 - \frac{d^2}{d^2 - 1} e_A$, putting $W_{1,\beta} := \hat U L_\beta \hat V^\dagger \hat U^\dagger U \hat V$,*
>    $$\mathbb E_{g_A}\big[U^\dagger W_{1,\beta} - L_\beta\big] \;=\; (1 - p_A)\!\left(\frac{\operatorname{Tr}(L_\beta \hat V^\dagger)}{d}\,\hat V - L_\beta\right). \tag{11}$$
>    *Furthermore, if $B \in \mathrm{CPTP}_d$ has purity defect $\gamma := 1 - \operatorname{Tr}(J_{\mathrm{state}}(B)^2)$ and $K_1$ is the leading canonical Kraus operator (normalized so $\operatorname{Tr}(K_1^\dagger K_1) = d$) with polar unitary $V_1$, then the entanglement fidelity satisfies $F(B, \mathrm{Ad}_{V_1}) \ge (1 - \gamma)^2 \ge 1 - 2\gamma$.*

**Proof.**
- **Part (1):** Fix $g_B$. By Schur's lemma, conjugation-invariant averaging gives the depolarizing channel $\mathbb E_{g_A}[g_A^\dagger X g_A] = p_A X + (1 - p_A)\frac{\operatorname{Tr} X}{d} I_d$ with $1 - p_A = \frac{d^2}{d^2 - 1} e_A$. Setting $X = g_B$ and multiplying on the right by $g_B^\dagger$ yields $\mathbb E_{g_A}[g_A^\dagger g_B g_A g_B^\dagger] = p_A I_d + (1 - p_A)\frac{\operatorname{Tr} g_B}{d} g_B^\dagger$. Taking $\mathbb E_{g_B}$ and using $\mathbb E_{g_B}[\frac{\operatorname{Tr} g_B}{d} g_B^\dagger] = \frac{\mathbb E[|\operatorname{Tr} g_B|^2]}{d^2} I_d = (1 - e_B) I_d$ gives $\big(p_A + (1 - p_A)(1 - e_B)\big) I_d = (1 - t) I_d$.

  Similarly, $\mathcal E(\cdot) := \mathbb E[\mathrm{Ad}_E(\cdot)]$ ($E := g_A^\dagger g_B g_A g_B^\dagger$) is depolarizing: writing $\mathcal D_{\mathrm{dep}} = \frac{1}{d^2}\mathrm{id}_d + \frac{d^2 - 1}{d^2}\mathcal N_\perp$ where $\mathcal N_\perp(\rho) := \frac{1}{d^2-1}\sum_{(a,b)\ne(0,0)} W_{a,b}\rho W_{a,b}^\dagger$ (traceless Weyl–Heisenberg unitaries), we have $\mathcal E = (1 - e_{\mathrm{eff}})\,\mathrm{id}_d + e_{\mathrm{eff}}\,\mathcal N_\perp$ with $1 - e_{\mathrm{eff}} = F(\mathcal E) = \mathbb E[|\operatorname{Tr} E|^2]/d^2 \ge |\mathbb E[\operatorname{Tr} E]/d|^2 = (1 - t)^2$ by Jensen's inequality, so $e_{\mathrm{eff}} \le 2t - t^2 \le 2t$ (and identically for $\mathcal E'$ on branch $|0\rangle_C$). Factoring out the controlled output unitary $|0\rangle\langle 0|_C \otimes VU + |1\rangle\langle 1|_C \otimes UV$ leaves $V^\dagger E V$ on $|1\rangle_C$ and $U^\dagger E' U$ on $|0\rangle_C$ (which leaves the depolarizing channel invariant). On any pure entangled input $|\psi\rangle = c|0\rangle|\psi_0\rangle + s|1\rangle|\psi_1\rangle$ ($c, s \ge 0$, $c^2 + s^2 = 1$, $\rho_j := |\psi_j\rangle\langle\psi_j|$), the 50/50 error splits as
  $$\Delta_{\mathrm{bar}}(|\psi\rangle\langle\psi|) \;=\; M_2 + \tfrac{1}{2} c^2 e_{\mathrm{eff}}\,|0\rangle\langle 0|_C \otimes (\mathcal N_\perp \otimes \mathrm{id}_R)(\rho_0) + \tfrac{1}{2} s^2 e_{\mathrm{eff}}\,|1\rangle\langle 1|_C \otimes (\mathcal N_\perp \otimes \mathrm{id}_R)(\rho_1),$$
  where $M_2 := -\frac{1}{2} c^2 e_{\mathrm{eff}}|0,\psi_0\rangle\langle 0,\psi_0| - \frac{1}{2} s^2 e_{\mathrm{eff}}|1,\psi_1\rangle\langle 1,\psi_1| - c s t(|0,\psi_0\rangle\langle 1,\psi_1| + |1,\psi_1\rangle\langle 0,\psi_0|)$. Since $|0,\psi_0\rangle \perp |1,\psi_1\rangle$ and $e_{\mathrm{eff}} \le 2t$, $\det(M_2) = c^2 s^2(\frac{1}{4} e_{\mathrm{eff}}^2 - t^2) \le 0$, so its two nonzero eigenvalues have opposite signs and $\|M_2\|_1 = \sqrt{\frac{1}{4} e_{\mathrm{eff}}^2 + c^2 s^2(4t^2 - e_{\mathrm{eff}}^2)} \le t$ (maximized at $c^2 = s^2 = \frac{1}{2}$). By the triangle inequality,
  $$\frac{1}{2}\big\|\Delta_{\mathrm{bar}}(|\psi\rangle\langle\psi|)\big\|_1 \;\le\; \frac{1}{2}\!\left(\|M_2\|_1 + \tfrac{1}{2}(c^2 + s^2) e_{\mathrm{eff}}\right) \;\le\; \frac{1}{4} e_{\mathrm{eff}} + \frac{1}{2} t \;\le\; \frac{1}{4}(2t - t^2) + \frac{1}{2} t \;=\; t - \frac{t^2}{4},$$
  with exact equality $\frac{1}{4} e_{\mathrm{eff}} + \frac{1}{2} t$ at $|\psi\rangle = |+\rangle_C |\Phi_d^+\rangle$ since $\mathcal N_\perp(|\Phi_d^+\rangle\langle\Phi_d^+|) \perp |\Phi_d^+\rangle\langle\Phi_d^+|$. At $d = 2$, $\frac{1}{2}\operatorname{Tr}(E) = 1 - 2s_A^2 s_B^2(1 - (n_A \cdot n_B)^2)$ integrates over independent uniform axes $n_A, n_B \in S^2$ ($\mathbb E[1 - (n_A\cdot n_B)^2] = \frac{2}{3}$, $\mathbb E[(1 - (n_A\cdot n_B)^2)^2] = \frac{8}{15}$) to $t = \frac{4}{3} e_A e_B$ and $e_{\mathrm{eff}} = \frac{8}{3} e_A e_B - \frac{32}{15} q_A q_B$, giving exact error $\frac{4}{3} e_A e_B - \frac{8}{15} q_A q_B$.

- **Part (2):** For $\delta_A := \hat\phi_A - \phi_A$ and $\delta_B := \hat\phi_B - \phi_B$, writing $c_S := \cos(\delta_S/2)$ and $s_S := \sin(\delta_S/2)$, our conventions $U_X(e^{i\phi}) = e^{-i\phi/2} e^{+i\phi X/2}$ and $V_Z(e^{i\phi}) = e^{-i\phi/2} e^{+i\phi Z/2}$ give the exact error unitaries
  $$g_A \;=\; \hat U^\dagger U \;=\; e^{i\delta_A/2}\big(\cos(\delta_A/2)\, I - i\sin(\delta_A/2)\, X\big), \qquad g_B \;=\; V \hat V^\dagger \;=\; e^{i\delta_B/2}\big(\cos(\delta_B/2)\, I - i\sin(\delta_B/2)\, Z\big).$$
  The global phases cancel identically in $E = g_A^\dagger g_B g_A g_B^\dagger$. Using $g_A^\dagger Z g_A = (c_A^2 - s_A^2) Z + 2 c_A s_A Y$ and multiplying on the right by $c_B I + i s_B Z$ yields the exact commutator
  $$E \;=\; (1 - 2 s_A^2 s_B^2)\, I \;+\; 2 i s_A s_B\big(+c_A s_B\, X + s_A c_B\, Z - c_A c_B\, Y\big).$$
  By independence and exact symmetry $\delta_S \stackrel{d}{=} -\delta_S$, every odd power of $s_A$ or $s_B$ averages to $0$, giving $\mathbb E[E] = (1 - 2 e_A e_B) I_2$ ($t = 2 e_A e_B$), $p_I = \mathbb E[(1 - 2s_A^2 s_B^2)^2] = 1 - 4 e_A e_B + 4 q_A q_B$ ($e_{\mathrm{eff}} = 4 e_A e_B - 4 q_A q_B \le 2t$), and zero Pauli cross-terms. Factoring out $|0\rangle\langle 0|_C \otimes VU + |1\rangle\langle 1|_C \otimes UV$ leaves $V^\dagger E V$ on $|1\rangle_C$ and $U^\dagger E' U$ on $|0\rangle_C$; because $V^\dagger P V$ and $U^\dagger P U$ remain traceless unitaries for every $P \in \{X, Y, Z\}$, the conjugated traceless channels $\mathcal N'_\perp$ still satisfy $\mathcal N'_\perp(|\Phi_2^+\rangle\langle\Phi_2^+|) \perp |\Phi_2^+\rangle\langle\Phi_2^+|$. Hence the exact rank-2 bound of Part (1) gives full-control half-diamond error $\frac{1}{4} e_{\mathrm{eff}} + \frac{1}{2} t = 2 e_A e_B - q_A q_B \le 2 e_A e_B$ (matched by 4D Watrous SDP to `2.62e-16`).

  For (10), write $B_{r_B e^{i\phi_B}} = (1 - \frac{\eta_B}{2})\mathrm{Ad}_{V_Z(e^{i\phi_B})} + \frac{\eta_B}{2}\mathrm{Ad}_{Z V_Z(e^{i\phi_B})}$. Because $Z V_Z(e^{i\phi_B}) = V_Z(e^{i(\phi_B + \pi)})$, the second branch shifts $\delta_B \mapsto \delta_B - \pi$ (still symmetric, with $\mathbb E[\sin^2((\delta_B - \pi)/2)] = 1 - e_B(r_B)$). By independence of $(\hat\phi_A, \hat\phi_B)$ from the evaluation query and convexity of the diamond norm,
  $$\frac{1}{2}\big\|\mathbb E[\bar{\mathcal C}_{\mathrm{coh}}[A, B]] - \mathcal S_2[A, B]\big\|_\diamond \;\le\; \left(1 - \frac{\eta_B}{2}\right) 2 e_A e_B(r_B) + \frac{\eta_B}{2}\, 2 e_A\big(1 - e_B(r_B)\big) \;\le\; 2 e_A\big(e_B(r_B) + \tfrac{1}{2}\eta_B\big).$$

- **Part (3):** Substitute $X = L_\beta \hat V^\dagger$ into $\mathbb E_{g_A}[g_A^\dagger X g_A] = p_A X + (1 - p_A)\frac{\operatorname{Tr} X}{d} I_d$ and right-multiply by $\hat V$ to obtain (11). For the polar-unitary lemma, let $\lambda_1 \ge \lambda_2 \ge \dots \ge 0$ ($\sum_i \lambda_i = 1$) be the eigenvalues of $J_{\mathrm{state}}(B)$ with canonical Kraus operators $\sqrt{\lambda_i} K_i$ ($\operatorname{Tr}(K_i^\dagger K_i) = d$). Then $1 - \gamma = \sum_i \lambda_i^2 \le \lambda_1$. The singular values $\sigma_1, \dots, \sigma_d \ge 0$ of $K_1$ satisfy $\sum_j \sigma_j^2 = d$ and $\lambda_1 \sigma_j^2 \le \|\lambda_1 K_1^\dagger K_1\|_{\mathrm{op}} \le \|\sum_i \lambda_i K_i^\dagger K_i\|_{\mathrm{op}} = \|I_d\|_{\mathrm{op}} = 1$, so $\sigma_j \le \lambda_1^{-1/2}$. Thus $\frac{1}{d}\sum_j \sigma_j \ge \frac{\sqrt{\lambda_1}}{d}\sum_j \sigma_j^2 = \sqrt{\lambda_1}$, whence $F(B, \mathrm{Ad}_{V_1}) \ge \lambda_1 \big(\frac{1}{d}\operatorname{Tr}(V_1^\dagger K_1)\big)^2 = \lambda_1\big(\frac{1}{d}\sum_j \sigma_j\big)^2 \ge \lambda_1^2 \ge (1 - \gamma)^2 \ge 1 - 2\gamma$. $\square$

*(Sanity check on non-unital amplitude damping: for $A = U_X$, $B = \mathrm{AD}(\gamma)$ at $\gamma = 2/q$ with $\mathrm{SU}(2)$-twirled $\bar{\mathcal C}_{\mathrm{coh}}$ and $e_A = \sin^2(\frac{\pi}{q+2})$, $q^3 \cdot \mathrm{TD}$ equals `8.80, 10.68, 11.80, 12.41` for $q = 10, 20, 40, 80$ — indicating $O(q^{-3})$ behavior persists even for maximally non-unital channels.)*

<a id="42-theorem-3-2"></a>
### 4.2 Theorem 3(2): Exponentially Easy $S_{\mathrm{circ}} = (\{0\} \cup \mathbb T)^2$

> **Theorem 3(2) (`PROVED` — Exponential $S_{\mathrm{circ}}$ Protocol).**
> *On $S_{\mathrm{circ}} := (\{0\} \cup \mathbb T)^2 \subset \mathbb D^2$, for every integer $m_0 \ge 1$ there is a fixed-split adaptive comb in $\mathrm{QC\text{-}CC}(m_0 + 2, m_0 + 1) \subset \mathrm{QC\text{-}CC}(m_0 + 2, m_0 + 2)$ ($q = 2m_0 + 3$ or $2m_0 + 4$) achieving full-control half-diamond error*
> $$\varepsilon \;\le\; \frac{m_0 + 1}{2^{m_0}} \;=\; O\!\big(q\, 2^{-q/2}\big), \qquad\text{so } Q_\varepsilon(\mathcal S_2|_{S_{\mathrm{circ}}}) \;=\; O\big(\log(1/\varepsilon)\big).$$

**Proof.** Apply $A^{\otimes m_0}$ to $|0\rangle^{\otimes m_0}$ and measure the symmetric-subspace projection $\{P_{\mathrm{sym}}, I - P_{\mathrm{sym}}\}$ (and symmetrically $B^{\otimes m_0}$ on $|+\rangle^{\otimes m_0}$). For $c \in \mathbb T$ (pure unitary), $\operatorname{Tr}[P_{\mathrm{sym}} \rho^{\otimes m_0}] = 1$ (zero false rejection). For $c = 0$ ($\rho = I_2 / 2$), $\operatorname{Tr}[P_{\mathrm{sym}} (I_2/2)^{\otimes m_0}] = \frac{\dim\operatorname{Sym}^{m_0}(\mathbb C^2)}{2^{m_0}} = \frac{m_0 + 1}{2^{m_0}}$.
- Both fail $\implies (c_A, c_B) = (0, 0)$ with certainty: run exact $\mathcal S_2[\Delta_X, \Delta_Z]$ (`0` error, `0` extra calls).
- Only $A$ fails $\implies c_A = 0$: run exact $\mathcal S_2[\Delta_X, B]$ using `1` call to $B$ (sample $I$ or $X$ with prob. $\frac{1}{2}$, `0` error).
- Only $B$ fails $\implies c_B = 0$: run exact $\mathcal S_2[A, \Delta_Z]$ using `1` call to $A$ (`0` error).
- Both pass: run exact 3-query $C_{u3}^{(A)}$ (`A-B-A`, `2` calls to $A$, `1` to $B$). On $\mathbb T^2$ and $\mathbb T \times \{0\}$, $C_{u3}^{(A)}$ has literally `0` error (since $A$ is pure unitary!). On $\{0\} \times \mathbb T$ and $\{(0, 0)\}$, both screens pass with probability $\frac{m_0 + 1}{2^{m_0}}$ and $(\frac{m_0 + 1}{2^{m_0}})^2 \le \frac{m_0 + 1}{2^{m_0}}$, respectively, where half-diamond error is $\le 1$. Pad unused slots with dummy inputs. $\square$

<a id="43-theorem-3-3"></a>
### 4.3 Lemma 3.1 (`KLY_adapt`) & Theorem 3(3): Log-Free $O(\varepsilon^{-1/3})$ Protocol on $\mathcal B_{\mathrm{EU}}$

Naive parallel sine-state phase estimation on $B_{1-1/m}^{\otimes m}$ fails to achieve $e_B = O(1/m)$ (it stalls at constant $e_B \approx 0.176$; see §5.8 refutation #1). We achieve $e_B = O(4^{-L} + \eta^2)$ with **zero logarithmic factors and zero external citations** via adaptive-stopping dyadic sequential powering (inspired by Kimmel–Low–Yoder 2015).

#### Algorithm `KLY_adapt(B_c, L)` (and $X$-Basis Analogue for $A_c$)

Fix integer $L \ge 0$, $\varepsilon_h := 1/8$, threshold $t_{\mathrm{thr}} := 1/2$, $R_0 := 128$, and $a_{\mathrm{step}} := \lceil 128\ln 8\rceil = 267$:
1. **Shift-and-flip randomization:** Sample $\theta \sim \mathrm{Unif}[0, 2\pi)$ and $b \sim \mathrm{Bern}(1/2)$ independently, and wrap every call to $B_c$ into $\tilde B := \mathrm{Ad}_{X^b} \circ \mathrm{Ad}_{R_Z(-\theta)} \circ B_c \circ \mathrm{Ad}_{X^b} = B_{r e^{i\psi}}$, where $\psi := (-1)^b(\phi + \theta) \bmod 2\pi$. *(For $A_c$, wrap with $Z^b$ **outside** $R_X(-\theta)$: $\tilde A := \mathrm{Ad}_{Z^b} \circ \mathrm{Ad}_{R_X(-\theta)} \circ A_c \circ \mathrm{Ad}_{Z^b}$, measuring $Z$ and $+Y$ on $\tilde A(|0\rangle)$.)*
2. **Dyadic levels $j = 0, 1, \dots, L$:** Set power $k_j := 2^j$ and repetitions $R_j := R_0 + a_{\mathrm{step}}(L - j)$. Apply $\tilde B^{k_j}$ to $R_j$ copies of $|+\rangle$ measured in $X$ (mean $u_j$) and $R_j$ copies measured in $-Y$ (mean $v_j$), so $\mathbb E[u_j + i v_j] = r^{2^j} e^{i 2^j \psi}$. Set $w_j := (u_j, v_j)$.
   - *At $j = 0$:* If $\|w_0\|_2 < 1/2$, **STOP** and output $\hat\psi \sim \mathrm{Unif}[0, 2\pi)$. Else set $\hat\psi_0 := \operatorname{atan2}(v_0, u_0) \in (-\pi, \pi]$.
   - *At $j \ge 1$:* If $\|w_j\|_2 < 1/2$, **STOP** and output $\hat\psi := \hat\psi_{j-1}$. Else compute $\alpha_j := \operatorname{atan2}(v_j, u_j)$ and pick the unique real $\hat\psi_j \in [\hat\psi_{j-1} - \pi / 2^j,\; \hat\psi_{j-1} + \pi / 2^j)$ satisfying $2^j \hat\psi_j \equiv \alpha_j \pmod{2\pi}$.
   - If the loop finishes $j = L$ without stopping, output $\hat\psi := \hat\psi_L$.
3. **Un-randomize:** Output $\hat\phi := (-1)^b \hat\psi - \theta \pmod{2\pi}$.

**Deterministic worst-case query budget (zero logs):**
$$Q_{\mathrm{est}}(L) \;=\; 2\sum_{j=0}^L 2^j\big(R_0 + a_{\mathrm{step}}(L - j)\big) \;=\; 2\big((2^{L+1} - 1) R_0 + (2^{L+1} - L - 2) a_{\mathrm{step}}\big) \;<\; 4(R_0 + a_{\mathrm{step}})\, 2^L \;=\; 1580 \cdot 2^L$$
(and at $L = 0$, $Q_{\mathrm{est}}(0) = 2 R_0 = 256 < 1580$). Early stopping uses strictly fewer calls and is padded with dummy inputs.

> **Lemma 3.1 (`PROVED` — Self-Contained `KLY_adapt` Error Guarantee).**
> *For every $r = 1 - \eta \in [0, 1]$, every $\phi \in [0, 2\pi)$, and every integer $L \ge 0$, the error $\delta := \hat\phi - \phi \pmod{2\pi}$ is **independent of $\phi$ and exactly symmetric** ($\delta \stackrel{d}{=} -\delta$, so $\mathbb E[\sin\delta] = 0$ identically, including at $r = 0$), and satisfies*
> $$\mathbb E\big[\sin^2(\delta/2)\big] \;\le\; C_0\, 4^{-L} + C_1\, \eta^2, \qquad C_0 \le 53.39,\quad C_1 \le 15.71. \tag{12}$$

**Proof.**
- *Exact symmetry:* Conditional on $(b, \phi)$, $\psi = (-1)^b(\phi + \theta) \bmod 2\pi$ is uniform on $[0, 2\pi)$ and independent of $(b, \phi)$. Hence $\Delta := \hat\psi - \psi \bmod 2\pi$ is independent of $(b, \phi)$, so $\delta \equiv (-1)^b \Delta \pmod{2\pi}$ satisfies $\delta \stackrel{d}{=} -\delta$ identically (regardless of deterministic half-open tie-breaking at step 2; at $r = 0$, $\hat\phi \sim \mathrm{Unif}[0, 2\pi)$ is likewise exact-symmetric about every $\phi$).
- *Coupled Hoeffding tails:* Because the probe channels $\tilde B^{2^j}$ do not depend on previous estimates $\hat\psi_{j-1}$, couple all $(u_j, v_j)_{j=0}^L$ in advance. Call level $j$ *accurate* if $|u_j - r^{2^j}\cos(2^j\psi)| \le 1/8$ and $|v_j - r^{2^j}\sin(2^j\psi)| \le 1/8$, implying $\|w_j - r^{2^j}(\cos 2^j\psi, \sin 2^j\psi)\|_2 \le \sqrt{2}/8$. By Hoeffding on $[-1, 1]$, $\Pr[\text{level } j \text{ inaccurate}] \le 4\exp(-R_j/128) \le 4 e^{-1} 8^{-(L-j)}$.
- *No-wrap-around induction:* Put $r_{\mathrm{lo}} := \frac{1}{2} - \frac{\sqrt{2}}{8} \approx 0.323223$, $r_{\mathrm{hi}} := \frac{1}{2} + \frac{\sqrt{2}}{8} \approx 0.676777$. If level $j$ is accurate and $\|w_j\|_2 \ge 1/2$, then $r^{2^j} \ge r_{\mathrm{lo}} > \sqrt{2}/8$, so $\cos(\alpha_j - 2^j\psi) > 0$, and by the perpendicular-distance lemma of Theorem 2, $|\sin(\alpha_j - 2^j\psi)| \le \frac{\sqrt{2}/8}{r_{\mathrm{lo}}} \implies |\alpha_j - 2^j\psi| \le \arcsin\big(\frac{\sqrt{2}/8}{r_{\mathrm{lo}}}\big) \approx 0.578679 < \frac{\pi}{3}$. Lift $\psi \in \mathbb R$ so $|\hat\psi_0 - \psi| < \pi/3$ when $j = 0$ is accurate and does not stop. Inductively, if $|\hat\psi_{j-1} - \psi| < \frac{\pi}{3\cdot 2^{j-1}} = \frac{2\pi}{3\cdot 2^j}$ and level $j$ is accurate with $\|w_j\|_2 \ge 1/2$, then $|2^j(\hat\psi_{j-1} - \psi)| < \frac{2\pi}{3}$ and $|\alpha_j - 2^j\psi| < \frac{\pi}{3}$, so $\alpha_j$ lies strictly within $\pi$ of $2^j\hat\psi_{j-1}$ — zero wrap-around — giving $|\hat\psi_j - \psi| = |\alpha_j - 2^j\psi|/2^j < \frac{\pi}{3\cdot 2^j}$.
- *Case split on $r$:*
  - If $r < r_{\mathrm{hi}}$, then $\eta > 1 - r_{\mathrm{hi}} \approx 0.323223$, so $\sin^2(\delta/2) \le 1 < \frac{\eta^2}{(1 - r_{\mathrm{hi}})^2} \approx 9.572\,\eta^2 \le C_1\eta^2$ deterministically (exact `(1 - r_hi)^{-2} = 9.571823...`).
  - If $r \ge r_{\mathrm{hi}}$, let $j_{\max}(r) \in \{0, \dots, L\}$ be the largest $j$ with $r^{2^j} \ge r_{\mathrm{hi}}$, and partition the sample space into $\{\mathcal G, \mathcal F_0, \dots, \mathcal F_L\}$:
    - *$\mathcal G$ (every executed level up to stopping is accurate):* If stopping occurs at $j_* \le L$, accuracy and $\|w_{j_*}\|_2 < 1/2$ force $r^{2^{j_*}} < r_{\mathrm{hi}}$, so $j_* \ge 1$ and $j_* - 1 \ge j_{\max}(r)$. Hence the returned index $k \ge j_{\max}(r)$ satisfies $|\hat\psi_k - \psi| < \frac{\pi}{3\cdot 2^{j_{\max}(r)}}$, giving $\sin^2(\delta/2) \le (\frac{\pi}{6})^2 4^{-j_{\max}(r)}$. If $j_{\max}(r) = L$ (which always holds when $L = 0$!), this is $(\frac{\pi}{6})^2 4^{-L}$. If $j_{\max}(r) < L$, then $r^{2^{j_{\max}+1}} < r_{\mathrm{hi}} \implies 2^{j_{\max}+1}(-\ln r) > c_{\mathrm{hi}} := -\ln r_{\mathrm{hi}} \approx 0.390414$. Using $-\ln(1 - \eta) \le \frac{\eta}{1 - \eta} \le \frac{\eta}{r_{\mathrm{hi}}}$, we get $2^{-j_{\max}} < \frac{2\eta}{r_{\mathrm{hi}} c_{\mathrm{hi}}}$ and $\sin^2(\delta/2) \le \big(\frac{\pi}{3 r_{\mathrm{hi}} c_{\mathrm{hi}}}\big)^2 \eta^2 \approx 15.7078\,\eta^2$.
    - *$\mathcal F_0$ ($j = 0$ inaccurate):* $\Pr[\mathcal F_0] \le 4 e^{-1} 8^{-L} \le 4 e^{-1} 4^{-L}$ and $\sin^2(\delta/2) \le 1$.
    - *$\mathcal F_j$ ($1 \le j \le L$ is the first inaccurate level, and stopping did not occur before $j$):* Then $|\hat\psi_{j-1} - \psi| < \frac{2\pi}{3\cdot 2^j}$, and every subsequent executed update $t \in \{j, \dots, L\}$ shifts $\hat\psi$ by at most $\pi / 2^t$, so $|\hat\psi - \psi| < \frac{2\pi}{3\cdot 2^j} + \sum_{t=j}^L \frac{\pi}{2^t} < \frac{8\pi}{3\cdot 2^j}$, hence $\sin^2(\delta/2) \le (\frac{4\pi}{3})^2 4^{-j}$. Multiplying by $\Pr[\mathcal F_j] \le 4 e^{-1} 8^{-(L-j)}$ and summing over $j = 1, \dots, L$ (empty sum for $L = 0$):
      $$\sum_{j=1}^L 4 e^{-1} 8^{-(L-j)}\!\left(\frac{4\pi}{3}\right)^{\!2} 4^{-j} \;=\; 4 e^{-1}\!\left(\frac{4\pi}{3}\right)^{\!2} 4^{-L}\sum_{j=1}^L 2^{-(L-j)} \;<\; 8 e^{-1}\!\left(\frac{4\pi}{3}\right)^{\!2} 4^{-L}.$$
  Summing gives $C_0 = (\frac{\pi}{6})^2 + 4 e^{-1} + 8 e^{-1}(\frac{4\pi}{3})^2 = 53.384067\ldots \le 53.39$ and $C_1 = \max\!\big((\frac{\pi}{3 r_{\mathrm{hi}} c_{\mathrm{hi}}})^2, (1 - r_{\mathrm{hi}})^{-2}\big) = 15.707819\ldots \le 15.71$. $\square$

> **Theorem 3(3) (`PROVED` — Log-Free $O(\varepsilon^{-1/3})$ Either-Unitary Boundary Protocol).**
> *On the entire noisy boundary $\mathcal B_{\mathrm{EU}} := \{(c_A, c_B) \in \mathbb D^2 : |c_A| = 1 \text{ or } |c_B| = 1\}$, for every integer $L \ge 1$ there exists a fixed-split adaptive comb in $\mathrm{QC\text{-}CC}(M, M)$ with $M = 2370 \cdot 2^L + 2$ ($q = 2M$) — in fact embeddable in a **fixed-order** comb $\mathrm{QC\text{-}FO}(M, M)$ with tail `A-B-A-B`, using only unentangled single-copy probes and 2-copy SWAP tests — whose full-control half-diamond error satisfies*
> $$\sup_{(c_A, c_B) \in \mathcal B_{\mathrm{EU}}} \frac{1}{2}\big\|\mathcal Q[A_{c_A}, B_{c_B}] - \mathcal S_2[A_{c_A}, B_{c_B}]\big\|_\diamond \;\le\; \frac{C_{\mathrm{EU}}}{q^3} \qquad (\text{log-free!}),$$
> *with asymptotic prefactor $\lim_{L\to\infty} q^3 \varepsilon(L) \le 2.12 \times 10^{10}$ under the clean parameters above (and $\le 8.26 \times 10^8$ with optimized $\varepsilon_h = 0.16, R_0 = 391, a_{\mathrm{step}} = 195$, base $12$). Therefore,*
> $$Q_\varepsilon^{\mathrm{QC\text{-}FO}(M,M)}\!\big(\mathcal S_2\big|_{\mathcal B_{\mathrm{EU}}}\big) \;\le\; O(\varepsilon^{-1/3}) \;\ll\; \Omega(\varepsilon^{-1/2}) \;=\; Q_\varepsilon^{\mathrm{QC\text{-}CC}(1,N)}\!\big(\mathcal S_2\big|_{\mathcal B_{\mathrm{EU}}}\big),$$
> *giving the **first proved polynomial exponent separation** between two-sided and single-slot quantum-switch simulation!*

**Proof.** Put $m_0 := 395 \cdot 2^L$ (balancing SWAP vs. `KLY_adapt` calls).
1. *Stage 1 (2-copy SWAP purity screen, $2m_0$ calls per side):* Perform $m_0$ independent 2-copy SWAP tests on $A(|0\rangle)^{\otimes 2}$ and $m_0$ on $B(|+\rangle)^{\otimes 2}$. Since both states have purity $\frac{1 + r^2}{2}$, one SWAP test passes with probability $\frac{1 + (1 + r^2)/2}{2} = 1 - \frac{1 - r^2}{4}$. A pure unitary ($r = 1$) passes all $m_0$ tests with probability **$1$**; a noisy channel ($r = 1 - \eta$) passes all $m_0$ tests with probability
   $$p_{\mathrm{pass}}(1 - \eta) \;=\; \left(1 - \frac{\eta(2 - \eta)}{4}\right)^{\!m_0} \;\le\; \left(1 - \frac{\eta}{4}\right)^{\!m_0} \;\le\; e^{-m_0 \eta / 4}.$$
2. *Stage 2 (4-branch fixed-order tail):* On $\mathcal B_{\mathrm{EU}}$, at least one side is pure, so both screens never fail simultaneously.
   - If $A$'s screen fails ($B$ is pure): run exact 3-query $C_{u3}^{(B)}$ (`B-A-B`, `1` call to $A$, `2` to $B$) $\implies$ error **`0`**.
   - If $B$'s screen fails ($A$ is pure): run exact 3-query $C_{u3}^{(A)}$ (`A-B-A`, `2` calls to $A$, `1` to $B$) $\implies$ error **`0`**.
   - If *both* screens pass: run independent `KLY_adapt(A, L)` and `KLY_adapt(B, L)` ($\le 1580 \cdot 2^L$ calls each), followed by 50/50 $\bar{\mathcal C}_{\mathrm{coh}}[A, B]$ (`1` call each: `A-B` or `B-A`).
   Pad estimation slots to $2m_0 + 1580 \cdot 2^L$ per side, and note that all four tails (`A-B-A`, `B-A-B`, `A-B`, `B-A`) sit as subsequences inside the single **4-slot fixed order `A-B-A-B`** (discarding unused slots with dummy inputs), so the entire protocol belongs to **`QC-FO(M, M) \subset QC-CC(M, M)`** with $M = 2m_0 + 1580 \cdot 2^L + 2 = 2370 \cdot 2^L + 2$. *(By Carathéodory's theorem — or discrete $(2M + 1)$-angle twirling on the degree-$\le M$ trigonometric polynomial — the continuous randomization $\theta \sim \mathrm{Unif}[0, 2\pi)$ reduces identically to a finite convex combination of deterministic combs.)*
3. *Error bound:* By symmetry assume $r_A = 1$ ($\eta_A = 0$) and $r_B = 1 - \eta \in [0, 1]$. By Lemma 3.1 and Theorem 3(1) Eq. (10),
   $$\varepsilon \;\le\; e^{-m_0\eta/4} \cdot 2 e_A(1)\big(e_B(1 - \eta) + \tfrac{1}{2}\eta\big) \;\le\; 2(C_0 4^{-L})\!\left(C_0 4^{-L} + C_1 \eta^2 e^{-m_0\eta/4} + \tfrac{1}{2}\eta e^{-m_0\eta/4}\right).$$
   Using the exact calculus maxima $\sup_{\eta \ge 0} \eta e^{-m_0\eta/4} = \frac{4}{e m_0}$ and $\sup_{\eta \ge 0} \eta^2 e^{-m_0\eta/4} = \frac{64}{e^2 m_0^2}$,
   $$\varepsilon(L) \;\le\; 2 C_0 4^{-L}\!\left(\frac{2}{e m_0} + C_0 4^{-L} + \frac{64 C_1}{e^2 m_0^2}\right) \;=\; O(8^{-L}) \;=\; O(q^{-3}).$$
   As $L \to \infty$, $q^3 \varepsilon(L) \to (4740)^3 \cdot \frac{4 C_0}{395 e} \approx 2.118 \times 10^{10} \le 2.12 \times 10^{10}$. For general $q \ge 9484$, pick the largest $L \ge 1$ with $2(2370\cdot 2^L + 2) \le q$ (at most a factor $8$ overhead); absorb $q < 9484$ into $C_{\mathrm{EU}}$. Comparing with Theorem 1 Eq. (3) yields the exponent separation against $\mathrm{QC\text{-}CC}(1, N)$. $\square$

<a id="44-corollary-3-1"></a>
### 4.4 Corollary 3.1: Exact Full-Disk $\mathbb D^2$ Corner Reduction

> **Corollary 3.1 (`PROVED` — Full-Disk Reduction to Microscopic Corner $\mathcal R(\lambda, \lambda)^2$).**
> *On $X$-Schur $\times$ $Z$-Schur, full-control $\mathcal S_2$ obeys the **exact $\mathrm{U}(1) \times \mathrm{U}(1)$ covariance identity**: for any $\hat\phi_A, \hat\phi_B \in \mathbb R$, letting $U_0 := U_X(e^{i\hat\phi_A})$, $V_0 := V_Z(e^{i\hat\phi_B})$, $\tilde A := \mathrm{Ad}_{U_0^\dagger} \circ A$, $\tilde B := \mathrm{Ad}_{V_0^\dagger} \circ B$, $W_{\mathrm{pre}} := |0\rangle\langle 0|_C \otimes U_0 + |1\rangle\langle 1|_C \otimes V_0$, and $W_{\mathrm{post}} := |0\rangle\langle 0|_C \otimes V_0 + |1\rangle\langle 1|_C \otimes U_0$,*
> $$\mathcal S_2[A, B] \;=\; \mathrm{Ad}_{W_{\mathrm{post}}} \circ \mathcal S_2[\tilde A, \tilde B] \circ \mathrm{Ad}_{W_{\mathrm{pre}}}. \tag{13}$$
> *Consequently, suppose there exist constants $\beta \ge 0$ and $C_{\mathrm{cor}} > 0$ such that for all integers $m \ge 1$ and all $\lambda \in (0, 1/2]$, some comb $\mathcal K_{m,\lambda} \in \mathrm{QC\text{-}CC}(m, m)$ achieves full-control half-diamond error $\delta_{\mathrm{cor}}(m, \lambda) \le C_{\mathrm{cor}}\,\lambda^2 / m^\beta$ on $\mathcal R(\lambda, \lambda)^2$. Then for all $\varepsilon \in (0, 1/4)$,*
> $$Q_\varepsilon\big(\mathcal S_2\big|_{\mathbb D^2}\big) \;=\; O\!\Big(\varepsilon^{-1/(2+\beta)}\ln\frac{1}{\varepsilon}\Big) \;=\; \tilde O\!\big(\varepsilon^{-1/(2+\beta)}\big).$$

**Proof.**
- *Eq. (13):* Every Kraus operator $K_\alpha$ of $\tilde A$ commutes with $U_0$ and every Kraus operator $L_\beta$ of $\tilde B$ commutes with $V_0$. Thus on $|0\rangle_C$, $V_0(L_\beta K_\alpha) U_0 = (V_0 L_\beta)(U_0 K_\alpha)$, and on $|1\rangle_C$, $U_0(K_\alpha L_\beta) V_0 = (U_0 K_\alpha)(V_0 L_\beta)$, preserving all relative Kraus phases between $|0\rangle_C$ and $|1\rangle_C$. *(Requires full-control $\mathcal S_2$ since $W_{\mathrm{pre}}$ entangles $C$ with $S$.)*
- *3-branch overlapping protocol:* Given $\varepsilon \in (0, 1/4)$ and $\eta_0 \in (0, 1/64]$, set $\tau := \frac{3}{4}\eta_0$ and $m_0 := \lceil\frac{1}{g(3/4)\eta_0}\ln\frac{6}{\varepsilon}\rceil \le \lceil\frac{29.21}{\eta_0}\ln\frac{6}{\varepsilon}\rceil$ ($g(3/4) \approx 0.034238$).
  - *Stage 0 (SWAP screen, $2m_0$ calls/side):* Run $m_0$ independent 2-copy SWAP tests on $A(|0\rangle)^{\otimes 2}$ and $m_0$ on $B(|+\rangle)^{\otimes 2}$, letting $\hat s_A, \hat s_B$ be the empirical **failure** fractions, with $\mathbb E[\hat s_S] = p_S = \frac{\eta_S(2 - \eta_S)}{4} \in [\frac{\eta_S}{4}, \frac{\eta_S}{2}]$. By Chernoff–Sanov and the linear-$p$ KL lemma (7) (both $\alpha = 3/4 < 1$ and $\alpha = 3/2 > 1$, with $\frac{1}{2}g(3/2) \approx 0.054099 > g(3/4)$):
    - If $\eta_S \ge 4\eta_0$ ($p_S \ge \eta_0$): $\Pr[\hat s_S \le \tau] \le \exp(-m_0 \eta_0 g(3/4)) \le \varepsilon / 6$.
    - If $\eta_S < \eta_0$ ($p_S \le \eta_0 / 2$): $\Pr[\hat s_S > \tau] \le \exp(-m_0 (\eta_0 / 2) g(3/2)) \le \varepsilon / 6$.
  - *Branch 1 ($\hat s_B > \tau$):* Run Theorem 2 to emulate $B$ at margin $\eta_0$ and error $\varepsilon / 3$ ($N_{\mathrm{T2}} = \lceil\frac{59.23}{\eta_0}\ln\frac{6}{\varepsilon}\rceil + 4$ calls to $B$, `1` to $A$).
  - *Branch 2 ($\hat s_B \le \tau$ and $\hat s_A > \tau$):* Swap $A \leftrightarrow B$ and run Theorem 2 to emulate $A$ at margin $\eta_0$, error $\varepsilon / 3$.
  - *Branch 3 ($\hat s_A \le \tau$ and $\hat s_B \le \tau$):* Choose the largest integer **$L \ge 0$** (note Lemma 3.1's no-wrap-around accuracy check explicitly includes $L = 0$!) with $2^L \le \frac{r_{\mathrm{hi}} c_{\mathrm{hi}}}{4\eta_0}$. Since $\eta_0 \le 1/64 < r_{\mathrm{hi}} c_{\mathrm{hi}}/4 \approx 0.06605$, $L \ge 0$ exists and $2^L > \frac{r_{\mathrm{hi}} c_{\mathrm{hi}}}{8\eta_0}$. Run `KLY_adapt` on $A$ and $B$ with uniform high-probability repetitions $R := \lceil 128\ln\frac{24(L+1)}{\varepsilon}\rceil$ per level ($2(2^{L+1}-1)R$ calls/side). When $\eta_A, \eta_B < 4\eta_0$, $r_S > 1 - 4\eta_0 > 1 - r_{\mathrm{hi}} c_{\mathrm{hi}} \approx 0.7358 > r_{\mathrm{hi}}$, so $2^L(-\ln r_S) \le 2^L(4\eta_0/r_{\mathrm{hi}}) \le c_{\mathrm{hi}} \implies r_S^{2^L} \ge r_{\mathrm{hi}}$. With probability $\ge 1 - 2(L+1)\cdot 4 e^{-R/128} \ge 1 - \varepsilon / 3$, every level on both sides is accurate, neither stops early, and $|\delta_A|, |\delta_B| < \frac{\pi}{3\cdot 2^L} < \frac{8\pi}{3 r_{\mathrm{hi}} c_{\mathrm{hi}}}\eta_0 \le 31.71\,\eta_0 =: \lambda \le 31.71/64 < 1/2$. Apply Eq. (13) using $\mathcal K_{m, \lambda}[\tilde A, \tilde B]$.
- *Exhaustive overlap error check* (branch probabilities $p_1 + p_2 + p_3 = 1$):
  - $\eta_B \ge 4\eta_0$: $\text{err} \le p_1(\varepsilon/3) + (1 - p_1) \le \varepsilon/3 + \varepsilon/6 = \varepsilon/2$.
  - $\eta_A \ge 4\eta_0, \eta_B < 4\eta_0$: if $\eta_B \ge \eta_0$, $\text{err} \le (p_1+p_2)(\varepsilon/3) + p_3 \le \varepsilon/2$; if $\eta_B < \eta_0$, $\text{err} \le p_1 + p_2(\varepsilon/3) + p_3 \le 2\varepsilon/3$.
  - $\eta_A, \eta_B < 4\eta_0$: each $S \in \{A, B\}$ contributes $\le p_S(\varepsilon/3)$ if $\eta_S \ge \eta_0$ or $\le p_S \le \varepsilon/6$ if $\eta_S < \eta_0$; Branch 3 contributes $\le p_3(\varepsilon/3 + \delta_{\mathrm{cor}}(m, \lambda))$. Across all 4 subcases, $\text{err} \le \frac{2}{3}\varepsilon + \delta_{\mathrm{cor}}(m, \lambda)$.
- *Parameter choice:* Take $\eta_0 := \min\!\big(\frac{1}{64},\; c\,\varepsilon^{1/(2+\beta)}\big)$ and, for $\beta > 0$, $m := \lceil \varepsilon^{-1/(2+\beta)}\rceil$ (for **$\beta = 0$**, simply set **$m := 1$**!), with $c := \big(3\cdot (31.71)^2 C_{\mathrm{cor}}\big)^{-1/2}$ so that $\delta_{\mathrm{cor}}(m, \lambda) \le C_{\mathrm{cor}}(31.71\,\eta_0)^2 m^{-\beta} \le \varepsilon/3$. Total error is $\le \varepsilon$ using $M = O\!\big(\eta_0^{-1}\ln\frac{\ln(1/\eta_0)}{\varepsilon} + m\big) = O\big(\varepsilon^{-1/(2+\beta)}\ln(1/\varepsilon)\big)$ padded calls per side. $\square$

---

<a id="5-hybrids-sdps-and-refutations"></a>
## 5. Fixed-Split $q = 3$ Full-$\mathrm{CPTP}_2^2$ Hybrid, Certified Continuous-$\mathbb D^2$ $q = 6$ Closure, Corner SDPs, and Refutations (`ASB-61`)

<a id="51-theorem-4"></a>
### 5.1 Theorem 4: Fixed-Split $q = 3$ Hybrid Simulator on All of $\mathrm{CPTP}_2^2$

In `ASB-41` Theorem 3 ([11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md), §5), the universal one-branch deterministic PBT simulator $\mathcal Q_2^{(B)} \in \mathrm{QC\text{-}CC}(1, 2)$ ($q = 3$, $e_2 = \frac{1}{2}$, $t_2 = 1 - \frac{1}{\sqrt{2}}$) achieved half-diamond error $f_+(1/2) = \frac{1}{8} + \frac{1}{2}\sqrt{\frac{1}{16} + (1 - \frac{1}{\sqrt{2}})^2} \approx 0.31753989$ on $\mathcal S_+$, which is worst on unitaries. Mixing it with the unitary-exact 3-query erasure-recovery circuit $C_{u3}^{\Phi^+}$ (`B-A-B` with $|\Phi^+\rangle$-ancilla, [07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) Thm. 3.2, worst-case alone $\frac{3}{8} = 0.375$) strictly improves $q = 3$ on **all** of $\mathrm{CPTP}_2^2$ (including arbitrary non-unital channels).

> **Theorem 4 (`PROVED` — Fixed-Split Hybrid $\mathcal M_2^{\mathrm{1br}}(\alpha)$ on All $\mathrm{CPTP}_2^2$).**
> *For $\alpha \in [0, 1]$, define the fixed-split adaptive comb $\mathcal M_2^{\mathrm{1br}}(\alpha) := \alpha\, C_{u3}^{\Phi^+} + (1 - \alpha)\,\mathcal Q_2^{(B)} \in \mathrm{QC\text{-}CC}(1, 2)$ ($q = 3$). For **every** pair $(A, B) \in \mathrm{CPTP}_2^2$ (including arbitrary non-unital channels), the half-diamond error on $\mathcal S_+$ obeys*
> $$\sup_{(A, B) \in \mathrm{CPTP}_2^2} \frac{1}{2}\big\|\mathcal M_2^{\mathrm{1br}}(\alpha)\,[A, B] - \mathcal S_+[A, B]\big\|_\diamond \;\le\; \begin{cases} \mathbf{0.310148} & \text{at } \alpha^* \approx 0.271170625229 \;\;(-2.33\%\text{ vs. } 0.317540), \\ \mathbf{0.310149} & \text{at rational } \alpha = \frac{27}{100}. \end{cases}$$

**Proof.** Put $d_{\mathrm{bd}}(B) := \frac{1}{2}\|B - B \circ \mathcal D_{\mathrm{dep}}\|_\diamond$ ($\mathcal D_{\mathrm{dep}}(\rho) := \frac{I_2}{2}\operatorname{Tr}\rho$) and define the Ruskai–Szarek–Werner (RSW) parameter
$$s \;:=\; 3 - 4\, d_{\mathrm{bd}}(B) \;\in\; [0, 3], \qquad\text{so } \frac{4}{3}\, d_{\mathrm{bd}}(B) \;=\; 1 - \frac{s}{3}.$$
*(In RSW normal form $B(\frac{I + r\cdot\sigma}{2}) = \frac{I + (t + \Lambda r)\cdot\sigma}{2}$ with $1 \ge \lambda_1 \ge \lambda_2 \ge |\lambda_3| \ge 0$, $B - B \circ \mathcal D_{\mathrm{dep}}$ kills the Bloch shift $t$ and is Pauli-covariant even for non-unital $B$, giving $d_{\mathrm{bd}}(B) = \frac{1}{4}\max(2\lambda_1, \lambda_1 + \lambda_2 + |\lambda_3|) \in [0, 3/4]$.)* By [07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) (Thm. 3.2, Eq. (2)), for every $(A, B) \in \mathrm{CPTP}_2^2$,
$$\frac{1}{2}\big\|C_{u3}^{\Phi^+}[A, B] - \mathcal S_+[A, B]\big\|_\diamond \;\le\; u(s) \;:=\; \frac{1}{8}\min\!\left(3,\; 3s - \frac{7}{12} s^2\right).$$
For $\mathcal Q_2^{(B)}$ ($F_2 = \frac{1}{2}$, $e_2 = \frac{1}{2}$, $t_2 = 1 - \frac{1}{\sqrt{2}}$, $1 - p_2 = \frac{4}{3} e_2 = \frac{2}{3}$) on $\mathcal S_+$, we combine two valid half-diamond upper bounds:
1. **`ASB-41` Thm. 3:** $\le f_+(1/2) \approx 0.31753989043$.
2. **Exact control-block triangle inequality:** On any state $\rho_{RT}$ with control $|+\rangle_C$, the error matrix $\Delta_{\mathcal Q_2}(\rho_{RT}) := ((\mathcal Q_2^{(B)}[A, B] - \mathcal S_+[A, B]) \otimes \mathrm{id}_R)(\rho_{RT})$ has the $2 \times 2$ control block form
   $$\Delta_{\mathcal Q_2}(\rho_{RT}) \;=\; \begin{pmatrix} \frac{1}{2}(1 - p_2)\big((B \circ \mathcal D_{\mathrm{dep}} - B) \circ A \otimes \mathrm{id}_R\big)(\rho_{RT}) & -\frac{t_2}{2} M_{01} \\ -\frac{t_2}{2} M_{01}^\dagger & 0 \end{pmatrix},$$
   using $\mathcal D_{\mathrm{dep}} \circ A = \mathcal D_{\mathrm{dep}}$ (trace preservation of $A$), where $M_{01} := \sum_{\alpha,\beta}(L_\beta K_\alpha \otimes I_R)\rho_{RT}(K_\alpha L_\beta \otimes I_R)^\dagger$. Since $M_{01}$ is the off-diagonal block of the PSD operator $2(\mathcal S_+[A, B] \otimes \mathrm{id}_R)(\rho_{RT})$ whose two diagonal blocks are normalized density states, $\|M_{01}\|_1 \le 1$. By contractivity under CPTP pre-composition with $A$, $\frac{1}{2}\|((B \circ \mathcal D_{\mathrm{dep}} - B) \circ A \otimes \mathrm{id}_R)(\rho_{RT})\|_1 \le d_{\mathrm{bd}}(B)$. The triangle inequality on diagonal and off-diagonal blocks yields
   $$\frac{1}{2}\big\|\Delta_{\mathcal Q_2}(\rho_{RT})\big\|_1 \;\le\; \frac{1}{2}(1 - p_2)\, d_{\mathrm{bd}}(B) + \frac{t_2}{2}\|M_{01}\|_1 \;\le\; \frac{1}{2} e_2\!\left(\frac{4}{3} d_{\mathrm{bd}}(B)\right) + \frac{t_2}{2} \;=\; \frac{1}{4}\!\left(1 - \frac{s}{3}\right) + \frac{t_2}{2}.$$

By convexity of the diamond norm, the half-diamond error is $\le g_\alpha(s) := (1 - \alpha) q(s) + \alpha u(s)$, where $q(s) := \min\!\big(f_+(1/2),\; \frac{1}{4}(1 - s/3) + \frac{t_2}{2}\big)$. The piecewise breakpoint is $s^* = 3\big(1 - 4(f_+(1/2) - t_2/2)\big) \approx 0.946880627723$, strictly below $s_{\mathrm{cap}} = \frac{18 - 6\sqrt{2}}{7} \approx 1.359245517966$ (where $3s - \frac{7}{12} s^2 = 3$). For any fixed $\alpha \in (0, 1]$:
- on $[0, s^*]$, $q(s)$ is constant and $u(s)$ is strictly increasing $\implies$ max at $s^*$;
- on $[s^*, s_{\mathrm{cap}}]$, $g_\alpha(s)$ is a strictly concave quadratic with unique stationary point $s_0(\alpha) = \frac{6}{7}\big(3 - \frac{2(1-\alpha)}{3\alpha}\big)$;
- on $[s_{\mathrm{cap}}, 3]$, $u(s) = \frac{3}{8}$ is constant and $q(s)$ is strictly decreasing $\implies$ max at $s_{\mathrm{cap}}$.

Hence $\max_{s\in[0,3]} g_\alpha(s) = \max\!\big(\{g_\alpha(s^*), g_\alpha(s_{\mathrm{cap}})\} \cup \{g_\alpha(s_0(\alpha)) : s_0(\alpha) \in [s^*, s_{\mathrm{cap}}]\}\big)$. Optimizing $\alpha$ yields the unique interior minimizer $\alpha^* \approx 0.271170625229$ determined by the **exact envelope condition** $\frac{d}{d\alpha} g_\alpha(s_0(\alpha)) = u(s_0(\alpha^*)) - q(s_0(\alpha^*)) = 0$ at $s_0(\alpha^*) \approx 1.035591391096 \in (s^*, s_{\mathrm{cap}})$, giving (verified to 60 digits):
$$u\big(s_0(\alpha^*)\big) \;=\; q\big(s_0(\alpha^*)\big) \;=\; g_{\alpha^*}\big(s_0(\alpha^*)\big) \;=\; 0.310147326815\ldots \;\le\; \mathbf{0.310148}$$
*(note $g_{\alpha^*}(s^*) \approx 0.30999172234 < g_{\alpha^*}(s_0(\alpha^*))$ strictly; the optimal $\alpha^*$ satisfies the envelope condition $u(s_0(\alpha^*)) = q(s_0(\alpha^*))$, not endpoint balancing $g_\alpha(s^*) = g_\alpha(s_0(\alpha))$)*, while rational $\alpha = \frac{27}{100}$ achieves $0.310148970193\ldots \le \mathbf{0.310149}$. $\square$

*(Cross-checked by exact Watrous half-diamond SDP across 331 adversarial pairs including `AD`, `GAD`, `repl|0>`, `repl|+>`, negative-determinant RSW channels, and random rank-4 non-unital pairs: worst tested error is `0.245529 <= 0.310148` at `H x dephZ(1)`, $s = 1.000$.)*

<a id="52-pauli-exactness"></a>
### 5.2 Real-Axis $[-1, 1]^2$ and General Pauli Channels $\Delta_3^2$ Exact at $q = 2$

As already noted in [07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) (§4.1), any mixture of known Hilbert–Schmidt-orthogonal unitaries (including all qubit Pauli channels $A \in \Delta_3$ and all $d$-dimensional Weyl–Heisenberg Pauli channels) paired with an *arbitrary* (possibly non-unital) channel $B \in \mathrm{CPTP}_d$ admits **exact zero-error ($\varepsilon = 0$) full-control switch simulation $\mathcal S_d[A, B]$ at $q = 2$** (`1 + 1` calls): send half of $|\Phi_d^+\rangle$ through $A$, measure in the Bell basis to sample $P$ with its exact probability $p_P$, and wrap one online call to $B$ in controlled-$P$. On the real dephasing axis $c_A \in [-1, 1]$, an unentangled $|0\rangle / Z$ measurement suffices, matching our diagonal-slot SDP check `[-0.000000, 0.000000]` on $[-1, 1]^2$ (`T = 25`).

<a id="53-reverse-engineering"></a>
### 5.3 Reverse-Engineering Optimal `ABAB` ($q = 4$) and `BABAB` ($q = 5$) (`CERTIFIED SDP`)

All diagonal-slot SDPs below operate in the $\mathbb Z_2 \times \mathbb Z_2$ conjugation-symmetric pseudoreal `U_slot^{\otimes q} \otimes U_PCT` basis (`ASB-39` Prop. 1 & Lem. 1, giving exact half-diamond norm for fixed-$|+\rangle_C$ $\mathcal S_+$ on unital qubit pairs), decomposing the comb matrix $W$ into four $2^{q+1} \times 2^{q+1}$ real-symmetric parity blocks. Dual lower bounds are certified via **ADMM weak duality**: feasible projected dual variables satisfy $0 \preceq Y_t \preceq p_t I$ with $\sum_t p_t = 1$ (valid since $L_t(W) - \rho_t$ is traceless, so $\mathrm{TD} = \operatorname{Tr}(R_{t+})$), yielding `dv = -sum(Y_t rho_t) + 2 min_eig(H) - sum(Z_s W_0)`. *(In this subsection, values are printed to round-to-nearest `:.6f`.)*

- **`ABAB` ($q = 4, T = 104$, cutting-plane refined):** **`[0.023961, 0.024071]`**, `adv_cont = 0.024801` at `(-0.7511, 0.9512 - 0.3085i)`, exact $\mathbb Z_2^2$ spread `0.00e+00` (tighter than `ASB-39`'s `[0.023877, 0.024256]`, `adv = 0.025509`).
  - *Exact parity-block ranks:* `[4, 4, 4, 4]` across all four $32 \times 32$ blocks (traces `0.50344, 0.49653, 0.49303, 0.50700`; Block 0 eigenvalues `0.3209, 0.1072, 0.0626, 0.0126`).
  - *All top-10 dual weights lie on $S_{\mathrm{circ}}$:* `(0, 0): 0.2011`, `(-0.707+0.707i, 0): 0.0703`, `(0, -1): 0.0561`, `(i, 0): 0.0551`, `(0, i): 0.0493`, `(1, 0): 0.0469`, `(-1, 0): 0.0443`, `(0, -0.707+0.707i): 0.0433`, `(i, i): 0.0359`, `(0, 0.707+0.707i): 0.0354`.
  - *Nearly flat error equalization:* `TD(0,0) = 0.023967`, `TD(1,1) = 0.023252`, `TD(1,-1) = 0.011048`, `TD(-1,-1) = 0.023982`, `TD(i,i) = 0.023988`, `TD(i,0) = 0.023952`, `TD(0,i) = 0.023942`, `max_{T^2} = 0.024395`, `max_{[-1,1]^2} = 0.024762`.
  - *Dominant $H_{XZ}^\perp$ leakage mechanism:* Retaining the even-in-$u$ polynomial terms of the entry $\mathrm{out}_{7,7}$ (state $|+\rangle_C(-i|Y\rangle_{PT})$),
    $$\mathrm{out}_{7,7}(c_A, c_B) \;\approx\; 0.0142 - 0.0109 v_B^2 - 0.0081 u_B^2 - 0.0100 v_A^2 - 0.0091 u_A^2 + 0.0090 v_A^2 v_B^2 + 0.0059 v_A^2 u_B^2 + 0.0079 u_A^2 v_B^2 + 0.0055 u_A^2 u_B^2 \;\approx\; 0.012(1 - r_A^2)(1 - r_B^2) + 0.0024,$$
    where the first `≈` omits **6 smaller odd-degree-in-$u$ terms** (`-0.0032 u_B`, `-0.0019 u_A`, `+0.0029 u_A v_B^2`, `+0.0022 u_A u_B^2`, `+0.0017 v_A^2 u_B`, `+0.0013 u_A^2 u_B`; total residual on $\mathbb T \times \{0\}$ of the isotropic fit is `~0.0042–0.0051`). At `(0, 0)`, total leakage `sum(out[4..7]) = 0.00572 + 0.00162 + 0.00237 + 0.01422 = 0.023925 ≈ TD(0, 0)`. By routing $(1 - r_A^2)(1 - r_B^2)$ leakage into $|+\rangle(-i|Y\rangle)$ — which **vanishes automatically whenever $r_A = 1$ or $r_B = 1$** — `ABAB` rescues both causal coherences `out[1, 2] = +0.2352 v_A v_B` and `out[0, 3] = +0.2452 v_A v_B - 0.0014 u_A v_A u_B v_B`, explaining why forbidding $H_{XZ}^\perp$ leakage collapsed `ABAB` by `3.6×` (`0.0865` vs. `0.0240`) in `ASB-39`.
- **`BABAB` ($q = 5, T = 100$):** **`[0.010909, 0.012087]`**, `adv_cont = 0.012323` at `(-0.396 + 0.918i, -0.053 + 0.785i)`, parity ranks `[7, 7, 8, 7]`. Top dual weights: `(0, 0): 0.099`, `(i, 0): 0.067`, `(-0.5, 0): 0.059`, `(-0.71+0.71i, 0): 0.057`.

<a id="54-q6-closure"></a>
### 5.4 Closing the Continuous-$\mathbb D^2$ $q = 6$ Separation Gap (`CERTIFIED SDP`)

In [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md) (`ASB-39`), the $T = 49$ `ABABAB` primal spiked continuously to `0.009531 > 0.009472` (`BBBBAB` LB) at `(0.474, -0.593)`. Warm-starting and adding cutting planes up to $T = 76$ **decisively closes the continuous-$\mathbb D^2$ separation** (all numbers below strictly `floor`/`ceil`!):
- **Certified `ABABAB` ($q = 6, T = 76$):** unrounded `lb = 0.0050147962` (from ADMM weak duality), `ub = 0.0065594153` $\implies$ strict bracket **`[0.005014, 0.006560]`** (`mid = 0.005787`; parity ranks `> 1e-3`: `[15, 16, 14, 16]` on `T = 76`, `[15, 15, 14, 16]` on `T = 74`).
- **Independent full unreduced $512 \times 512$ complex verification of primal $W$:** `min_ev = +5.79e-19`, max `Prop. 1(2)` `diag_err = 2.08e-17`, `norm_err = 8.88e-16`, `link_diff = 7.29e-16`, $\mathbb Z_2^2$ conjugate spread `0.00e+00` *(dual variables $(Y_t, Z_s)$ are verified online via ADMM weak duality; offline primal-only archives certify `UB` and `adv_cont`)*.
- **Exhaustive global continuous-$\mathbb D^2$ search (`EMPIRICAL`):** `92,116` stratified samples + `120` multi-start Nelder–Mead + 2 full-4D Differential Evolution runs + 6 boundary-strata DE runs (`T^2: 0.00674521`, `T x D: 0.00674521`, `D x T: 0.00674521`, `[-1,1]^2: 0.00591821`, `T x {0}: 0.00626021`, `{0} x T: 0.00609314`) converge identically to all 8 decimal places:
  $$\mathbf{\texttt{adv\_cont} \;=\; 0.0068255210 \;\;(\le 0.006826)} \qquad\text{at } (-0.462110,\; 0.038041 \pm 0.632535i),$$
  dropping the old `T = 49` spike `(0.474, -0.593)` from `0.009531` to `0.005404`.
- **Separation margin:** **`0.006826 << 0.009472`** (`ASB-39` certified sequential `BBBBAB` LB) — a **`+0.002646` (`27.94%`)** margin! Also strictly below our independent $T = 74$ sequential `BBBBAB` bracket **`[0.009320, 0.014531]`** (unrounded `0.0093203811`, `0.0145300701`, strict `ceil = 0.014531`!) by `+0.002494` (`26.8%`). *(Recall `adv_cont` is a global numerical optimum rather than an SOS/interval-arithmetic certificate; `UB = 0.006560` is strictly certified on `T = 76`.)*
- **Dual weight migration (`T = 74`):** `(0, 0): 0.045`, `(0.71+0.71i, 0): 0.041`, `(0.5, 0): 0.039`, `(0, 0.5): 0.037`, `(0.5, 0.5): 0.033` — confirming monotonic drop `0.2011 (q=4) -> 0.099 (q=5) -> 0.045 (q=6)`.

#### Full-Disk Alternating Scaling Table ($q = 2..6$, $\mathcal S_+$)

| $q$ | Schedule $(M, N)$ | Certified `[LB, UB]` | Midpoint | `adv_cont` | $q^2\cdot\mathrm{mid}$ | $q^3\cdot\mathrm{mid}$ | $(M+1)^2(N+1)^2\cdot\mathrm{mid}$ | Slope (`mid`) | Slope (`adv`) |
| :-: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **2** | `AB` $(1, 1)$ | `[0.173255, 0.173282]` | `0.173268` | `0.173586` | `0.693` | `1.386` | `2.772` | — | — |
| **3** | `BAB` $(1, 2)$ | `[0.056384, 0.056496]` | `0.056440` | `0.058108` | `0.508` | `1.524` | `2.032` | `-2.77` | `-2.70` |
| **4** | `ABAB` $(2, 2)$ | `[0.023961, 0.024071]` | `0.024016` | `0.024801` | `0.384` | `1.537` | `1.945` | `-2.97` | `-2.96` |
| **5** | `BABAB` $(2, 3)$ | `[0.010909, 0.012087]` | `0.011498` | `0.012323` | `0.287` | `1.437` | `1.656` | `-3.30` | `-3.13` |
| **6** | `ABABAB` $(3, 3)$ | `[0.005014, 0.006560]` | `0.005787` | **`0.006826`** | `0.208` | `1.250` | `1.481` | `-3.77` | **`-3.24`** |

*(Rows $q = 2, 3$ from `ASB-39`; $q = 4, 5$ round-to-nearest `:.6f`; $q = 6$ strict `floor`/`ceil`. Because $q = 6$ has midpoint half-width `0.00077`, the conservative `adv_cont` slope `-3.24` is the more reliable `EMPIRICAL` indicator.)*

<a id="55-q7-and-subfamilies"></a>
### 5.5 Sequential $q = 7$ Full-Disk SDP (Unconverged) and Subfamily Comparisons

At $q = 7$ (`dim = 1024`, four $256 \times 256$ blocks, $T = 72$), first-order ADMM yields strictly valid (`floor`/`ceil`) but **unconverged** brackets (full complex primal check on `BABABAB`: `min_ev = +6.81e-19`, `diag_err = 3.30e-17`, `norm_err = 1.11e-15`):
- **`BABABAB` ($q = 7$, 1600 iters):** `[0.000500, 0.008470]` (unrounded `0.0005006312`, `0.0084693176`), `adv_cont = 0.008498` at `(-0.061 - 0.998i, 0.493 + 0.870i)`, parity ranks `> 1e-3`: `[30, 33, 35, 36]`. *(The true optimum is $\le 0.006560$ by discarding one slot.)*
- **`BBBBBAB` ($q = 7$, 1200 iters):** `[0.002156, 0.020980]` (unrounded `0.0021567961`, `0.0209791098`, scalar ADMM weak-duality bracket).
- *Verdict:* $q = 7$ separation (`BABABAB < BBBBBAB`) is **not yet certified** at 1600 iterations.

#### Subfamily Shares: $S_{\mathrm{circ}}$ and Either-Unitary $\mathcal B_{\mathrm{EU}}$ (`:.6f` round-to-nearest)

| Schedule | $q$ | Full $\mathbb D^2$ mid | $S_{\mathrm{circ}}$ (`T=36`) `[LB, UB]` | Share of $\mathbb D^2$ | $\mathcal B_{\mathrm{EU}}$ (`T=75`) `[LB, UB]` | Share of $\mathbb D^2$ |
| :--- | :-: | :---: | :---: | :---: | :---: | :---: |
| `AB` | 2 | `0.173268` | `[0.173240, 0.173285]` | `100.0%` | `[0.173227, 0.173313]` | `100.0%` |
| `BBA` | 3 | — | `[0.086014, 0.086069]` | — | — | — |
| `BAB` | 3 | `0.056440` | `[0.056124, 0.056190]` | `99.5%` | `[0.056383, 0.056598]` (slope `-2.76`) | `100.1%` |
| `BBAB` | 4 | — | `[0.028131, 0.029018]` | — | — | — |
| `ABAB` | 4 | `0.024016` | `[0.023828, 0.024007]` | **`99.6%`** | `[0.022423, 0.022620]` (slope `-3.20`) | **`93.8%`** |
| `BBBAB` | 5 | — | `[0.016025, 0.018153]` | — | — | — |
| `BABAB` | 5 | `0.011498` | `[0.010630, 0.011692]` | **`97.1%`** | `[0.009353, 0.010882]` (slope `-3.59`) | **`88.0%`** |

*(Both $S_{\mathrm{circ}}$ [$O(q\,2^{-q/2})$] and $\mathcal B_{\mathrm{EU}}$ [$O(q^{-3})$] saturate nearly the entire full-disk error at $q = 2..4$, then peel off starting at $q = 5$. Note exact `ABAB` $S_{\mathrm{circ}}$ share: `0.5*(0.023828 + 0.024007) / 0.024016 = 99.59% -> 99.6%`.)*

<a id="56-corner-and-sar-sdps"></a>
### 5.6 Microscopic Corner $\mathcal R(\lambda, \lambda)^2$ and Offline $Z$-Schur SAR SDPs (`:.6f`)

- **Exact offline parallel $Z$-Schur storage-and-retrieval ($S_N$-covariant spin-$j$ reduction):** Enforcing the exact computational-basis Hamming-weight constraint $(D_j)_{r,r} = p_k = g_k / \binom{N}{k}$ reproduces `ASB-41` Thm. 4's full-disk exact value $\sin^2(\frac{\pi}{2(N+2)})$ to 5–6 digits (`N=1: 0.250000`, `N=2: 0.146447`, `N=3: 0.095492`, `N=4: 0.066987`, `N=6: 0.038060`). On the corner $\mathcal R(\lambda, \lambda)$, $\varepsilon_{\mathrm{SAR}}(N; \lambda) \approx \frac{\lambda/2}{1 + c N^2 \lambda} = \Theta(\min(\lambda, 1/N^2))$:
  - $\lambda = 0.10$ (`/lam`): `N=1: 0.41045`, `N=2: 0.29646`, `N=3: 0.20643`, `N=4: 0.14346` (`4.7×` below full disk), `N=6: [0.0293, 0.1056]`, `N=8: [0.0005, 0.0723]`.
  - Matched $\lambda = 1/N$ (`raw`, `N^2 * raw`, `(N+1)^2 * raw`): `N=1: 0.171434 (0.1714, 0.686)`, `N=2: 0.064301 (0.2572, 0.579)`, `N=3: 0.033246 (0.2992, 0.532)`, `N=4: 0.020116 (0.3219, 0.503)` $\to$ `~0.42 / (N+1)^2` (`~6×` smaller constant than $\pi^2/4 \approx 2.467$, yet strictly $\Theta(1/N^2)$).
- **One-sided corner $\mathbb D \times \mathcal R(\lambda, \lambda)$ (`W`-state / singlet mechanism):** At $\lambda = 0.10$ (`/lam`): `BA [0.24280, 0.24366]`, `AB [0.34868, 0.34901]`, `BBA [0.13945, 0.14122]`, `BAB [0.11996, 0.12553]`, `BBBA [0.07993, 0.08693]`, `BBAB [0.06822, 0.08736]`. Low-rank parity solutions (`BA: [2,1,1,1]`, `BBA: [3,2,1,2]`, `BAB: [3,3,2,1]`) use the symmetric $W$-state $|01\rangle + |10\rangle$ to cancel small phase shifts against $|00\rangle$ while routing the orthogonal singlet $|01\rangle - |10\rangle$ into leak-free exact $\mathcal S_+[A, Z]$.
- **Two-sided matched corner $\lambda_A = 1/(M+1),\; \lambda_B = 1/(N+1)$ (`T = 16`, round-to-nearest `:.6f`):**

| Schedule | $(M, N)$ | Turns | `[LB, UB]` | `cont` | `mid / (lam_A lam_B)` | $(M+1)^2(N+1)^2\cdot\mathrm{mid}$ |
| :--- | :---: | :-: | :---: | :---: | :---: | :---: |
| `AB` | $(1, 1)$ | 2 | `0.060419` | — | `0.2417` | `0.967` |
| `A^2 B^2` | $(2, 2)$ | 2 | `[0.009814, 0.010533]` | `0.012235` | `0.0916` | `0.824` |
| `A^3 B^3` | $(3, 3)$ | 2 | `[0.000990, 0.003977]` | `0.005500` | `0.0397` (`UB: 0.0636`) | `0.636` |
| `A^4 B^4` | $(4, 4)$ | 2 | `[0.000013, 0.002367]` | `0.004367` | `0.0298` (`UB: 0.0592`) | `0.744` |
| `BAB` | $(1, 2)$ | 3 | `[0.016964, 0.017188]` | — | **`0.1025`** | `0.615` |
| `ABBA` | $(2, 2)$ | 3 | `[0.004413, 0.005213]` | `0.005266` | **`0.0433`** (**`5.58×`** below `AB`) | `0.390` |
| `A^2 B^2 A` | $(3, 2)$ | 3 | `[0.001515, 0.003188]` | `0.003289` | `0.0282` | `0.339` |
| `BBAB` | $(1, 3)$ | 3 | `[0.005906, 0.007841]` | — | `0.0550` | `0.440` |
| `ABAB` | $(2, 2)$ | 4 | `[0.004325, 0.005245]` | — | `0.0431` | `0.388` |
| `BABAB` | $(2, 3)$ | 5 | `[0.001307, 0.002697]` | — | `0.0240` | `0.288` |

*(For `ABBA`, `mid * 9 = 0.0433` is `0.2417 / 0.0433 = 5.58×` below `AB`, while `cont * 9 = 0.0474` is `5.10×` below `AB`. On fixed corner $\mathcal R(0.20, 0.20)^2$ [`/lam^2`, `T=25`]: `AB [0.4324, 0.4438]`, `BAB [0.1258, 0.1583]`, `ABAB [0.0356, 0.0705]`, `BABAB [0.0107, 0.0468]`. Because $M, N \le 4$ cannot separate a constant-factor reduction like SAR's `~6×` from an asymptotic power law $m^{-\beta}$, determining $\beta \in [0, 2]$ remains **`OPEN`**.)*

<a id="57-empirical-s2-hybrids"></a>
### 5.7 Empirical Full-$\mathcal S_2$ Hybrid Watrous SDP Survey (`EMPIRICAL`, 153 Adversarial Pairs)

Mixing $C_{u3}^{\Phi^+}$ with `ASB-41`'s 50/50 variable-split one-branch dPBT simulator $\bar{\mathcal Q}_N$ (and fixed-split $\mathcal Q_N^{(B)}$) and evaluating exact full-control half-diamond distance via Watrous's SDP across 153 adversarial pairs in $\mathrm{CPTP}_2^2$ (including `(dephZ(1), dephZ(1))`, `AD(1)`, `repl|0>`, `depol(p)`, and random rank-4 non-unital channels; worst pair `(dephZ(1), dephZ(1))`):

| $q$ | $N$ | 50/50 var-split `ASB-41` $\bar{\mathcal Q}_N$ | 50/50 hybrid $\alpha^*$ | 50/50 hybrid Watrous max (gain) | Fixed `(1, N)` hybrid (12 extremal pairs) |
| :-: | :-: | :---: | :---: | :---: | :---: |
| **3** | 2 | `0.271447` | `0.145` | **`0.232712` (`-14.3%`)** | **`0.26072`** ($\alpha = 0.500$, `-18.5%` vs. `0.31998`) |
| **4** | 3 | `0.181864` | `0.105` | **`0.163251` (`-10.2%`)** | `0.20729` |
| **5** | 4 | `0.129487` | `0.075` | **`0.119776` (`-7.5%`)** | `0.16875` |
| **6** | 5 | `0.096579` | `0.060` | **`0.091038` (`-5.7%`)** | `0.13902` |
| **7** | 6 | `0.074672` | `0.045` | **`0.071312` (`-4.5%`)** | `0.11387` |

<a id="58-refuted-conjectures"></a>
### 5.8 Five Refuted False Conjectures (`REFUTED`)

1. **Parallel sine-state phase estimation on $B_{1-1/m}^{\otimes m}$:** Does *not* achieve $e_B = O(1/m)$; converges to a constant $e_B \approx 0.176$ ($m = 4..24$) because the mean Hamming distance between paired Dicke states $|D_{m,k}\rangle, |D_{m,k+1}\rangle$ is $\Theta(m)$. *Replaced by Lemma 3.1 (`KLY_adapt`).*
2. **Time-reversed `A -> B^N` fixed-split `(1, N)` 50/50 dPBT:** Does *not* produce exact $B \circ A$ on $|0\rangle$ and $A \circ \mathcal E_{\mathrm{PBT}} \circ B$ on $|1\rangle$ using `(1, N)` calls: placing $B$ before $A$ when $A$ precedes $B^{\otimes N}$ requires $N$ copies of $A$, not $B$.
3. **Naive $a_B$-tightened 1-branch $\mathcal Q_N^{(B)}$ bound (`rhs_tight`):** Violated by **`+4.116e-3`** at $N = 2$, $c^2 = 0.75$ on a random rank-4 qubit channel (`td = 0.295815 > 0.291699`).
4. **Naive $a_B$-tightened 50/50 $\bar{\mathcal Q}_N$ bound $\frac{1}{2}(\frac{1}{2}(c^2 a_B + s^2 a_A) + t_N)$:** Passed 1,800 random trials (`max = -2.77e-3`), then **refuted** on the structured extremal test $(N = 2,\; \mathrm{deph}_Z,\; \mathrm{repl}_{|0\rangle},\; c^2 = 0.5,\; |+\rangle|0\rangle)$ with `td = 0.193925 > 0.188113` (violation **`+5.812e-3`**).
5. **Naive `Either-unitary` lower bound via $f''(0)$ on $U_X(\theta_A)$:** Controls only $|\sum_k a_k|^2$ rather than $\sum_k |a_k|^2$; the antisymmetric state $|01\rangle - |10\rangle$ already gives exact $\varepsilon = 0$ on pure $A$ via `ABA`.

---

<a id="6-open-problems-and-verification"></a>
## 6. Open Problems, Literature Context, and Verification Reference

### 6.1 Sharp Open Problems (`OPEN`)

1. **Corner exponent $\beta \in [0, 2]$ on $\mathcal R(\lambda, \lambda)^2$:** By Corollary 3.1, *either* a corner protocol with $\delta_{\mathrm{cor}}(m, \lambda) = O(\lambda^2 / m^\beta)$ ($\beta > 0$) breaks $Q_\varepsilon(\mathcal S_2|_{\mathbb D^2}) = O(\varepsilon^{-1/2})$ to $\tilde O(\varepsilon^{-1/(2+\beta)})$ ($\beta = 1 \to \tilde O(\varepsilon^{-1/3})$, $\beta = 2 \to \tilde O(\varepsilon^{-1/4})$), *or* a lower bound $\delta_{\mathrm{cor}}(m, 1/m) = \Omega(1/m^2)$ proves $Q_\varepsilon(\mathcal S_2) = \Theta(\varepsilon^{-1/2})$ (overcoming the `ASB-18` Taylor-dilution barrier).
2. **Lift $O(\varepsilon^{-1/3})$ from $\mathcal B_{\mathrm{EU}}$ to full $(\mathrm{U}(d) \times \mathrm{CPTP}_d) \cup (\mathrm{CPTP}_d \times \mathrm{U}(d))$:** The non-unital Kraus identity (11) and polar-unitary lemma of Theorem 3(1) are already proved for all $d \ge 2$; what remains is an adaptive-stopping non-Abelian $\mathrm{SU}(d)$ estimator achieving $e_B = O(q^{-2} + \gamma^2)$ on noisy non-unital $B$.
3. **Analytic proof of full-$\mathcal S_2$ hybrid $\alpha C_{u3}^{\Phi^+} + (1 - \alpha)\bar{\mathcal Q}_N$** explaining the empirical `-14.3%` to `-4.5%` Watrous SDP gains in §5.7 for $q = 3..7$.
4. **Higher-order / warm-started $q = 7$ SDP** (`BABABAB` vs. `BBBBBAB`) and SOS / interval-arithmetic certification of continuous `adv_cont` over $\mathbb D^2$ (storing dual variables $(Y_t, Z_s)$ alongside primal $W$ in future offline certificates).

### 6.2 Literature Context

- **Trigonometric interpolation and phase estimation:** Theorem 1 applies the classical discrete M. Riesz interpolation formula (1914) on $\mathbb T^2$ to the 1-Pauli causal witness framework of [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md) (`ASB-38`). Lemma 3.1 (`KLY_adapt`) adapts Heisenberg-limited robust phase estimation (Kimmel, Low & Yoder, PRA 2015, [arXiv:1502.02677](https://arxiv.org/abs/1502.02677)) with adaptive early stopping and exact shift-and-flip symmetrization to handle arbitrary unknown dephasing noise $\eta \in [0, 1]$ without logarithmic overhead.
- **Channel simulation and one-branch PBT:** Theorem 4 builds on the qubit Ruskai–Szarek–Werner normal form (Linear Algebra Appl. 2002), the exact 3-query unitary-switch circuit $C_{u3}^{\Phi^+}$ of [07-sharpened-upper-bounds-schur-and-wh.md](07-sharpened-upper-bounds-schur-and-wh.md) (§3.2), and one-branch deterministic PBT of [11-one-pauli-qubit-sdp-and-one-branch-pbt.md](11-one-pauli-qubit-sdp-and-one-branch-pbt.md) (`ASB-41`).

### 6.3 Verification Reference

All symbolic $\mathbb Q[i]$ identities, discrete Riesz interpolation weights, 60-digit Table §2.2 entries, witness nullspace bases ($N_1..N_8$), exact 4D binomial sums for Theorem 2, $\mathcal C_{\mathrm{coh}}$ Schur / Pauli / non-unital Kraus / polar-unitary checks, `KLY_adapt` and $O(\varepsilon^{-1/3})$ boundary checks, $\mathrm{U}(1) \times \mathrm{U}(1)$ covariance, 60-digit Theorem 4 envelope optimality and adversarial Watrous SDPs, unreduced full-complex `512×512` / `1024×1024` SDP certificate checks, and continuous-$\mathbb D^2$ search checks for **ASB-58** through **ASB-61** are consolidated in [`checks/verify_milestone3.py`](../checks/verify_milestone3.py) (with summary artifact [`evidence/validation_milestone3.json`](../evidence/validation_milestone3.json)).
