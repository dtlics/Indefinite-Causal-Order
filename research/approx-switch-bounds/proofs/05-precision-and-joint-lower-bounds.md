# Precision ($1/\varepsilon$) and Joint $(d, 1/\varepsilon)$ Lower Bounds for Universal Quantum-Switch Simulation

> **Status:** Exploratory, self-contained analytical proofs (covering **ASB-14**, **ASB-15**, **ASB-16**, **ASB-17**, and **ASB-18** in [RESULTS.md](../RESULTS.md)), audited against primary preprints and accompanied by exact zero-residual rational ($\mathbb Q$) dual certificates in [`evidence/thm1_unital_rational_cert.json`](../evidence/thm1_unital_rational_cert.json), checked by [`checks/verify_rational_certs.py`](../checks/verify_rational_certs.py). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.**

---

## Contents

1. [Summary, Conventions, and $(d, \varepsilon)$ Phase Diagram](#1-summary-conventions-and-phase-diagram)
2. [Multilinear Identity-Mixture Polarization and the Naive Markov Bottleneck](#2-multilinear-polarization)
3. [Precision Lower Bound via Markov-Free Positivity and Exact $\mathbb Q$ Certificate (`ASB-14`)](#3-precision-lower-bound)
4. [Identical-Channel Self-Switch Impossibility and $\Omega(\varepsilon^{-1/4})$ Bound (`ASB-15`)](#4-self-switch-lower-bound)
5. [High-Dimensional Haar Anti-Switch Bound via Nonnegative Bernstein (`ASB-16`)](#5-haar-anti-switch-bound)
6. [Upgraded Multiplicative Joint Bound: $MN = \Omega(d/\sqrt{\varepsilon})$ for All $\varepsilon \le d^{-2}$ (`ASB-17`)](#6-multiplicative-joint-bound)
7. [Exact Dilution Barriers (Single-Pair, $K$-Port pPBT, and Constant-Order $(a,b)$)](#7-exact-dilution-barriers)
8. [Breaking the $(1,1)$ Ceiling for Two-Sided Adaptive $\mathrm{QC\text{-}CC}(1, N)$ (`ASB-18`)](#8-breaking-1-1-ceiling)

---

<a id="1-summary-conventions-and-phase-diagram"></a>
## 1. Summary, Conventions, and $(d, \varepsilon)$ Phase Diagram

### 1.1 Model and Notation

For integer dimension $d \ge 2$, let $\mathrm{CPTP}_d$ denote the set of completely positive, trace-preserving maps $\mathcal L(\mathbb C^d) \to \mathcal L(\mathbb C^d)$. The two-channel **quantum switch** $\mathcal S_d[A, B]$ acts on a control qubit $C \cong \mathbb C^2$ and a target qudit $T \cong \mathbb C^d$ (with input wires $P_C, P_T$ and output wires $F_C, F_T$); for Kraus decompositions $A(\rho) = \sum_\alpha A_\alpha \rho A_\alpha^\dagger$ and $B(\rho) = \sum_\beta B_\beta \rho B_\beta^\dagger$, $\mathcal S_d[A, B]$ has Kraus operators

$$W_{\alpha\beta} \;=\; |0\rangle\langle 0|_C \otimes B_\beta A_\alpha \;+\; |1\rangle\langle 1|_C \otimes A_\alpha B_\beta$$

(independent of the choice of Kraus representations). We write $\mathcal S_+[A, B](\rho_T) := \mathcal S_d[A, B](|+\rangle\langle +|_C \otimes \rho_T)$ for the fixed-$|+\rangle$-control switch.

A simulator $Q \in \mathrm{QC\text{-}CC}$ is an ordinary adaptive forward-query quantum circuit with classically controlled causal order (finite-dimensional private quantum memory, arbitrary uncharged known gates and finite-outcome quantum instruments, classical feed-forward). We write:
- $\mathrm{QC\text{-}CC}(M, N)$ for strategies making at most $M$ calls to $A$ and at most $N$ calls to $B$ on every run;
- $Q_\varepsilon(\mathcal S_d)$ for the minimum worst-case total query budget $q$ (allowing outcome-dependent splits $m_h + n_h \le q$; padding every leaf with discarded dummy calls embeds any such circuit into $\mathrm{QC\text{-}CC}(q, q)$) achieving half diamond distance $\frac{1}{2}\|Q[A, B] - \mathcal S_d[A, B]\|_\diamond \le \varepsilon$ for all $(A, B) \in \mathrm{CPTP}_d^2$;
- $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$ for half trace distance, and $|\Phi_d^+\rangle := d^{-1/2}\sum_{a=0}^{d-1}|a, a\rangle$;
- **Vectorization & Choi matrices:** $|W\rangle\rangle := \sum_{a,b=0}^{d-1} W_{ba}|a\rangle|b\rangle$ (so $\||U\rangle\rangle\| = \sqrt{d}$ for unitary $U$), normalized unit vector $|W\rangle := d^{-1/2}|W\rangle\rangle$, normalized Choi state $J_{\mathrm{state}}(\Phi) := (\mathrm{id}_d \otimes \Phi)(|\Phi_d^+\rangle\langle\Phi_d^+|)$, and unnormalized Choi matrix $J_\Phi := d\,J_{\mathrm{state}}(\Phi)$ (in Sections 3–4, wire order places input/reference first and output last, so $(|W\rangle\rangle)_{p, t} = W_{t, p}$ and $J_{\mathrm{Ad}_U} = |U\rangle\rangle\langle\langle U|$).

### 1.2 Overview of Results

| ID | Theorem / Prop. | Regime / Model | Bound on $(M, N)$ | Single-slot ($M=1$) on $N$ | Total budget $q$ | Hard channel family |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| **ASB-14** | [Theorem 1](#3-precision-lower-bound) | All $d \ge 2$, $\varepsilon \in (0, 1/2)$ | $MN \ge (0.02634 - o(1))\,\varepsilon^{-1/2}$ *(all $\varepsilon < 1/2$: $0.00947\,\varepsilon^{-1/2}$)* | **$N \ge (0.04312 - o(1))\,\varepsilon^{-1/2}$** *(tight in $\varepsilon$!)* | $q_{\mathrm{fix}} \ge 0.3246\,\varepsilon^{-1/4}$; $q_{\mathrm{var}} \ge 0.1623\,\varepsilon^{-1/4}$ | 2-unitary $\mathrm{Cl}_1$ mixtures ($d=2$; pure $A$ for $M=1$); 4-unitary pinched ($d>2$; 2-unitary $A$ for $M=1$) |
| **ASB-15** | [Theorem 2](#4-self-switch-lower-bound) | Self-switch $\mathcal S_+[A, A]$, all $d \ge 2$ | — | — | Exact impossible; **$q \ge (0.2160 - o(1))\,\varepsilon^{-1/4}$** *(all $\varepsilon < 1/2$: $0.1366\,\varepsilon^{-1/4}$)* | 3-unitary $\mathrm{Cl}_1$ mixtures ($d=2$); 6-unitary pinched ($d>2$) |
| **ASB-16** | [Theorem 3](#5-haar-anti-switch-bound) | $d \ge 4$, $\varepsilon \in (0, 1/2)$ | **$MN \ge \big(987.3/d^2 + 5329.2\,\varepsilon\big)^{-1}$** $= \Omega(\min(d^2, 1/\varepsilon))$ | $N = \Omega(\min(d^2, 1/\varepsilon))$ | $q = \Omega(\min(d, \varepsilon^{-1/2}))$ | 2-unitary Haar mixtures $(1-x)\mathrm{id}_d + x\mathrm{Ad}_U$ |
| **ASB-17** | [Theorem 4](#6-multiplicative-joint-bound) | All $d \ge 2$, **all $\varepsilon \in (0, d^{-2}]$** | **$MN \ge c\, d/\sqrt{\varepsilon}$** *(CS–Bernstein + $Z(\mathrm{SU}(d))$ Schur!)* | **$N = \Omega(d/\sqrt{\varepsilon})$** *(saturates $(1,1)$ ceiling!)* | $q = \Omega(\sqrt{d}\,\varepsilon^{-1/4})$ | 2-unitary mixtures ($d=2$, even $d \ge 16$, odd $d \ge 17$); 4-unitary ($3 \le d \le 15$) |
| **Barriers** | [Props. 7.1–7.2, Thms. 5–6](#7-exact-dilution-barriers) | Diluted switches $T_{\lambda,\mu}, R_{\lambda,\mu}, R_{1,\mu}^{(1,K)}$ | $\delta_{\mathrm{full}}(1,\mu) = \Theta(d^2\mu^2)$; $d=2$: $\delta_+, \delta_{\mathrm{full}} = \Theta(\lambda^2\mu^2)$ | $K$-port pPBT: $\le \frac{y^2(d^2-1)}{4K(1-\gamma)^{3/2}}$ | Constant $(a,b)$ dilution cannot beat $\varepsilon^{-1/4}$ at $d=2$ | Explicit primal combs on all $\mathrm{CPTP}_d^2$ |
| **ASB-18** | [Theorem 7](#8-breaking-1-1-ceiling) | Two-sided $\mathrm{QC\text{-}CC}(1, N)$, $d \ge d_0$ | $M = 1$ | **$N \ge c_*\min\!\big(\frac{1}{\varepsilon},\, d^{10/7}\varepsilon^{-3/7}\big)$** on $[C_1(\ln d)^7 d^{-6},\, c_2(\ln d)^{-1} d^{-2}]$ | Peaking at $\varepsilon = d^{-5/2}$: **$\Omega(d^{5/2})$ vs $d^{9/4}$** | $r = \lfloor c_0 d^2\rfloor$ Haar-orbit 4-phase mixtures + Haar unitary $A$ |

### 1.3 Combined $(d, \varepsilon)$ Phase Diagrams

**General adaptive total budget $Q_\varepsilon(\mathcal S_d)$ (combining `ASB-14`, `ASB-16`, `ASB-17`):**
- At fixed $d = 2$ as $\varepsilon \to 0$: **$0.1623\,\varepsilon^{-1/4} \le Q_\varepsilon(\mathcal S_2) \le (\pi + o(1))\,\varepsilon^{-1/2}$** (variable split; $0.3246\,\varepsilon^{-1/4}$ for fixed $M + N = q$). For single-slot $M = 1$ at $d = 2$, the exponent is **exact**: $0.04312\,\varepsilon^{-1/2} \le N^*(\mathcal S_2, \varepsilon) \le (\pi + o(1))\,\varepsilon^{-1/2}$ (ratio $72.9\times$).
- For $d \ge 4$ and $\varepsilon \in [d^{-2}, c_0]$: **$Q_\varepsilon(\mathcal S_d) = \Omega(\varepsilon^{-1/2})$** via 2-unitary mixtures ([Theorem 3](#5-haar-anti-switch-bound)), hitting **$\Omega(d)$** at $\varepsilon = d^{-2}$. (For fixed $\varepsilon \in (0, 1/2)$, [01-sqrt-d-lower-bound.md](01-sqrt-d-lower-bound.md) gives $\Omega((1-2\varepsilon)\sqrt{d})$ on non-unitary `SAME`/`DIFF`.)
- For all $d \ge 2$ and $\varepsilon \in (0, d^{-2}]$: **$Q_\varepsilon(\mathcal S_d) = \Omega(\sqrt{d}\,\varepsilon^{-1/4})$** ([Theorem 4](#6-multiplicative-joint-bound)), stitching seamlessly to $\Omega(d)$ at $\varepsilon = d^{-2}$.

**Two-sided adaptive single-slot budget $N$ in $\mathrm{QC\text{-}CC}(1, N)$** (writing $\varepsilon = d^{-a}$ and $N = \Theta(d^n)$ for large $d$; combining `ASB-17` and `ASB-18` against the one-sided dPBT upper bound `ASB-06` in [02-optimized-pbt-upper-bound.md](02-optimized-pbt-upper-bound.md)):

| Regime $a = -\log_d \varepsilon$ | $(1,1)$ dilution ceiling (`ASB-17`) | Multi-slot lower bound (`ASB-18`) | Gain over $(1,1)$ ceiling | Known UB (`ASB-06`) | Remaining gap |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $a = 2.00$ ($\varepsilon = d^{-2}$) | $d^{2.000}$ | $d^{2.000}$ | $+0$ | $d^{3.000}$ | $d^{1.000}$ |
| $a = 2.25$ | $d^{2.125}$ | **$d^{2.250}$** ($1/\varepsilon$) | **$+d^{0.125}$** | $d^{3.125}$ | $d^{0.875}$ |
| **$a = 2.50$ (peak gain)** | $d^{2.250}$ | **$d^{2.500}$** ($1/\varepsilon = d^{10/7}\varepsilon^{-3/7}$) | **$+d^{0.250}$** | $d^{3.250}$ | $d^{0.750}$ |
| $a = 3.00$ ($\varepsilon = d^{-3}$) | $d^{2.500}$ | **$d^{19/7} \approx d^{2.714}$** | **$+d^{0.214}$** | $d^{3.500}$ | $d^{0.786}$ |
| $a = 4.00$ ($\varepsilon = d^{-4}$) | $d^{3.000}$ | **$d^{22/7} \approx d^{3.143}$** | **$+d^{0.143}$** | $d^{4.000}$ | $d^{0.857}$ |
| $a = 5.00$ ($\varepsilon = d^{-5}$) | $d^{3.500}$ | **$d^{25/7} \approx d^{3.571}$** | **$+d^{0.071}$** | $d^{4.500}$ | $d^{0.929}$ |
| $a \ge 6.00$ ($\varepsilon \le d^{-6}$) | $d^{1 + a/2}$ ($d/\sqrt{\varepsilon}$) | $d^{1 + a/2}$ ($d/\sqrt{\varepsilon}$) | $+0$ | $d^{2 + a/2}$ | $d^{1.000}$ |

---

<a id="2-multilinear-polarization"></a>
## 2. Multilinear Identity-Mixture Polarization and the Naive Markov Bottleneck

Exact finite-query impossibility of $\mathcal S_d$ at $d \ge 2$ (Li [arXiv:2611.16229](https://arxiv.org/abs/2611.16229) §3; Cheng [arXiv:2611.10615](https://arxiv.org/abs/2611.10615) §S2) rests on multilinear dilution around $\mathrm{id}_d$.

### 2.1 Leaf Padding and Exact Bernstein Expansion

Let $Q \in \mathrm{QC\text{-}CC}(M, N)$ with $M, N \ge 1$. At every leaf of the adaptive query tree making $m < M$ calls to $A$ and $n < N$ calls to $B$, append $M - m$ unused calls to $A$ and $N - n$ unused calls to $B$ (feeding $|0\rangle$ and tracing out the outputs). Because $A, B$ are trace-preserving, the induced supermap $Q[A, B]$ is unchanged.

For $(x, y) \in [0, 1]^2$, feed the identity mixtures

$$A_x \;:=\; (1 - x)\,\mathrm{id}_d + x A, \qquad B_y \;:=\; (1 - y)\,\mathrm{id}_d + y B.$$

Pre-sample independent hidden classical coins $\mathbf c = (c_1, \dots, c_M) \sim \mathrm{Bern}(x)^M$ and $\mathbf c' = (c'_1, \dots, c'_N) \sim \mathrm{Bern}(y)^N$. Whenever the padded tree executes its $i$-th call to box $A$ (on any adaptive branch), route that call to $A$ if $c_i = 1$ and to $\mathrm{id}_d$ if $c_i = 0$ (similarly $c'_j$ for the $j$-th call to $B$). Every root-to-leaf path reads each coin exactly once. By backward induction from leaves to root (at a classical instrument node expectation over unread coins passes linearly inside the sum over outcomes; at the $i$-th $A$-query node $c_i$ is independent of all past history and unread coins, so $\mathbb E_{c_i}[A^{(c_i)}] = A_x$ factors cleanly),

$$Q[A_x, B_y] \;=\; \sum_{a=0}^M \sum_{b=0}^N B_{M,a}(x)\, B_{N,b}(y)\, \bar Q_{a,b}[A, B], \qquad B_{m,a}(x) \;:=\; \binom{m}{a} x^a (1 - x)^{m - a},$$

where $\bar Q_{a,b} := \binom{M}{a}^{-1}\binom{N}{b}^{-1}\sum_{|\mathbf c|=a,\,|\mathbf c'|=b} Q_{\mathbf c, \mathbf c'}$ is a convex combination of valid $(a, b)$-call ordinary adaptive strategies, hence $\bar Q_{a,b} \in \mathrm{QC\text{-}CC}(a, b)$. In particular, $\bar Q_{1,1} \in \mathrm{QC\text{-}CC}(1, 1)$.

Define the **diluted quantum switches** (fixed control $|+\rangle$ vs. full control input $P_C$):

$$T_{\lambda, \mu}[A, B] \;:=\; \mathcal S_+\big[(1-\lambda)\mathrm{id}_d + \lambda A,\; (1-\mu)\mathrm{id}_d + \mu B\big], \qquad R_{\lambda, \mu}[A, B] \;:=\; \mathcal S_d\big[(1-\lambda)\mathrm{id}_d + \lambda A,\; (1-\mu)\mathrm{id}_d + \mu B\big].$$

### 2.2 Exact Differential Identity and Markov Brothers' Bound

Let $R(x, y) := Q[A_x, B_y] - \mathcal S_+[A_x, B_y]$ (or with $\mathcal S_d$). On the Bernstein basis, the differential operator $(1 + \frac{1}{m}\partial_x)\big|_{x=0}$ maps $B_{m,a}(x) \mapsto \delta_{a,1}$, whereas on the affine basis $\{1-x, x\}$ it evaluates at $x = 1/m$. Hence

$$\bar Q_{1,1}[A, B] - T_{1/M, 1/N}[A, B] \;=\; \left(1 + \frac{1}{M}\partial_x\right)\!\left(1 + \frac{1}{N}\partial_y\right) R(0, 0) \;=\; R(0,0) + \frac{1}{M}\partial_x R(0,0) + \frac{1}{N}\partial_y R(0,0) + \frac{1}{MN}\partial_x\partial_y R(0,0). \tag{1}$$

For any real polynomial $p(x)$ of degree $\le m$ with $\sup_{x \in [0,1]}|p(x)| \le \eta$, substituting $t = 2x - 1 \in [-1,1]$ in the Markov brothers' inequality ($\|q'\|_{[-1,1]} \le m^2\|q\|_{[-1,1]}$) yields $|p'(0)| \le 2m^2\eta$. Applying this sequentially in $x$ and then in $y$ to any real bidegree-$(M, N)$ polynomial $r(x, y)$ satisfying $|r(x, y)| \le \eta$ on $[0, 1]^2$ gives

$$\left|\left(1 + \frac{1}{M}\partial_x\right)\!\left(1 + \frac{1}{N}\partial_y\right) r(0, 0)\right| \;\le\; \big(1 + 2M + 2N + 4MN\big)\,\eta \;=\; (2M + 1)(2N + 1)\,\eta \;\le\; 9 M N\,\eta. \tag{2}$$

When $M = 1$, fix $x = 1$ (no $x$-mixing): $\bar Q_{1,1} - T_{1, 1/N} = (1 + \frac{1}{N}\partial_y) R(1, 0)$, improving $(2M+1)(2N+1)$ to $(2N + 1) \le 3N$.

*(Why naive substitution stops at $\Omega(\varepsilon^{-1/6})$:)* Let $\delta_+(\lambda, \mu) := \inf_{C \in \mathrm{QC\text{-}CC}(1,1)} \sup_{A, B \in \mathrm{CPTP}_2} \frac{1}{2}\|C[A, B] - T_{\lambda,\mu}[A, B]\|_\diamond$. As shown in §3 and §7, $\delta_+(\lambda, \mu) = \Theta(\lambda^2\mu^2)$. Plugging $\delta_+(1/M, 1/N) \le (2M+1)(2N+1)\varepsilon$ from (2) directly yields $(MN)^{-2} \le O(MN\varepsilon) \implies MN \ge \Omega(\varepsilon^{-1/3})$ and $q \ge \Omega(\varepsilon^{-1/6})$. The next section eliminates the $MN$ factor inside the leakage square root by exploiting positivity.

---

<a id="3-precision-lower-bound"></a>
## 3. Precision Lower Bound via Markov-Free Positivity and Exact $\mathbb Q$ Certificate (`ASB-14`)

**Theorem 1 (`ASB-14`: Universal Precision Lower Bound for All $d \ge 2$).**
*Fix $d \ge 2$ and $\varepsilon \in (0, 1/2)$. Let $Q \in \mathrm{QC\text{-}CC}(M, N)$ be any adaptive simulator satisfying either:*
- *(a) **Diamond / embedded-qubit probe (zero $d$-loss):** $\frac{1}{2}\|Q[A, B] - \mathcal S_+[A, B]\|_\diamond \le \varepsilon$ (or merely $\mathrm{TD}\big((Q[A, B] - \mathcal S_+[A, B])\otimes \mathrm{id}_2(|\Phi_2^+\rangle\langle\Phi_2^+|)\big) \le \varepsilon$ on an embedded 2D subspace $\mathbb C^2 \hookrightarrow \mathbb C^d$) for all $(A, B)$ in the lifted 2-unitary Clifford family below — specifically, for $d = 2$, $A_x = (1-x)\mathrm{id}_2 + x\mathrm{Ad}_U$, $B_y = (1-y)\mathrm{id}_2 + y\mathrm{Ad}_V$ ($x, y \in [0,1]$, $U, V \in \mathrm{Cl}_1$, the 24-element projective single-qubit Clifford group; pure unitary $A = \mathrm{Ad}_U$ when $M = 1$), and for $d > 2$, their pinched 4-unitary mixtures (2-unitary mixture for $A$ when $M = 1$); or*
- *(b) **Full maximally entangled probe $|\Phi_d^+\rangle$ (general CPTP):** $\mathrm{TD}\big(J_{\mathrm{state}}(Q[A, B]),\, J_{\mathrm{state}}(\mathcal S_+[A, B])\big) \le \varepsilon$ for all $A, B \in \mathrm{CPTP}_d$ (replace $\varepsilon$ below by $\tilde\varepsilon := \varepsilon$ for even $d$, and $\tilde\varepsilon := \frac{d}{d-1}\varepsilon \le \frac{3}{2}\varepsilon$ for odd $d \ge 3$, valid for $\tilde\varepsilon < 1/2$).*

*Then $M, N \ge 1$, and writing $\varepsilon$ for the effective qubit error ($\varepsilon$ under (a), $\tilde\varepsilon$ under (b)),*

$$\frac{1}{2 M N} \;\le\; 18.5729\,\sqrt{\varepsilon} \;+\; 47.8914\,\varepsilon \;+\; 3.8211\,(2M + 1)(2N + 1)\,\varepsilon. \tag{3}$$

*When $M = 1$ (with no $x$-dilution; $A = \mathrm{Ad}_U$ purely unitary for $d = 2$, or a 2-unitary pinched mixture for $d > 2$),*

$$\frac{1}{2 N} \;\le\; 11.2650\,\sqrt{\varepsilon} \;+\; 17.6183\,\varepsilon \;+\; 3.8211\,(2N + 1)\,\varepsilon. \tag{4}$$

*All underlying algebraic identities hold with **exact zero residual over $\mathbb Q$** via [`evidence/thm1_unital_rational_cert.json`](../evidence/thm1_unital_rational_cert.json) (26.2 KB, `nnz = (110, 110, 536)`), yielding the certified lower bounds in Table 3.1 — in particular, as $\varepsilon \to 0$:*
1. **$M \cdot N \ge (0.02634 - o(1))\,\varepsilon^{-1/2}$** *(exact root factor `0.02634969`)*;
2. **Fixed split $M + N = q$:** **$q \ge 2\sqrt{MN} \ge (0.3246 - o(1))\,\varepsilon^{-1/4}$** *(`0.32465178`)*;
3. **Variable adaptive split ($m_h + n_h \le q$, padded to $M = N = q$):** **$q \ge (0.1623 - o(1))\,\varepsilon^{-1/4}$** *(`0.16232589`)*;
4. **Single-slot $M = 1$ (sharp exponent!):** **$N \ge (0.04312 - o(1))\,\varepsilon^{-1/2}$** *(`0.04312375`)*.

| Regime (`thm1_unital_rational_cert.json`, exact zero residual) | $MN \cdot \sqrt{\varepsilon} \ge$ | $q_{\mathrm{fix}} \cdot \varepsilon^{1/4} \ge$ | $q_{\mathrm{var}} \cdot \varepsilon^{1/4} \ge$ | $M=1:\; N \cdot \sqrt{\varepsilon} \ge$ | Self-switch ([Thm. 2](#4-self-switch-lower-bound)): $q \cdot \varepsilon^{1/4} \ge$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Asymptotic $\varepsilon \to 0$** (`4 / 2 / 16 C_sp`) | **`0.02634`** *(0.02634969)* | **`0.3246`** *(0.32465178)* | **`0.1623`** *(0.16232589)* | **`0.04312`** *(0.04312375)* | **`0.2160`** *(0.21603680; $q^2$: `0.04667`)* |
| **Asymptotic w/ `9 / 3 C_sp`** | `0.02569` *(0.02569826)* | `0.3206` | `0.1603` | `0.04254` *(0.04254354)* | `0.2160` |
| **All $\varepsilon \in (0, 10^{-6}]$** | `0.02563` *(0.02563790)* | `0.3202` | `0.1601` | `0.04248` *(0.04248239)* | `0.2158` *(0.21582400)* |
| **All $\varepsilon \in (0, 10^{-4}]$** | `0.02510` *(0.02510654)* | `0.3169` | `0.1584` | `0.04193` *(0.04193954)* | `0.2139` *(0.21393243)* |
| **All $\varepsilon \in (0, 10^{-2}]$** | `0.02076` *(0.02076746)* | `0.2882` | `0.1441` | `0.03716` *(0.03716683)* | `0.1971` *(0.19711429)* |
| **All $\varepsilon \in (0, 1/4]$** | `0.01164` *(0.01164982)* | `0.2158` | `0.1079` | `0.02456` *(0.02456317)* | `0.1509` *(0.15090875)* |
| **All $\varepsilon \in (0, 1/2)$** | **`0.00947`** *(0.00947634)* | **`0.1946`** *(0.1946929)* | **`0.0973`** *(0.0973464)* | **`0.02086`** *(0.02086624)* | **`0.1366`** *(0.13661740)* |

*Table 3.1: Strictly safe (rounded down) lower-bound constants certified over $\mathbb Q$ (using exact rational $e \le 2718281828459046 / 10^{15}$ and rational square-root/quadratic checks). For $d > 2$ under hypothesis (b) with odd $d$, multiply the $\varepsilon$ column thresholds by $(d-1)/d$ and the lower-bound constants by $\sqrt{(d-1)/d} \ge \sqrt{2/3}$ (or $((d-1)/d)^{1/4}$ for $q$).*

### Proof

Assume first $d = 2$. If $M = 0$, then $Q[\mathrm{id}_2, \mathrm{id}_2] = Q[\mathrm{Ad}_X, \mathrm{id}_2]$, whereas $\mathcal S_+[\mathrm{id}_2, \mathrm{id}_2]$ and $\mathcal S_+[\mathrm{Ad}_X, \mathrm{id}_2]$ map $|\Phi_2^+\rangle$ to orthogonal states $|+\rangle|\Phi_2^+\rangle \perp |+\rangle|X\rangle$, forcing $1 \le 2\varepsilon$, contradicting $\varepsilon < 1/2$. Symmetrically $N \ge 1$.

**Step 1 (Markov-free leakage bound via positivity).**
Fix any $U, V \in \mathrm{U}(2)$ and let $H(U, V) \subset \mathbb C^8$ be the span of the four vectorized Kraus operators (Li [arXiv:2611.16229](https://arxiv.org/abs/2611.16229), Eq. (8)):

$$|+\rangle_C \otimes |I\rangle\rangle, \quad |+\rangle_C \otimes |U\rangle\rangle, \quad |+\rangle_C \otimes |V\rangle\rangle, \quad \frac{1}{\sqrt{2}}\big(|0\rangle_C \otimes |VU\rangle\rangle + |1\rangle_C \otimes |UV\rangle\rangle\big).$$

Let $\Pi_{U,V}^\perp$ be the orthogonal projector onto $H(U, V)^\perp$ ($0 \preceq \Pi_{U,V}^\perp \preceq I_8$). For every $(x, y) \in [0, 1]^2$, $\sigma_S(x, y) := J_{\mathrm{state}}(\mathcal S_+[A_x, B_y])$ is a convex combination of rank-1 projectors inside $H(U, V)$, so $\operatorname{Tr}[\Pi_{U,V}^\perp \sigma_S(x, y)] = 0$. Therefore, setting $\sigma_Q(x, y) := J_{\mathrm{state}}(Q[A_x, B_y])$,

$$\operatorname{Tr}\!\big[\Pi_{U,V}^\perp \sigma_Q(x, y)\big] \;=\; \operatorname{Tr}\!\big[\Pi_{U,V}^\perp(\sigma_Q(x, y) - \sigma_S(x, y))\big] \;\le\; \mathrm{TD}\!\big(\sigma_Q(x, y), \sigma_S(x, y)\big) \;\le\; \varepsilon.$$

Since every Bernstein component $\sigma_{a,b} := J_{\mathrm{state}}(\bar Q_{a,b}[\mathrm{Ad}_U, \mathrm{Ad}_V]) \succeq 0$ is PSD, dropping all $(a, b) \ne (1, 1)$ gives

$$B_{M,1}(x)\, B_{N,1}(y)\, \operatorname{Tr}\!\big[\Pi_{U,V}^\perp \sigma_{1,1}\big] \;\le\; \varepsilon \qquad \forall\,(x, y) \in [0, 1]^2.$$

Evaluate at $(x, y) = (1/M, 1/N)$. For every integer $m \ge 1$ (with $0^0 := 1$), $B_{m,1}(1/m) = (1 - 1/m)^{m-1} > e^{-1}$ (equals $1$ for $m = 1$; for $m \ge 2$, $(m-1)\ln(1 + \frac{1}{m-1}) < 1$). Since the unnormalized Choi matrix is $J_{\bar Q_{1,1}[\mathrm{Ad}_U, \mathrm{Ad}_V]} = 2\,\sigma_{1,1}$,

$$\operatorname{Tr}\!\big[\Pi_{U,V}^\perp J_{\bar Q_{1,1}[\mathrm{Ad}_U, \mathrm{Ad}_V]}\big] \;\le\; 2 e^2\,\varepsilon \qquad \forall\,U, V \in \mathrm{U}(2). \tag{5}$$

When $M = 1$, take $x = 1$ ($B_{1,1}(1) = 1$, no $x$-dilution), sharpening $2e^2\varepsilon$ to $2e\varepsilon$.

**Step 2 (Exact rational $\mathbb Q[i]$ + pivoted `LDL^T` proof of $\gamma_0 = 7/108$).**
Represent $\bar Q_{1,1} \in \mathrm{QC\text{-}CC}(1, 1)$ by its unnormalized complex Hermitian PSD sub-comb Choi matrices $C = C_{A\prec B} + C_{B\prec A} \in \mathrm{Pos}(\mathbb C^{128})$ on wires $(P, A_I, A_O, B_I, B_O, C_{\mathrm{out}}, T_{\mathrm{out}}) \cong (\mathbb C^2)^{\otimes 7}$ (Li Lemma 5), where:
- $C_{A\prec B} \in \ker(\mathcal K_{AB})$ satisfies the $32^2 + 8^2 = 1088$ homogeneous causal partial-trace equations $\operatorname{Tr}_{C_{\mathrm{out}} T_{\mathrm{out}}}(C_{A\prec B}) = \frac{1}{2} I_{B_O} \otimes \operatorname{Tr}_{B_O C_{\mathrm{out}} T_{\mathrm{out}}}(C_{A\prec B})$ and $\operatorname{Tr}_{B_I B_O C_{\mathrm{out}} T_{\mathrm{out}}}(C_{A\prec B}) = \frac{1}{2} I_{A_O} \otimes \operatorname{Tr}_{A_O B_I B_O C_{\mathrm{out}} T_{\mathrm{out}}}(C_{A\prec B})$;
- $C_{B\prec A} \in \ker(\mathcal K_{BA})$ satisfies the swapped $B \prec A$ equations;
- their preprocessing marginals on $P$ satisfy $M_A + M_B = I_2$ (**not** restricted to be scalar or real!), giving $\operatorname{Tr}[C] = 4\operatorname{Tr}[M_A + M_B] = 8$.

With the link operator $(L(U, V) v)_{p, c, t} = \sum_{a_i, a_o, b_i, b_o} U_{a_o, a_i} V_{b_o, b_i} v_{p, a_i, a_o, b_i, b_o, c, t}$ ($L(U, V) : \mathbb C^{128} \to \mathbb C^8$), $L(U, V) C L(U, V)^\dagger = 2\,\sigma_{1,1}$. Average over the $24^2 = 576$ ordered pairs of projective single-qubit Cliffords $\mathrm{Cl}_1 / \mathrm{U}(1)$:

$$\Omega_{\mathrm{Cl}} \;:=\; \frac{1}{576} \sum_{U, V \in \mathrm{Cl}_1} L(U, V)^\dagger\, \Pi_{U,V}^\perp\, L(U, V) \;\succeq\; 0.$$

Let $E \in \{0, 1\}^{128 \times 25}$ be Li's rank-25 support matrix spanning $V = \operatorname{ran}(E) \subset \mathbb C^{128}$, $P_V := E(E^\top E)^{-1} E^\top$, and $P_\perp := I_{128} - P_V$. Representing every $U \in \mathrm{Cl}_1/\mathrm{U}(1)$ in exact Gaussian integers $M_U / \sqrt{s_U}$ ($M_U \in \mathbb Z[i]^{2\times 2}$, $s_U \in \{1, 2\}$), constructing every $\Pi_{U,V}^\perp$ by exact $\mathbb Q[i]$ Gram–Schmidt, and evaluating $13824\,\Omega_{\mathrm{Cl}} = 24 \sum_{U,V} (s_U s_V)^{-1} L(M_U, M_V)^\dagger \Pi_{U,V}^\perp L(M_U, M_V)$ with **zero floating-point operations** certifies:
1. $\operatorname{Im}(13824\,\Omega_{\mathrm{Cl}}) \equiv 0$, and $13824\,\Omega_{\mathrm{Cl}} \in \mathbb Z^{128\times 128}$ is an **exact symmetric integer matrix** (denominator LCM $= 1$).
2. $E^\top E$ (non-diagonal, with diagonal entries `[4]*16 + [8]*8 + [16]`) yields via exact Gauss–Jordan inversion $P_V \in \frac{1}{192}\mathbb Z^{128\times 128}$ ($\operatorname{Tr} P_V = 25$), and $(13824\,\Omega_{\mathrm{Cl}}) E \equiv 0$ in $\mathbb Z^{128\times 25}$.
3. Exact pivoted rational $LDL^\top$ factorization of $13824\,\Omega_{\mathrm{Cl}}$ yields **103 strictly positive pivots, 0 negative pivots, and 25 zero pivots**, proving $\ker(\Omega_{\mathrm{Cl}}) = \operatorname{ran}(E) = V$ identically in characteristic zero.
4. Exact pivoted rational $LDL^\top$ factorization of $13824\,\Omega_{\mathrm{Cl}} - 896\,P_\perp$ yields **102 strictly positive pivots, 0 negative pivots, and 26 zero pivots** (with an explicit 24-sparse $\{\pm 1\}$ eigenvector $v_{\mathrm{int}}$ satisfying $(13824\,\Omega_{\mathrm{Cl}}) v_{\mathrm{int}} = 896\,v_{\mathrm{int}}$, while $13824\,\Omega_{\mathrm{Cl}} - 897\,P_\perp$ fails PSDness). Thus the smallest nonzero eigenvalue of $\Omega_{\mathrm{Cl}}$ is **exact multiplicity-1**:

$$\gamma_0 \;=\; \lambda_{26}(\Omega_{\mathrm{Cl}}) \;=\; \frac{896}{13824} \;=\; \frac{7}{108} \;\approx\; 0.06481481, \qquad \Omega_{\mathrm{Cl}} \;\succeq\; \frac{7}{108}\, P_\perp.$$

*(Over $4\times 10^7\times$ larger than the $1.488\times 10^{-9}$ gap of Li's 103-gate set, and even larger than the Haar-averaged gap $\approx 0.05688$.)* Replacing each $C_o$ by $\operatorname{Re}(C_o) = \frac{1}{2}(C_o + C_o^\top)$ preserves PSDness, all real homogeneous comb equations, $\operatorname{Tr}[C] = 8$, and inner products with every real symmetric operator. Combining with (5) gives

$$L \;:=\; \operatorname{Tr}[P_\perp C] \;=\; \operatorname{Tr}[P_\perp C_{A\prec B}] + \operatorname{Tr}[P_\perp C_{B\prec A}] \;\le\; \frac{1}{\gamma_0}\,\operatorname{Tr}[\Omega_{\mathrm{Cl}} C] \;\le\; \frac{2 e^2}{\gamma_0}\,\varepsilon \;\le\; 228.0052\,\varepsilon \tag{6}$$

(and $L \le \frac{2e}{\gamma_0}\varepsilon$ when $M = 1$).

**Step 3 (Exact zero-residual $\mathbb Q$ unital dual witness + Schur/Cauchy–Schwarz).**
Work in the unnormalized 7-qubit real symmetric even-$Y$ integer Pauli basis $\tilde P_a \in \{-1, 0, +1\}^{128\times 128}$ ($\dim = 8256$, avoiding $\sqrt{2}$ factors). In this basis, the comb annihilator ranges $\operatorname{im}\mathcal K_{AB}^*$, $\operatorname{im}\mathcal K_{BA}^*$, the full CPTP channel projector $\Lambda_A \Lambda_B$ ($\dim = 5444$), and the **unital** channel projector $\Lambda_A^{\mathrm{u}}\Lambda_B^{\mathrm{u}}$ ($\dim = 3216$, spanned by $J_{\mathrm{Ad}_U}^\top \otimes J_{\mathrm{Ad}_V}^\top$ over $U, V \in \mathrm{Cl}_1$) are all exact diagonal coordinate subspaces.

Let $U_{VV} : \mathrm{Sym}(128) \to \mathrm{Sym}(25)$ map $M \mapsto E^\top M E$. Over $\mathbb Q$:
- The full CPTP admissible intersection $U_{VV}(\operatorname{im}\mathcal K_{AB}^*) \cap U_{VV}(\operatorname{im}\mathcal K_{BA}^*) \cap U_{VV}(\operatorname{im}\Lambda_A\Lambda_B)$ has exact dimension **`199`**.
- The stricter unital admissible intersection $S_{\mathrm{int}} := U_{VV}(\operatorname{im}\mathcal K_{AB}^*) \cap U_{VV}(\operatorname{im}\mathcal K_{BA}^*) \cap U_{VV}(\operatorname{im}\Lambda_A^{\mathrm{u}}\Lambda_B^{\mathrm{u}})$ has exact dimension **`140`** (component ranks `U_AB = 238`, `U_BA = 238`, `U_Gu = 185`), separating $D_3 = e_{24} e_{24}^\top$ orthogonally from the bypass/single-slot blocks $D_0, D_1, D_2$ by `0.601841`.

Because $C_{II}, C_{AI}, C_{IB}$ are valid causal combs belonging to $\ker\mathcal K_{AB} \cap \ker\mathcal K_{BA}$, *every* functional in $S_{\mathrm{int}}$ automatically annihilates $C_{II}, C_{AI}, C_{IB}$. Solving the unique strictly nonsingular **1-constraint** minimum-norm KKT system ($\operatorname{Tr}[M_G C_{AB}] = 1/2$) and solving the exact pivot equations over $\mathbb Q$ produces the sparse rational symmetric triple $(M_{AB}, M_{BA}, M_G) \in \mathbb Q^{128\times 128}$ stored in [`evidence/thm1_unital_rational_cert.json`](../evidence/thm1_unital_rational_cert.json) (**26.2 KB**, Pauli-basis `nnz = (110, 110, 536)`, max denominator digits `(11, 11, 14)`), verified in exact `Fraction` arithmetic by [`checks/verify_rational_certs.py`](../checks/verify_rational_certs.py) with **literal `0` residual**:
- **Exact causal annihilation** (checked via direct operator-level partial-trace decompositions $M_{AB} = N_1 \otimes I_{C_{\mathrm{out}} T_{\mathrm{out}}} + N_2 \otimes I_{B_I B_O C_{\mathrm{out}} T_{\mathrm{out}}}$ with $\operatorname{Tr}_{B_O}(N_1) = 0$ and $\operatorname{Tr}_{A_O}(N_2) = 0$, and symmetrically for $M_{BA}$): $\operatorname{Tr}[M_{AB} C_{A\prec B}] = \operatorname{Tr}[M_{BA} C_{B\prec A}] = 0$ for **every** complex (including non-scalar-marginal!) sub-comb $C_{A\prec B}, C_{B\prec A}$.
- **Exact support agreement:** $E^\top(M_{AB} - M_G)E \equiv 0$ and $E^\top(M_{BA} - M_G)E \equiv 0$ in $\mathbb Q^{25\times 25}$, so $D_o := M_G - M_o$ satisfies $P_V D_o P_V \equiv 0$ ($o \in \{AB, BA\}$).
- **Exact target value:** $\operatorname{Tr}[M_G C_{II}] = \operatorname{Tr}[M_G C_{AI}] = \operatorname{Tr}[M_G C_{IB}] \equiv 0$ and $\operatorname{Tr}[M_G C_{AB}] = \operatorname{Tr}[M_G C_{BA}] \equiv 1/2$, hence $\operatorname{Tr}[M_G C_T(\lambda, \mu)] \equiv \frac{\lambda\mu}{2}$ identically for all $\lambda, \mu \in [0, 1]$.

Thus we have the exact identity (at $\lambda = 1/M, \mu = 1/N$):

$$\frac{1}{2 M N} \;=\; \operatorname{Tr}\!\big[M_G(C_T - C)\big] \;+\; \operatorname{Tr}[D_{AB} C_{A\prec B}] \;+\; \operatorname{Tr}[D_{BA} C_{B\prec A}]. \tag{7}$$

Write $C_o = X X^\dagger$. Since $P_V D_o P_V = 0$, Schatten–Hölder gives $\|P_\perp C_o P_V\|_1 = \|(P_\perp X)(P_V X)^\dagger\|_1 \le \|P_\perp X\|_F \|P_V X\|_F = \sqrt{\operatorname{Tr}[P_\perp C_o]\operatorname{Tr}[P_V C_o]}$, so

$$\big|\operatorname{Tr}[D_o C_o]\big| \;\le\; 2\,b_{V\perp}\sqrt{\operatorname{Tr}[P_V C_o]\,\operatorname{Tr}[P_\perp C_o]} \;+\; b_{\perp\perp}\,\operatorname{Tr}[P_\perp C_o],$$

where $b_{V\perp} := \max_o \|P_V D_o P_\perp\|_{\mathrm{op}}$ and $b_{\perp\perp} := \max_o \|P_\perp D_o P_\perp\|_{\mathrm{op}}$. Using exact rational Rump Cholesky + $\ell_1$ Gershgorin certificates ($u^2 E^\top E - E^\top D_o^2 E \succeq 0$ on $\mathbb Q^{25\times 25}$ for $b_{V\perp}$, and $P_\perp D_o P_\perp = D_o - P_V D_o - D_o P_V$ for $b_{\perp\perp}$, plus Weyl Frobenius error $\le 3.5\times 10^{-17}$):

$$b_{V\perp} \;\le\; 0.217435547740, \qquad b_{\perp\perp} \;\le\; 0.210045002954.$$

Summing over $o \in \{AB, BA\}$ via Cauchy–Schwarz ($\sqrt{u_1 v_1} + \sqrt{u_2 v_2} \le \sqrt{(u_1+u_2)(v_1+v_2)} \le \sqrt{8 L}$) and substituting (6):

$$\big|\operatorname{Tr}[D_{AB} C_{A\prec B}] + \operatorname{Tr}[D_{BA} C_{B\prec A}]\big| \;\le\; \frac{8 e\, b_{V\perp}}{\sqrt{\gamma_0}}\sqrt{\varepsilon} + \frac{2 e^2\, b_{\perp\perp}}{\gamma_0}\,\varepsilon \;\le\; 18.5728210112\,\sqrt{\varepsilon} + 47.8913444268\,\varepsilon$$

(and for $M = 1$, replacing $e$ by $\sqrt{e}$: $\le 11.2649853806\,\sqrt{\varepsilon} + 17.6182410247\,\varepsilon$).

For the target term $\operatorname{Tr}[M_G(C_T - C)]$, use the 10 single-qubit Cliffords

$$\mathcal U_{10} \;=\; \left\{I, X, Y, Z, \tfrac{I+iX}{\sqrt{2}}, \tfrac{I+iY}{\sqrt{2}}, \tfrac{I+iZ}{\sqrt{2}}, \tfrac{X+Z}{\sqrt{2}}, \tfrac{X+Y}{\sqrt{2}}, \tfrac{Y+Z}{\sqrt{2}}\right\} \;\subset\; \mathrm{Cl}_1,$$

whose Choi matrices $\{J_r\}_{r=1}^{10}$ span the full 10-dimensional real space of unital qubit maps. Expanding $M_G = \sum_{r,s=1}^{10} H_{rs} \otimes J_r^\top \otimes J_s^\top$ exactly over $\mathbb Q[i]$ gives Hermitian matrices $H_{rs} = H_{rs}^\dagger \in \mathbb Q[i]^{8\times 8}$. Define the real bidegree-$(M, N)$ polynomial

$$r(x, y) \;:=\; \sum_{r,s=1}^{10} \operatorname{Tr}\!\left[H_{rs}\, J_{(Q - \mathcal S_+)[(1-x)\mathrm{id}_2 + x\mathrm{Ad}_{U_r},\; (1-y)\mathrm{id}_2 + y\mathrm{Ad}_{U_s}]}\right].$$

Since each difference $J_\Delta = 2(\sigma_Q - \sigma_S)$ is traceless Hermitian with $\|J_\Delta\|_1 \le 4\varepsilon$, shifting $H_{rs}$ by $\frac{1}{2}(\lambda_{\max}(H_{rs}) + \lambda_{\min}(H_{rs})) I_8$ yields $|\operatorname{Tr}[H_{rs} J_\Delta]| \le 2(\lambda_{\max}(H_{rs}) - \lambda_{\min}(H_{rs}))\varepsilon$. Certifying each $16\times 16$ real symmetric dilation via exact rational Rump Cholesky + Gershgorin gives

$$|r(x, y)| \;\le\; C_{\mathrm{spread}}\,\varepsilon, \qquad C_{\mathrm{spread}} \;:=\; \sum_{r,s=1}^{10} 2\big(\lambda_{\max}(H_{rs}) - \lambda_{\min}(H_{rs})\big) \;\le\; 3.821018683281$$

(and unshifted $C_{\mathrm{op}} := \sum_{r,s} 4\|H_{rs}\|_{\mathrm{op}} \le 4.547214$). Applying (1)–(2) to $r(x, y)$ gives $|\operatorname{Tr}[M_G(C_T - C)]| \le C_{\mathrm{spread}}(2M+1)(2N+1)\varepsilon$ (and $\le C_{\mathrm{spread}}(2N+1)\varepsilon$ for $M = 1$), proving (3)–(4). Solving the resulting quadratic inequalities $2 a_3 \varepsilon X^2 + 2(a_1\sqrt{\varepsilon} + a_2\varepsilon)X \ge 1$ in $X = MN$ (resp. $N$) yields all entries of Table 3.1.

**Step 4 (Dimension transfer to all $d > 2$).**
- **Under hypothesis (a) (zero loss in $d$):** Choose an isometry $J : \mathbb C^2 \to \mathbb C^d$, let $P_2 := J J^\dagger$, $\Pi_\perp := I_d - P_2$, and define the pinching lift (Cheng [arXiv:2611.10615](https://arxiv.org/abs/2611.10615), Prop. S2.5)
  $$\tilde\Phi(\rho) \;:=\; J\,\Phi(J^\dagger\rho J)\,J^\dagger + \Pi_\perp\rho\Pi_\perp \;\in\; \mathrm{CPTP}_d.$$
  A qubit simulator $\tilde Q \in \mathrm{QC\text{-}CC}(M, N)$ implements *each* query to $\tilde\Phi$ using **1** call to $\Phi$: apply the projective measurement $\{P_2, \Pi_\perp\}$ before the slot (since $\tilde\Phi$ destroys coherence across $P_2 \oplus \Pi_\perp$); on outcome $P_2$ route the qubit through $\Phi$ and re-embed via $J$, and on outcome $\Pi_\perp$ pass a dummy $|0\rangle$ through $\Phi$ (discarded) while preserving the $\Pi_\perp$ state unchanged. Feeding $(I_C \otimes J \otimes I_2)(|+\rangle|\Phi_2^+\rangle)$ and applying the CPTP retraction $R(\sigma) := J^\dagger\sigma J + \operatorname{Tr}(\Pi_\perp\sigma)\tau$ (for any fixed qubit state $\tau$, e.g. $|0\rangle\langle 0|$) preserves $M$, $N$, and $\varepsilon$ identically (all cross Kraus terms $(J K_i J^\dagger)\Pi_\perp = 0$ vanish). For mixed-unitary promises, observe $\widetilde{\mathrm{Ad}_U} = \frac{1}{2}\mathrm{Ad}_{U \oplus I_\perp} + \frac{1}{2}\mathrm{Ad}_{U \oplus (-I_\perp)}$ (a **2-unitary mixture** for $M = 1$ at $d > 2$, *not* a pure unitary), so lifting $A_x = (1-x)\mathrm{id}_2 + x\mathrm{Ad}_U$ produces a **4-unitary mixture** for every $d > 2$.
- **Under hypothesis (b) (full probe $|\Phi_d^+\rangle$):** Note that a *single*-block lift $\tilde\Phi$ loses a factor of **$d/2$** in $\varepsilon$ on $|\Phi_d^+\rangle = \sqrt{\frac{2}{d}}|\Phi_2^+\rangle + \sqrt{\frac{d-2}{d}}|\Phi_{d-2}^+\rangle$ because projecting the reference onto $P_2$ carries weight $2/d$. To avoid this loss, set $k := \lfloor d/2 \rfloor$ and use the **block-replication embedding**
  $$\iota_{\mathrm{all}}(\Phi)(\rho) \;:=\; (\mathrm{id}_k \otimes \Phi)(P_{2k}\rho P_{2k}) + (I_d - P_{2k})\rho(I_d - P_{2k}),$$
  where $P_{2k}$ projects onto $\mathbb C^k \otimes \mathbb C^2 \hookrightarrow \mathbb C^d$. Again each call is implemented in $\mathrm{QC\text{-}CC}$ with **1** query to $\Phi$ (measure $\{P_{2k}, I_d - P_{2k}\}$; on $P_{2k}$ apply $\Phi$ to the qubit tensor factor while keeping $\mathbb C^k$ untouched). Since $P_{2k}$ carries weight $2k/d$ inside $|\Phi_d^+\rangle$, conditioning the reference on $P_{2k}$ and tracing out $\mathbb C^k \otimes \mathbb C^k$ yields a qubit simulator with error $\le \frac{d}{2k}\varepsilon$ — **zero loss** for all even $d$, and at most $\frac{d}{d-1}\varepsilon \le \frac{3}{2}\varepsilon$ for all odd $d \ge 3$. $\square$

### Remarks

1. **Tightness at $d = 2, M = 1$ and elementary qubit dPBT converse.** Optimal $N$-port covariant qubit deterministic port-based teleportation (dPBT) has exact entanglement fidelity $F_2^*(N) = \cos^2(\frac{\pi}{N+2})$ (Chiribella–D'Ariano–Sacchi 2005; Yoshida et al. [arXiv:2408.11902v3](https://arxiv.org/abs/2408.11902v3) Thm. 1; Christandl et al. [arXiv:1809.10751](https://arxiv.org/abs/1809.10751) Prop. 1.7), giving exact half-diamond error $\sin^2(\frac{\pi}{N+2}) \sim \frac{\pi^2}{(N+2)^2}$ and universal single-slot switch simulation in $N = \lceil \pi / \arcsin\sqrt{\varepsilon}\rceil - 2 \sim \pi\,\varepsilon^{-1/2}$ calls to $B$ ($q = N + 1 = 31$ at $\varepsilon = 0.01$, since $\sin^2(\pi/32) = 0.009607 < 0.01$). The ratio $\pi / 0.04312375 \approx \mathbf{72.85\times}$ ($72.9\times$) pins down $N^*(\mathcal S_2, \varepsilon) = \Theta(\varepsilon^{-1/2})$. Conversely, plugging any $N$-port qubit dPBT protocol into $\mathcal S_+[A, B \circ T_N]$ gives a $(1, N)$ comb, so (4) recovers the Heisenberg-scaling limit $\frac{1}{2}\|T_N - \mathrm{id}_2\|_\diamond = \Omega(1/N^2)$ purely from the 24 single-qubit Cliffords without $\mathrm{SU}(2)$ representation theory.
2. **Companion non-unital exact rational certificate (`short_dual_relations.json`).** Lifting Li's upstream Lean-repository dual certificate [`short_dual_relations.json`](../../../proofs/lean/certificates/short_dual_relations.json) yields an independent exact-$\mathbb Q$ triple $(\Omega_{\mathrm{AB}}, \Omega_{\mathrm{BA}}, \Omega_G)$ (denominator LCMs $2$, $4$, $2362176 = 2^6 \cdot 3^3 \cdot 1367$) supported on a 21-channel non-unital qubit CPTP Pauli frame ($21^2 = 441$ pairs), with Weyl-certified bounds $D_{\mathrm{off}} \le 4.0916$, $D_{\mathrm{qq}} \le 5.1797$, $K_3 \le 280.8804$, $\alpha \le 349.50$, $\beta \le 1181.00$ ($\alpha_1 \le 211.98$, $\beta_1 \le 434.47$ at $M = 1$). Because of the linear $+2\beta\varepsilon X$ term, the exact positive root $X(\varepsilon)$ stays strictly below its asymptotic constant $c_0 = 1.41613\times 10^{-3}$ by a non-vanishing deficit $c_0\varepsilon^{-1/2} - X(\varepsilon) \to 0.004689$ ($0.004703$ for $M = 1$). Solving the fixed point $X((c_0')^2) = 1$ (using $MN \ge 1$ for $\varepsilon > (c_0')^2$) yields the strictly valid **all-$\varepsilon \in (0, 1]$** companion bounds:
   $$M \cdot N \;\ge\; c_0'\,\varepsilon^{-1/2} \quad (c_0' = 1.4095 \times 10^{-3},\;\; Q_\varepsilon(\mathcal S_d) \ge 0.03754\,\varepsilon^{-1/4}), \qquad M = 1:\; N \;\ge\; c_1'\,\varepsilon^{-1/2} \quad (c_1' = 2.3261 \times 10^{-3}).$$
   *(Without invoking $MN \ge 1$, the raw quadratic constants are $3.265\times 10^{-4}$ and $7.727\times 10^{-4}$.)* On standard Bell-pair qubit dPBT, $\operatorname{Tr}[P_\perp C_B] = 2.776 \le 44.75$ ($N=2$, $\varepsilon = 0.5335$) and $2.021 \le 31.45$ ($N=3$, $\varepsilon = 0.3750$), confirming that $P_V D_o P_\perp$ *cannot* be driven to zero inside the 199-dim admissible space because dPBT saturates $\sqrt{\operatorname{Tr}[P_\perp C_B]} = \Theta(\sqrt{\varepsilon}) = \Theta(1/N)$.

---

<a id="4-self-switch-lower-bound"></a>
## 4. Identical-Channel Self-Switch Impossibility and $\Omega(\varepsilon^{-1/4})$ Bound (`ASB-15`)

Neither Li Theorem 1 nor Cheng Theorem 1 treats the **self-switch** $\mathcal S_+[A, A]$ where both slots receive the *same* unknown channel $A$ (reducing $\mathrm{QC\text{-}CC}$ to an ordinary single-oracle adaptive algorithm). At $d = 2$, Cayley–Hamilton places every term inside the exact same 4-dimensional subspace $H(U, V)$.

**Theorem 2 (`ASB-15`: Self-Switch Impossibility and Precision Lower Bound).**
*For every $d \ge 2$, exact deterministic simulation ($\varepsilon = 0$) of the identical-channel self-switch $\mathcal S_+[A, A]$ is impossible with any finite number $q$ of ordinary adaptive forward queries to $A$. Moreover, for any $\varepsilon \in (0, 1/2)$, achieving half-diamond error $\frac{1}{2}\|Q[A] - \mathcal S_+[A, A]\|_\diamond \le \varepsilon$ (already on 3-unitary Clifford mixtures $A_{x,y} = (1-x-y)\mathrm{id}_2 + x\mathrm{Ad}_U + y\mathrm{Ad}_V$ at $d = 2$, or their pinched **6-unitary** mixtures at $d > 2$, with $x, y \ge 0$, $x + y \le 1$, $U, V \in \mathrm{Cl}_1$) requires*

$$q \;\ge\; (0.2160 - o(1))\,\varepsilon^{-1/4} \qquad (\varepsilon \to 0),$$

*and non-asymptotically (using the exact zero-residual rational certificate [`evidence/thm1_unital_rational_cert.json`](../evidence/thm1_unital_rational_cert.json)): $q \ge 0.2158\,\varepsilon^{-1/4}$ for all $\varepsilon \in (0, 10^{-6}]$, $q \ge 0.2139\,\varepsilon^{-1/4}$ for $\varepsilon \in (0, 10^{-4}]$, $q \ge 0.1971\,\varepsilon^{-1/4}$ for $\varepsilon \in (0, 10^{-2}]$, $q \ge 0.1509\,\varepsilon^{-1/4}$ for $\varepsilon \in (0, 1/4]$, and $q \ge 0.1366\,\varepsilon^{-1/4}$ for **all** $\varepsilon \in (0, 1/2)$.*

### Proof

By the pinching dimension transfer of Theorem 1 Step 4 (mapping the 3-unitary mixture $A_{x,y}$ to a **6-unitary** mixture $\tilde A_{x,y}$ at $d > 2$ under half-diamond error $\le \varepsilon$), it suffices to treat $d = 2$.

1. **Excluding $q \le 1$:** Any $q = 1$ (or $q = 0$) simulator $Q[A]$ is affine-linear in $A$. Set $A_{\mathrm{half}} := \frac{1}{2}(\mathrm{id}_2 + \mathrm{Ad}_X)$. Then $\mathcal S_+[\mathrm{id}_2, \mathrm{id}_2] = \mathcal S_+[\mathrm{Ad}_X, \mathrm{Ad}_X] = |+\rangle\langle +|\otimes\mathrm{id}_2$, whereas $\mathcal S_+[A_{\mathrm{half}}, A_{\mathrm{half}}] = |+\rangle\langle +|\otimes A_{\mathrm{half}}$, whose half-trace distance from $|+\rangle\langle +|\otimes\mathrm{id}_2$ on $|\Phi_2^+\rangle$ is $1/2$. Since $Q[A_{\mathrm{half}}] = \frac{1}{2}(Q[\mathrm{id}_2] + Q[\mathrm{Ad}_X])$, the triangle inequality gives $\frac{1}{2} \le \mathrm{TD}(Q[A_{\mathrm{half}}], \mathcal S_+[A_{\mathrm{half}}, A_{\mathrm{half}}]) + \frac{1}{2}\mathrm{TD}(Q[\mathrm{id}_2], \mathcal S_+[\mathrm{id}_2, \mathrm{id}_2]) + \frac{1}{2}\mathrm{TD}(Q[\mathrm{Ad}_X], \mathcal S_+[\mathrm{Ad}_X, \mathrm{Ad}_X]) \le 2\varepsilon$, ruling out $q \le 1$ for all $\varepsilon < 1/4$ (and in particular exact simulation $\varepsilon = 0$). For $\varepsilon \in [1/4, 1/2)$, $q = 0$ is excluded by comparing $\mathrm{id}_2$ with $\mathrm{Ad}_S$ (giving $|+\rangle\langle +|\otimes\mathrm{id}_2$ vs $|+\rangle\langle +|\otimes\mathrm{Ad}_Z$, TD $= 1 > 2\varepsilon$), while $q = 1$ trivially satisfies $1 > 0.1366 \cdot (1/2)^{-1/4} \approx 0.1625$. Assume therefore $q \ge 2$, and pad every run to exactly $q$ calls.
2. **Cayley–Hamilton support preservation:** For $A_{x,y} = (1-x-y)\mathrm{id}_2 + x\mathrm{Ad}_U + y\mathrm{Ad}_V$ on the simplex $\Delta_2 = \{x, y \ge 0, x + y \le 1\}$, bilinearity and $\mathcal S_+[A, \mathrm{id}_2] = \mathcal S_+[\mathrm{id}_2, A]$ give
   $$\mathcal S_+[A_{x,y}, A_{x,y}] \;=\; (1-x-y)^2\mathcal S_{II} + 2x(1-x-y)\mathcal S_{AI} + 2y(1-x-y)\mathcal S_{IB} + x^2\mathcal S_{AA} + y^2\mathcal S_{BB} + xy(\mathcal S_{AB} + \mathcal S_{BA}).$$
   For any $2\times 2$ matrices $U, V$, the Cayley–Hamilton theorem implies $U^2 = \operatorname{Tr}(U)U - \det(U)I \in \operatorname{span}\{I, U\}$, $V^2 \in \operatorname{span}\{I, V\}$, and (polarizing $(U+V)^2$)
   $$UV + VU \;=\; \operatorname{Tr}(U)V + \operatorname{Tr}(V)U + \big(\operatorname{Tr}(UV) - \operatorname{Tr}(U)\operatorname{Tr}(V)\big)I \;\in\; \operatorname{span}\{I, U, V\}.$$
   Hence $|+\rangle_C\otimes |U^2\rangle\rangle$, $|+\rangle_C\otimes |V^2\rangle\rangle$, and $\frac{1}{\sqrt{2}}(|0\rangle_C|UV\rangle\rangle + |1\rangle_C|VU\rangle\rangle) = |+\rangle_C|UV+VU\rangle\rangle - \frac{1}{\sqrt{2}}(|0\rangle_C|VU\rangle\rangle + |1\rangle_C|UV\rangle\rangle)$ all lie inside the **exact same 4-dimensional subspace $H(U, V)$** of Theorem 1! Therefore $\Pi_{U,V}^\perp$ annihilates $J_{\mathrm{state}}(\mathcal S_+[A_{x,y}, A_{x,y}])$ identically for all $(x, y) \in \Delta_2$.
3. **Trinomial expansion and differential identity:** Writing $Q[A_{x,y}] = \sum_{a+b \le q} \frac{q!}{a!b!(q-a-b)!} x^a y^b (1-x-y)^{q-a-b}\,\bar Q_{a,b}^{\mathrm{self}}[\mathrm{Ad}_U, \mathrm{Ad}_V]$, the $(1,1)$ component $\bar Q_{1,1}^{\mathrm{self}}[A, B]$ picks a uniformly random ordered pair $(k, l)$ ($k \ne l$) of the $q$ slots, inserts $A$ at slot $k$, $B$ at slot $l$, and $\mathrm{id}_2$ elsewhere — a valid $\mathrm{QC\text{-}CC}(1, 1)$ circuit! For $R(x, y) := Q[A_{x,y}] - \mathcal S_+[A_{x,y}]$ and $q \ge 2$, direct differentiation at $(0, 0)$ (noting $\partial_x\partial_y(x^2) = \partial_x\partial_y(y^2) = 0$) yields the exact identity
   $$\bar Q_{1,1}^{\mathrm{self}}[A, B] - T_q^{\mathrm{self}}[A, B] \;=\; R(0,0) + \frac{1}{q}\partial_x R(0,0) + \frac{1}{q}\partial_y R(0,0) + \frac{1}{q(q-1)}\partial_x\partial_y R(0,0),$$
   where $T_q^{\mathrm{self}} := \frac{(q-2)(q-3)}{q(q-1)}\mathcal S_{II} + \frac{2(q-2)}{q(q-1)}(\mathcal S_{AI} + \mathcal S_{IB}) + \frac{1}{q(q-1)}(\mathcal S_{AB} + \mathcal S_{BA})$.
4. **Exact target evaluation over $\mathbb Q$:** Swapping $A \leftrightarrow B$ maps column $e_{24}$ of $E$ to $e_{24}^{\mathrm{swap}} = E c_{\mathrm{sw}}$ with the exact integer vector whose nonzero entries are $c_{\mathrm{sw}}[3] = c_{\mathrm{sw}}[12] = c_{\mathrm{sw}}[24] = -1$ and $c_{\mathrm{sw}}[6] = c_{\mathrm{sw}}[9] = c_{\mathrm{sw}}[16] = c_{\mathrm{sw}}[19] = c_{\mathrm{sw}}[20] = c_{\mathrm{sw}}[23] = +1$. Thus our exact rational witness $(M_{AB}, M_{BA}, M_G)$ from Theorem 1 satisfies $\operatorname{Tr}[M_G C_{BA}] = \operatorname{Tr}[M_G C_{AB}] = \frac{1}{2}$ (and $0$ on $C_{II}, C_{AI}, C_{IB}$) identically over $\mathbb Q$, giving
   $$\operatorname{Tr}\!\big[M_G C_{T_q^{\mathrm{self}}}\big] \;=\; \frac{1}{q(q-1)} \qquad (\forall\,q \ge 2).$$
5. **Markov-free leakage & total-degree Markov bound:** Evaluating at $(x, y) = (1/q, 1/q) \in \Delta_2$ (valid for all $q \ge 2$, including $(1/2, 1/2)$ at $q = 2$), the trinomial $(1,1)$-weight is $w(q) := q(q-1) q^{-2}(1 - 2/q)^{q-2} = (1 - 1/q)(1 - 2/q)^{q-2}$. We have $w(2) = \frac{1}{2} > w(3) = \frac{2}{9} > e^{-2}$, and for all real $q \ge 3$ (using $\ln(1 - u) < -u - u^2/2$ for $u \in (0, 1)$),
   $$\frac{d}{dq}\ln w(q) \;=\; \frac{1}{q(q-1)} + \frac{2}{q} + \ln\!\left(1 - \frac{2}{q}\right) \;<\; \frac{1}{q(q-1)} - \frac{2}{q^2} \;=\; \frac{2 - q}{q^2(q-1)} \;<\; 0,$$
   so $w(q) > \lim_{q\to\infty} w(q) = e^{-2}$ strictly for every $q \ge 2$. Therefore $L := \operatorname{Tr}[P_\perp C^{\mathrm{self}}] \le \frac{2 e^2}{\gamma_0}\varepsilon$, yielding the exact same $a_1, a_2$ leakage bound as (3).

   On the square $[0, 1/2]^2 \subset \Delta_2$, the affine map $t = 4x - 1 \in [-1, 1]$ gives univariate Markov bound $|p'(0)| \le 4 m^2 \|p\|_{[0, 1/2]}$. Crucially, the real polynomial $r(x, y)$ has **total degree $\le q$**, so $\partial_x r(0, y)$ has degree **$\le q - 1$** in $y$! Therefore $|\partial_x\partial_y r(0, 0)| \le 16 q^2 (q - 1)^2 C_{\mathrm{spread}}\varepsilon$, and the total Markov prefactor is
   $$1 + \frac{4q^2}{q} + \frac{4q^2}{q} + \frac{16 q^2(q-1)^2}{q(q-1)} \;=\; 16 q^2 - 8 q + 1 \;\le\; 16 q^2 \qquad (\forall\,q \ge 2).$$
   Combining everything gives, for all $q \ge 2$,
   $$\frac{1}{q^2} \;<\; \frac{1}{q(q-1)} \;\le\; 18.5729\,\sqrt{\varepsilon} + 47.8914\,\varepsilon + 16 \cdot 3.8211\, q^2 \varepsilon.$$
   Setting $\varepsilon = 0$ yields $1/(q(q-1)) \le 0$, ruling out every finite $q \ge 2$. For $\varepsilon > 0$, solving the quadratic in $q^2$ yields $q^2 \ge (0.04667 - o(1))\,\varepsilon^{-1/2}$, i.e., $q \ge (0.2160 - o(1))\,\varepsilon^{-1/4}$, and the exact all-$\varepsilon$ entries in Table 3.1. $\square$

---

<a id="5-haar-anti-switch-bound"></a>
## 5. High-Dimensional Haar Anti-Switch Bound via Nonnegative Bernstein (`ASB-16`)

In high dimension $d$, Markov's inequality can be avoided **completely** whenever the signal polynomial has nonnegative Bernstein coefficients.

**Lemma 5.1 (Nonnegative Bivariate Bernstein Lower Bound).**
*Let $M, N \ge 1$ be integers, let $p(x, y) = \sum_{a=0}^M \sum_{b=0}^N B_{M,a}(x) B_{N,b}(y)\,\alpha_{a,b}$ with $\alpha_{a,b} \ge 0$ for all $(a, b)$, and suppose $|p(x, y) - c\,xy| \le \varepsilon$ for all $(x, y) \in [0, 1]^2$ with $c > 0$. Then for every real $k > e^2$,*

$$\alpha_{1,1} \;\ge\; \left(1 - \frac{e^2}{k}\right)\frac{c}{M N} \;-\; \left(3 k^2 + \frac{e^2}{k}\right)\varepsilon. \tag{8}$$

*Proof.* At $(x_1, y_1) = (1/M, 1/N) \in (0, 1]^2$, nonnegativity gives $\sum_{a,b} B_{M,a}(x_1) B_{N,b}(y_1)\alpha_{a,b} = p(x_1, y_1) \le \frac{c}{MN} + \varepsilon$. Now evaluate at $(x_2, y_2) = (\frac{1}{kM}, \frac{1}{kN}) \in (0, 1)^2$:
- *Boundary terms ($a = 0$ or $b = 0$):* Since $\alpha_{a,b} \ge 0$, these are bounded above by $(1-x_2)^M p(0, y_2) + (1-y_2)^N p(x_2, 0) \le 2\varepsilon$.
- *Higher-order terms ($a, b \ge 1$ and $a + b \ge 3$):* For every integer $m \ge 1$, every $1 \le r \le m$, and every $k > 1$,
  $$\frac{B_{m,r}(1/(km))}{B_{m,r}(1/m)} \;=\; k^{-r}\!\left(\frac{1 - 1/(km)}{1 - 1/m}\right)^{m - r} \;\le\; k^{-r}\!\left(1 - \frac{1}{m}\right)^{-(m - 1)} \;\le\; e\,k^{-r}$$
  (trivially $k^{-1} \le e k^{-1}$ at $m = 1$ since $0^0 = 1$). Multiplying the $x$ and $y$ ratios gives $B_{M,a}(x_2)B_{N,b}(y_2) \le e^2 k^{-(a+b)} B_{M,a}(x_1)B_{N,b}(y_1) \le e^2 k^{-3} B_{M,a}(x_1)B_{N,b}(y_1)$, so the higher-order terms sum to at most $\frac{e^2}{k^3}(\frac{c}{MN} + \varepsilon)$.

Combining with $p(x_2, y_2) \ge \frac{c}{k^2 MN} - \varepsilon$ yields

$$B_{M,1}(x_2)\, B_{N,1}(y_2)\,\alpha_{1,1} \;\ge\; \left(1 - \frac{e^2}{k}\right)\frac{c}{k^2 M N} \;-\; \left(3 + \frac{e^2}{k^3}\right)\varepsilon.$$

If the right-hand side is $\le 0$, (8) holds automatically since $\alpha_{1,1} \ge 0$; otherwise divide by $0 < B_{M,1}(x_2) B_{N,1}(y_2) \le (M x_2)(N y_2) = k^{-2}$. $\square$

*(Sharpness: HiGHS LP checks on the univariate analogue confirm $\min_{\alpha_a \ge 0,\, \alpha_0 = \alpha_1 = 0} \|x - \sum_a B_{M,a}(x)\alpha_a\|_{[0,1]} \approx 0.11/M$, ruling out any $M^{-2}$ Chebyshev speedup under nonnegativity.)*

**Theorem 3 (`ASB-16`: Haar Anti-Switch Lower Bound).**
*For every $d \ge 4$, every $\varepsilon \in (0, 1/2)$ (in fact $\varepsilon \in (0, 1 - d^{-2})$), and every adaptive simulator $Q \in \mathrm{QC\text{-}CC}(M, N)$ achieving $\mathrm{TD}\big(J_{\mathrm{state}}(Q[A_x, B_y]),\, J_{\mathrm{state}}(\mathcal S_+[A_x, B_y])\big) \le \varepsilon$ over all two-unitary mixtures $A_x = (1-x)\mathrm{id}_d + x\mathrm{Ad}_U$, $B_y = (1-y)\mathrm{id}_d + y\mathrm{Ad}_V$ ($U, V \in \mathrm{U}(d)$, $x, y \in [0, 1]$), we have $M, N \ge 1$ and*

$$M \cdot N \;\ge\; \frac{1}{987.3 / d^2 + 5329.2\,\varepsilon} \;=\; \Omega\!\left(\min\!\left(d^2,\; \frac{1}{\varepsilon}\right)\right). \tag{9}$$

*(For $d \in \{2, 3\}$, the identical proof yields $MN \ge (1542.6/d^2 + 8326.9\,\varepsilon)^{-1}$.)* *In particular, $Q_\varepsilon(\mathcal S_d) = \Omega(\min(d, \varepsilon^{-1/2}))$, achieving **$\Omega(\varepsilon^{-1/2})$** for $\varepsilon \in [d^{-2}, c_0]$ and **$\Omega(d)$** at $\varepsilon = \Theta(d^{-2})$ (with single-slot $N = \Omega(d^2)$) using only two-unitary mixtures.*

*(Note: Restricting $\varepsilon < 1 - d^{-2}$ is necessary: at $\varepsilon \ge 1 - d^{-2}$, a $0$-query simulator outputting $|+\rangle\langle +|\otimes I_{d^2}/d^2$ gives $MN = 0$.)*

### Proof

If $M = 0$, $Q[\mathrm{Ad}_U, \mathrm{id}_d]$ is independent of $U$, so averaging over $U \sim \mathrm{Haar}(\mathrm{U}(d))$ yields $\mathbb E_U[\langle U | \rho_{Q} | U \rangle] = \frac{1}{d^2}\operatorname{Tr}\rho_Q = d^{-2}$, forcing $\varepsilon \ge 1 - d^{-2}$, contradiction; symmetrically $N \ge 1$.

For independent Haar-random $U, V \in \mathrm{U}(d)$, define the three unit vectors in $\mathbb C^2_C \otimes \mathbb C^d_R \otimes \mathbb C^d_T$:

$$|s^+\rangle := \frac{|0\rangle|VU\rangle + |1\rangle|UV\rangle}{\sqrt{2}}, \qquad |s^-\rangle := \frac{|0\rangle|VU\rangle - |1\rangle|UV\rangle}{\sqrt{2}}, \qquad |r^+\rangle := \frac{|0\rangle|UV\rangle + |1\rangle|VU\rangle}{\sqrt{2}}.$$

Let $H_d(U, V) := \operatorname{span}\{|+\rangle|I\rangle, |+\rangle|U\rangle, |+\rangle|V\rangle, |s^+\rangle\}$, $\sigma := J_{\mathrm{state}}(\bar Q_{1,1}[\mathrm{Ad}_U, \mathrm{Ad}_V])$, and $S := \mathbb E_{U,V}[\langle s^+|\sigma|s^+\rangle]$.

1. **Exact anti-switch orthogonality:** By cyclicity of the trace, $\langle s^- | +\rangle|K\rangle = \frac{1}{2d}\operatorname{Tr}((U^\dagger V^\dagger - V^\dagger U^\dagger)K) = 0$ for every $K \in \{I, U, V\}$, and $\langle s^-|s^+\rangle = 0$ identically for all $d \ge 2$ and all $U, V \in \mathrm{U}(d)$. Thus $|s^-\rangle \perp H_d(U, V)$. By the same positivity argument as Theorem 1 Step 1 (on normalized states, no factor of $d$):
   $$\mathbb E\!\big[\langle s^-|\sigma|s^-\rangle\big] \;\le\; \mathbb E\!\big[\operatorname{Tr}[\Pi_{H_d}^\perp \sigma]\big] \;\le\; e^2\,\varepsilon. \tag{10}$$

2. **Upper bound on $S$ via reverse-composition fidelity:** Write $D_0 := \mathbb E\langle VU|\sigma_{00}|VU\rangle$, $D_1 := \mathbb E\langle UV|\sigma_{11}|UV\rangle$, and $C_{01} := \operatorname{Re}\mathbb E\langle VU|\sigma_{01}|UV\rangle$. Then $S = \frac{D_0+D_1}{2} + C_{01}$ and $\mathbb E\langle s^-|\sigma|s^-\rangle = \frac{D_0+D_1}{2} - C_{01} \le e^2\varepsilon$, giving $D_0 + D_1 \le S + e^2\varepsilon$ and $C_{01} \ge \frac{1}{2}(S - e^2\varepsilon)$. Splitting $\bar Q_{1,1}$ into its two causal-order sub-combs yields $\sigma = \sigma^{(1)} + \sigma^{(2)}$ with $\operatorname{Tr}(\sigma^{(1)}) = p_1$, $\operatorname{Tr}(\sigma^{(2)}) = p_2$, $p_1 + p_2 = 1$ **independent of $(U, V)$** (the first oracle call is chosen before querying either box, on the fixed probe $|\Phi_d^+\rangle$). By Li's reverse-composition bound ([arXiv:2611.16229](https://arxiv.org/abs/2611.16229), Lemma 11), $\mathbb E\langle UV|\sigma_{11}^{(1)}|UV\rangle \le p_1 b_d$ and $\mathbb E\langle VU|\sigma_{00}^{(2)}|VU\rangle \le p_2 b_d$, where $b_d := \big(\frac{1}{d} + \frac{d}{d^2 - 1}\big)^2 \le \big(\frac{7}{3d}\big)^2$ for all $d \ge 2$. Block-PSD and expectation Cauchy–Schwarz give
   $$|C_{01}| \;\le\; \sqrt{D_0^{(1)} \cdot p_1 b_d} + \sqrt{D_1^{(2)} \cdot p_2 b_d} \;\le\; \sqrt{(D_0 + D_1)\, b_d} \;\le\; \sqrt{(S + e^2\varepsilon)\, b_d}.$$
   Putting $u := \sqrt{S + e^2\varepsilon}$, $\frac{1}{2}u^2 - e^2\varepsilon \le u\sqrt{b_d}$ solves to $\sqrt{S} \le u \le 2\sqrt{b_d} + \sqrt{2}\,e\sqrt{\varepsilon} \le \frac{14}{3d} + \sqrt{2}\,e\sqrt{\varepsilon}$.

3. **Lower bound on $\mathbb E\langle s^+ - r^+|\sigma|s^+ - r^+\rangle$ via Lemma 5.1:** Since $|s^+\rangle - |r^+\rangle = |-\rangle_C \otimes (|VU\rangle - |UV\rangle)$ has squared norm $\le 4$, the effect $Q_{U,V} := \frac{1}{4}(|s^+\rangle - |r^+\rangle)(\langle s^+| - \langle r^+|)$ obeys $0 \preceq Q_{U,V} \preceq I$ and annihilates $|+\rangle_C$ (hence kills $(I,I), (U,I), (I,V)$ identically). On $(U, V)$, using $\mathbb E_V[V^\dagger U V] = \frac{\operatorname{Tr}(U)}{d} I$ and $\mathbb E_U[|\operatorname{Tr}(U)|^2] = 1$, Jensen's inequality gives
   $$q_d \;:=\; \mathbb E\!\big[\operatorname{Tr}[Q_{U,V}|s^+\rangle\langle s^+|]\big] \;=\; \frac{1}{4}\,\mathbb E\!\left[\left(1 - \frac{1}{d}\operatorname{Re}\operatorname{Tr}(U^\dagger V^\dagger UV)\right)^2\right] \;\ge\; \frac{1}{4}\!\left(1 - \frac{1}{d^2}\right)^2.$$
   Applying Lemma 5.1 to $\tilde\alpha_{a,b} := \mathbb E[\operatorname{Tr}[Q_{U,V}\sigma_{a,b}]] \ge 0$ (with $c = q_d$) yields, for every $k > e^2$,
   $$\mathbb E\!\big[\|\sqrt{\sigma}(|s^+\rangle - |r^+\rangle)\|^2\big] \;=\; 4\tilde\alpha_{1,1} \;\ge\; \left(1 - \frac{e^2}{k}\right)\frac{(1 - d^{-2})^2}{M N} - 4\!\left(3k^2 + \frac{e^2}{k}\right)\varepsilon.$$

4. **Bounding $\mathbb E\|\sqrt{\sigma}|r^+\rangle\|^2$:** Split $|r^+\rangle = \Pi_{H_d}|r^+\rangle + \Pi_{H_d}^\perp|r^+\rangle$. By (10), $\mathbb E\|\sqrt{\sigma}\Pi_{H_d}^\perp|r^+\rangle\|^2 \le e^2\varepsilon$. For $\Pi_{H_d}|r^+\rangle$, let $G$ be the $4\times 4$ Gram matrix of the four unit spanning vectors of $H_d(U, V)$. All 12 off-diagonal entries have exact mean square $1/d^2$, so $\mathbb E\|G - I\|_F^2 = 12/d^2$ and Markov gives $\Pr[\|G - I\|_{\mathrm{op}} > 1/2] \le 48/d^2$. The overlap vector $v$ of $|r^+\rangle$ with those four vectors satisfies (by exact $S_2$ Weingarten: $\mathbb E_{U,V}|\operatorname{Tr}(U^\dagger V^\dagger UV)|^2 = \frac{d^2}{d^2 - 1}$ for all $d \ge 2$, using $\mathbb E_U|\operatorname{Tr}(U)|^4 = 2$):
   $$\mathbb E\|v\|^2 \;=\; \frac{3}{d^2} + \frac{1}{d^2}\mathbb E\big|\operatorname{Tr}(U^\dagger V^\dagger UV)\big|^2 \;=\; \frac{3}{d^2} + \frac{1}{d^2 - 1} \;\le\; \frac{13}{3 d^2}.$$
   On $\{\|G - I\|_{\mathrm{op}} \le 1/2\}$, $\|\Pi_{H_d}|r^+\rangle\|^2 = v^\dagger G^{-1} v \le 2\|v\|^2$, while off it $\|\Pi_{H_d}|r^+\rangle\|^2 \le 1$. Thus $\mathbb E\|\sqrt{\sigma}\Pi_{H_d}|r^+\rangle\|^2 \le \mathbb E\|\Pi_{H_d}|r^+\rangle\|^2 \le 2\mathbb E\|v\|^2 + \frac{48}{d^2} \le \frac{170}{3 d^2} < \frac{57}{d^2}$.

5. **Minkowski's inequality in $L^2(\mathrm{U}(d)^2)$:**
   $$\sqrt{4\tilde\alpha_{1,1}} \;\le\; \sqrt{S} + \sqrt{\mathbb E\|\sqrt{\sigma}\Pi_{H_d}|r^+\rangle\|^2} + \sqrt{\mathbb E\|\sqrt{\sigma}\Pi_{H_d}^\perp|r^+\rangle\|^2} \;\le\; \frac{14/3 + \sqrt{57}}{d} + (1 + \sqrt{2})\,e\sqrt{\varepsilon}.$$
   Squaring via $(A + B)^2 \le 2A^2 + 2B^2$, substituting Step 3, and setting $k = 11.264$ yields for all $d \ge 4$ ($(1 - d^{-2})^2 \ge (15/16)^2$):
   $$\frac{1}{MN} \;\le\; \frac{987.2073}{d^2} + 5329.1536\,\varepsilon \;<\; \frac{987.3}{d^2} + 5329.2\,\varepsilon,$$
   establishing (9). *(Choosing $k = 11.30$ yields $981.25/d^2 + 5329.00\,\varepsilon$; for $d \ge 2$ with $(1 - d^{-2})^2 \ge (3/4)^2$, $k = 11.264$ gives $1542.52/d^2 + 8326.81\,\varepsilon$.)* $\square$

---

<a id="6-multiplicative-joint-bound"></a>
## 6. Upgraded Multiplicative Joint Bound: $MN = \Omega(d/\sqrt{\varepsilon})$ for All $\varepsilon \le d^{-2}$ (`ASB-17`)

For $\varepsilon \le d^{-2}$, Theorem 3 saturates at $MN = \Omega(d^2)$ while Theorem 1 gives $MN = \Omega(\varepsilon^{-1/2})$. Here we generalize Cheng's causal-normalization operators $L_A, L_B$ ([arXiv:2611.10615](https://arxiv.org/abs/2611.10615)) to arbitrary dimension $d$, Haar-twirl them, tighten the $(\perp, \perp)$ term via a 2-line $Z(\mathrm{SU}(d))$ center-charge Schur bound, and replace Markov's inequality on the off-diagonal cross term by a **Cauchy–Schwarz Bernstein lemma**. This improves the preliminary Markov exponent $\sqrt{d/\varepsilon}$ to the **exact $(1,1)$-dilution-optimal** bound **$d/\sqrt{\varepsilon}$** across the entire regime $\varepsilon \in (0, d^{-2}]$!

### 6.1 Cauchy–Schwarz Bernstein Lemma

**Lemma 6.1 (Cauchy–Schwarz Bivariate Bernstein Bound for Rank-1 Off-Diagonal Tests).**
*Let $M, N \ge 1$ be integers. For each $(x, y) \in [0, 1]^2$, let $\sigma(x, y) = \sum_{a=0}^M \sum_{b=0}^N B_{M,a}(x) B_{N,b}(y)\,\sigma_{a,b}$ be a random density operator (depending on a random parameter $\omega$) with every $\sigma_{a,b}(\omega) \succeq 0$. Let $|u(\omega)\rangle, |v(\omega)\rangle$ be vectors with $\|u(\omega)\|\|v(\omega)\| \le C$, and put $\gamma_{a,b} := \mathbb E_\omega[\langle v|\sigma_{a,b}|u\rangle]$, $\alpha_{a,b} := \mathbb E_\omega[\langle u|\sigma_{a,b}|u\rangle] \ge 0$, $\beta_{a,b} := \mathbb E_\omega[\langle v|\sigma_{a,b}|v\rangle] \ge 0$, and $f(x, y) := \mathbb E_\omega[\langle v|\sigma(x, y)|u\rangle]$. Suppose $|f(x, y)| \le C\varepsilon$ for all $(x, y) \in [0, 1]^2$, and put*

$$A_1 \;:=\; \sum_{a,b} B_{M,a}(1/M) B_{N,b}(1/N)\,\alpha_{a,b}, \qquad B_1 \;:=\; \sum_{a,b} B_{M,a}(1/M) B_{N,b}(1/N)\,\beta_{a,b}, \qquad R \;:=\; \sqrt{A_1 B_1}.$$

*Then for every $k > 1$,*

$$|\gamma_{1,1}| \;\le\; 4 e^2 C k^2 \varepsilon \;+\; \frac{e^4}{k}\, R,$$

*and setting $k := \max\{2, (R/\varepsilon)^{1/3}\}$ gives $|\gamma_{1,1}| \le (4e^2 C + e^4)\,\varepsilon^{1/3} R^{2/3} + 16 e^2 C\,\varepsilon$. When $M = 1$ (holding $x = 1$ fixed, with $A_1^{(1)} := \sum_b B_{N,b}(1/N)\alpha_{1,b}$, $B_1^{(1)} := \sum_b B_{N,b}(1/N)\beta_{1,b}$, $R^{(1)} := \sqrt{A_1^{(1)} B_1^{(1)}}$),*

$$|\gamma_{1,1}| \;\le\; 2 e C k \varepsilon \;+\; \frac{e^2}{k}\, R^{(1)} \qquad (\forall\,k > 1),$$

*giving $|\gamma_{1,1}| \le (2eC + e^2)\sqrt{\varepsilon\, R^{(1)}} + 4 e C\,\varepsilon$ at $k = \max\{2, \sqrt{R^{(1)}/\varepsilon}\}$.*

*Proof.* By PSDness of $\sigma_{a,b}(\omega)$, $|\langle v|\sigma_{a,b}|u\rangle| \le \sqrt{\langle u|\sigma_{a,b}|u\rangle\langle v|\sigma_{a,b}|v\rangle}$; taking $\mathbb E_\omega$ and applying $L^2$ Cauchy–Schwarz yields $|\gamma_{a,b}| \le \sqrt{\alpha_{a,b}\beta_{a,b}}$. Set $(x_2, y_2) := (\frac{1}{kM}, \frac{1}{kN})$. By inclusion–exclusion (valid for signed/complex $\gamma_{a,b}$),

$$\sum_{a=0 \text{ or } b=0} B_{M,a}(x_2) B_{N,b}(y_2)\,\gamma_{a,b} \;=\; (1-x_2)^M f(0, y_2) + (1-y_2)^N f(x_2, 0) - (1-x_2)^M(1-y_2)^N f(0, 0),$$

whose modulus is at most $3 C\varepsilon$. Together with $|f(x_2, y_2)| \le C\varepsilon$, these contribute $\le 4C\varepsilon$. For the higher-order terms ($a, b \ge 1$ and $a + b \ge 3$), the ratio bound from Lemma 5.1 ($B_{M,a}(x_2) B_{N,b}(y_2) \le e^2 k^{-3} B_{M,a}(1/M) B_{N,b}(1/N)$) plus discrete Cauchy–Schwarz yield

$$\sum_{\substack{a,b \ge 1 \\ a+b \ge 3}} B_{M,a}(x_2) B_{N,b}(y_2)\,|\gamma_{a,b}| \;\le\; \frac{e^2}{k^3}\sum_{a,b} B_{M,a}(1/M) B_{N,b}(1/N)\sqrt{\alpha_{a,b}\beta_{a,b}} \;\le\; \frac{e^2}{k^3}\, R.$$

Finally, $B_{M,1}(x_2) B_{N,1}(y_2) = k^{-2}(1 - \frac{1}{kM})^{M-1}(1 - \frac{1}{kN})^{N-1} \ge e^{-2/k} k^{-2} > e^{-2} k^{-2}$ for all $M, N \ge 1$ and $k > 1$. Dividing yields $|\gamma_{1,1}| \le 4 e^2 C k^2 \varepsilon + \frac{e^4}{k} R$. Optimizing $k = \max\{2, (R/\varepsilon)^{1/3}\}$ gives the stated bound (if $R/\varepsilon \le 8$, then $k = 2$ gives $16 e^2 C\varepsilon + \frac{e^4}{2} R \le 16 e^2 C\varepsilon + e^4 \varepsilon^{1/3} R^{2/3}$ since $R^{1/3} \le 2\varepsilon^{1/3}$). The $M = 1$ bound follows identically on the univariate slice $f(1, y)$ at $y_2 = \frac{1}{kN}$ (boundary term $(1-y_2)^N f(1, 0)$ contributes $C\varepsilon$, total $2C\varepsilon$, and $B_{N,1}(y_2) > e^{-1} k^{-1}$). $\square$

### 6.2 Theorem 4 (`ASB-17`)

**Theorem 4 (`ASB-17`: Multiplicative Joint $(d, 1/\varepsilon)$ Lower Bound).**
*There exists a universal constant $c > 0$ such that for **all** $d \ge 2$ and **all** $\varepsilon \in (0, d^{-2}]$, any adaptive simulator $Q \in \mathrm{QC\text{-}CC}(M, N)$ achieving half-trace-distance error $\le \varepsilon$ on the full-control switch output $J_{\mathrm{state}}(\mathcal S_d[A, B])$ (probe $|\Phi_{2d}^+\rangle_{R_C R_T, P_C P_T}$; a fortiori half-diamond error $\le \varepsilon$) satisfies $M, N \ge 1$ and*

$$M \cdot N \;\ge\; c\,\frac{d}{\sqrt{\varepsilon}}, \qquad\text{hence}\qquad Q_\varepsilon(\mathcal S_d) \;\ge\; \Omega\!\left(\sqrt{d}\,\varepsilon^{-1/4}\right) \quad\text{and}\quad N \;\ge\; \Omega\!\left(\frac{d}{\sqrt{\varepsilon}}\right)\;\;(M = 1). \tag{11}$$

*This holds already when $A, B$ are restricted to **two-unitary mixtures** $(1-x)\mathrm{id}_d + x\mathrm{Ad}_U$ for $d = 2$ and all $d \ge 16$ (for $3 \le d \le 15$, either **four-unitary** pinched mixtures via Cheng Prop. S2.5, or general $\mathrm{CPTP}_d$).*

### Proof

Note $M, N \ge 1$ as in Theorem 3 since $\varepsilon \le d^{-2} < 1 - d^{-2}$.
- **Small dimensions $2 \le d < d_0 := 16$:** For $d = 2$, (11) is Theorem 1. For $3 \le d \le 15$, embed $\mathbb C^2 \hookrightarrow \mathbb C^d$ via the pinching lift of Theorem 1 Step 4 (producing 4-unitary mixtures; on the full probe $|\Phi_{2d}^+\rangle$, conditioning the target reference on $P_2$ inflates $\varepsilon$ to $\frac{d}{2}\varepsilon \le \frac{1}{2d} \le \frac{1}{6} < \frac{1}{2}$, and absorbing $d_0^{3/2}$ into $c$ gives (11)).
- **Odd $d \ge 17$:** Embedding the even dimension $d - 1 \hookrightarrow d$ via Cheng Prop. S2.5 inflates $\varepsilon$ on $|\Phi_{2d}^+\rangle$ to $\frac{d}{d-1}\varepsilon$ (and shifts $d \to d-1 = \Theta(d)$) using **4-unitary** mixtures. To preserve the strict **2-unitary** promise for odd $d \ge 17$, run Steps 1–5 directly using the odd-$d$ ensemble noted in Step 4 below.

Assume now $d \ge d_0 = 16$ is **even** (with the direct odd-$d$ modification in Step 4). Let $W = W_A + W_B \in \mathrm{Pos}(\mathbb C^{4 d^6})$ be the unnormalized Choi operator of $\bar Q_{1,1}$ on $(P_C, P_T, A_I, A_O, B_I, B_O, F_C, F_T)$ with $\operatorname{Tr}[W] = 2 d^3$.

**Step 1 (Support subspace $V_d$ and exact spectral gap $\gamma_0(d) = \Omega(1/d^2)$ for all $d \ge 16$).**
Let $V_d = V_0 + V_1 + V_2 + V_3 \subset \mathbb C^{4 d^6}$ ($\dim V_d = d^4 + 2d^2 + 1$) denote the four-path subspace (Cheng [arXiv:2611.10615](https://arxiv.org/abs/2611.10615), Eq. (35)):
- $V_0$: $|I\rangle\rangle_{P_C F_C} |I\rangle\rangle_{P_T F_T} |\zeta^{(0)}\rangle\rangle_{A_I A_O B_I B_O}$ ($\dim d^4$),
- $V_1$: $|I\rangle\rangle_{P_C F_C} |I\rangle\rangle_{P_T A_I} |I\rangle\rangle_{A_O F_T} |\zeta^{(b)}\rangle\rangle_{B_I B_O}$ ($\dim d^2$),
- $V_2$: $|I\rangle\rangle_{P_C F_C} |I\rangle\rangle_{P_T B_I} |I\rangle\rangle_{B_O F_T} |\zeta^{(c)}\rangle\rangle_{A_I A_O}$ ($\dim d^2$),
- $V_3$: $\operatorname{span}\{|S_d\rangle\rangle\}$ ($\dim 1$), where $|S_d\rangle\rangle := |00\rangle_{P_C F_C}|I\rangle\rangle_{P_T A_I}|I\rangle\rangle_{A_O B_I}|I\rangle\rangle_{B_O F_T} + |11\rangle_{P_C F_C}|I\rangle\rangle_{P_T B_I}|I\rangle\rangle_{B_O A_I}|I\rangle\rangle_{A_O F_T}$.

Define $\Omega_d := \mathbb E_{U, V \sim \mathrm{Haar}}[L(U, V)^\dagger \Pi_{H_d^{\mathrm{full}}(U, V)}^\perp L(U, V)]$, where $H_d^{\mathrm{full}}(U, V) \subset \mathbb C^{4d^2}$ is spanned by the four unit vectors $|\Phi_2^+\rangle|I\rangle$, $|\Phi_2^+\rangle|U\rangle$, $|\Phi_2^+\rangle|V\rangle$, $\frac{1}{\sqrt{2}}(|00\rangle|VU\rangle + |11\rangle|UV\rangle)$ (columns of $B$). In the unnormalized convention $\||U^*\rangle\rangle\| = \sqrt{d}$, $\mathbb E_U[|U^*\rangle\rangle\langle\langle U^*|] = \frac{1}{d} I_{d^2}$. On the off-diagonal control sector $\{p_c \ne f_c\}$, $\Pi_{H_d^{\mathrm{full}}}^\perp = I$, so $\Omega_d = d^{-2} I$. On $\{p_c = f_c\} \cong \mathbb C^{2 d^2}$, on the event $\mathcal E := \{\|G - I\|_{\mathrm{op}} \le 1/2\}$ (where $G = B^\dagger B$ satisfies $\Pr[\mathcal E^c] \le 48/d^2$ as in Theorem 3 Step 4), $\Pi_{H_d^{\mathrm{full}}} = B G^{-1} B^\dagger \preceq 2 B B^\dagger$, so everywhere

$$\Pi_{H_d^{\mathrm{full}}}^\perp \;\succeq\; I - 2 B B^\dagger - \mathbf 1_{\mathcal E^c}\, I.$$

Computing $\mathbb E_{U,V}[B B^\dagger \otimes |U^* V^*\rangle\rangle\langle\langle U^* V^*|]$ via exact 2nd-moment Weingarten integration (Li Eqs. (16)–(17) on diagonal blocks, and the exact 16-term Brauer expansion of $M_{01} := \mathbb E[|VU\rangle\langle UV|\otimes |U^* V^*\rangle\rangle\langle\langle U^* V^*|]$: the single $(u=2, v=2)$ term contributes $\frac{d^2}{(d^2-1)^2}|\Phi_{AB}\rangle\langle\Phi_{BA}|$, while the remaining 15 Brauer diagrams consist of **7 terms of operator norm $\frac{1}{(d^2-1)^2}$**, **6 terms of norm $\frac{1}{d(d^2-1)^2}$**, and **2 terms of norm $\frac{1}{d^2(d^2-1)^2}$**), we obtain

$$\mathbb E\!\big[B B^\dagger \otimes |U^* V^*\rangle\rangle\langle\langle U^* V^*|\big] \;=\; \frac{1}{d^2}\big(\Pi_{V_0} + \Pi_{V_1} + \Pi_{V_2} + \Pi_{V_3}\big) + R_{BB}, \qquad \|R_{BB}\|_{\mathrm{op}} = \mathrm{rem}_{BB}(d) = O(d^{-4}).$$

Sandwiching with $\Pi_{V_d}^\perp$ annihilates $\Pi_{V_0}, \Pi_{V_1}, \Pi_{V_2}, \Pi_{V_3}$ identically. For the bad-event term, in the unnormalized convention ($\operatorname{Tr} = d^2$),

$$\mathbb E_U\!\big[|U^*\rangle\rangle\langle\langle U^*|^{\otimes 2}\big] \;=\; \frac{2}{d(d+1)} P_{\mathrm{sym}}^{\otimes 2} + \frac{2}{d(d-1)} P_{\mathrm{anti}}^{\otimes 2} \;\preceq\; \frac{2}{d(d-1)}\, I_{d^4}.$$

Tensoring independent $U, V$ squares this bound, so decomposing any unit vector over an orthonormal basis of $PF$ and applying Cauchy–Schwarz yields $\mathbb E[\mathbf 1_{\mathcal E^c}|U^* V^*\rangle\rangle\langle\langle U^* V^*|] \preceq \sqrt{\frac{48}{d^2}}\cdot\frac{2}{d(d-1)} I = \frac{8\sqrt{3}}{d^2(d-1)} I$. Summing all exact remainder terms explicitly gives

$$d^2 \gamma_0(d) \;\ge\; 1 - \frac{8\sqrt{3}}{d - 1} - 2 d^2\,\mathrm{rem}_{BB}(d) \;\ge\; 0.01185 \;>\; 0 \qquad (\forall\,d \ge 16)$$

(reaching $0.2298$ at $d = 20$ and $0.5042$ at $d = 30$). Thus $\ker(\Omega_d) = V_d$ and $\gamma_0(d) = \Omega(d^{-2})$ for all $d \ge 16$. Since $J_{\bar Q_{1,1}[\mathrm{Ad}_U, \mathrm{Ad}_V]} = 2d\,\sigma_{1,1}$, positivity at $(x, y) = (1/M, 1/N)$ gives

$$\operatorname{Tr}[W_{\perp\perp}] \;=\; \operatorname{Tr}\!\big[\Pi_{V_d}^\perp (W_A + W_B)\Pi_{V_d}^\perp\big] \;\le\; \frac{2 d\, e^2\,\varepsilon}{\gamma_0(d)} \;=\; O(d^3\,\varepsilon). \tag{12}$$

**Step 2 (Generalized Cheng operators $L_A, L_B$ and Haar twirling).**
With $E_k := \Pi_k^{B_I} \otimes \Pi_k^{B_O}$ ($\Pi_k := |k\rangle\langle k|$), define on $P_C \otimes P_T \otimes A_I \otimes A_O \otimes B_I \otimes B_O$:

$$\begin{aligned}
L_A &\;:=\; -\frac{1}{(d-1)^2} \sum_{a=0}^{d-1} Z_{P_C} \otimes \Pi_a^{P_T} \otimes \Pi_a^{A_I} \otimes (I - \Pi_a)^{A_O} \otimes \Pi_a^{B_I} \otimes \left(\Pi_a - \frac{I}{d}\right)^{B_O}, \\
L_B &\;:=\; \frac{1}{2d(d-1)} \sum_{a \ne m} Z_{P_C} \otimes \Pi_a^{P_T} \otimes \Pi_a^{A_I} \otimes (\Pi_a - \Pi_m)^{A_O} \otimes (E_a - E_m)^{B_I B_O}.
\end{aligned}$$

Clearly $\operatorname{Tr}_{B_O} L_A = 0$ and $\operatorname{Tr}_{A_O} L_B = 0$, so $\operatorname{Tr}[(L_A \otimes I_F)W_A] = \operatorname{Tr}[(L_B \otimes I_F)W_B] = 0$ by causality. Direct basis contraction shows that **every** $|C\rangle\rangle = |C_0\rangle\rangle + |C_1\rangle\rangle + |C_2\rangle\rangle + e|S_d\rangle\rangle \in V_d$ obeys the exact identity

$$\langle\langle C | (L_A \otimes I_F) | C \rangle\rangle \;=\; \langle\langle C | (L_B \otimes I_F) | C \rangle\rangle \;=\; |e|^2 + \frac{2}{d}\operatorname{Re}\!\big(\bar e\, b(I_d)\big), \qquad b(I_d) \;:=\; \sum_{a=0}^{d-1} \zeta^{(b)}_{aa}. \tag{13}$$

Let $\bar L_o := \mathbb E_{U \sim \mathrm{Haar}}[\mathcal U(L_o)]$ ($o \in \{A, B\}$) be the Haar twirl under $\mathcal U(\cdot) = \operatorname{Ad}_{I_{P_C} \otimes U_{P_T} \otimes U^*_{A_I} \otimes U_{A_O} \otimes U^*_{B_I} \otimes U_{B_O}}(\cdot)$. Because $|S_d\rangle\rangle$ and $|I_d\rangle\rangle$ are invariant under this action, $\bar L_A, \bar L_B$ preserve **both** causal annihilation and (13). Decomposing $W_o = W_{o,VV} + W_{o,V\perp} + W_{o,\perp V} + W_{o,\perp\perp}$ (with $W_{o,VV} = \sum_\alpha |C_{o\alpha}\rangle\rangle\langle\langle C_{o\alpha}|$) and summing over $o \in \{A, B\}$ gives

$$\sum_{o,\alpha} |e_{o\alpha}|^2 \;=\; -\frac{2}{d}\operatorname{Re}\sum_{o,\alpha} \bar e_{o\alpha}\, b_{o\alpha}(I_d) \;-\; \sum_{o \in \{A, B\}} \operatorname{Tr}\!\big[(\bar L_o \otimes I_F)(W_{o,V\perp} + W_{o,\perp V} + W_{o,\perp\perp})\big]. \tag{14}$$

**Step 3 (Hölder trace bounds, $Z(\mathrm{SU}(d))$ center-charge bound on $(\perp,\perp)$, and Schur's lemma on $(V,\perp)$).**
For any $\mathrm{U}(d)$-invariant operator $X$, cyclicity and Haar invariance give $\operatorname{Tr}[\bar L_o^2 X] = \mathbb E_{U\sim\mathrm{Haar}}\operatorname{Tr}[L_o(I) L_o(U) X]$, where $L_o(U) := \mathcal U(L_o)$. Writing $P_{ab} := |U_{ab}|^2$, dropping negative terms, and applying Hölder's inequality $\mathbb E[\prod P_{a_i b_i}^{r_i}] \le \mathbb E[P_{00}^{\sum r_i}] = \frac{(\sum r_i)!}{d(d+1)\cdots(d + \sum r_i - 1)} \le \frac{(\sum r_i)!}{d^{\sum r_i}}$ yields explicit bounds on the reduced PSD operators $K_o^{(k)}$ ($k = 0, 1, 2$):
- $\operatorname{Tr}[K_A^{(0)}] = \operatorname{Tr}[\bar L_A^2] \le \frac{48}{d^2(d-1)^3} = O(d^{-5})$, $\quad\operatorname{Tr}[K_B^{(0)}] = \operatorname{Tr}[\bar L_B^2] \le \frac{300}{d^3(d-1)^2} = O(d^{-5})$;
- $\operatorname{Tr}[K_A^{(1)}] = \operatorname{Tr}[K_A^{(2)}] \le \frac{12}{d(d-1)^3} = O(d^{-4})$, $\quad\operatorname{Tr}[K_B^{(1)}] \le \frac{60}{d^2(d-1)^2} = O(d^{-4})$, $\quad\operatorname{Tr}[K_B^{(2)}] \le \frac{12}{d^2(d-1)^2} = O(d^{-4})$;
- $\langle\langle S_d|\bar L_A^2|S_d\rangle\rangle = \frac{2}{(d-1)d(d+2)} < \frac{2}{(d-1)^3} = O(d^{-3})$, $\quad\langle\langle S_d|\bar L_B^2|S_d\rangle\rangle \le \frac{15}{2d(d-1)^2} = O(d^{-3})$.

- **Tight $(\perp, \perp)$ bound via $Z(\mathrm{SU}(d))$ center charge (all $\varepsilon \le d^{-2}$):** Write $\bar L_o = Z_{P_C} \otimes \bar L_o'$, where $\bar L_o'$ is Hermitian on $P_T \otimes A_I \otimes A_O \otimes B_I \otimes B_O \cong (\mathbb C^d)^{\otimes 3} \otimes ((\mathbb C^d)^*)^{\otimes 2}$ and commutes with $U \otimes U^* \otimes U \otimes U^* \otimes U$ for all $U \in \mathrm{SU}(d)$. The central element $e^{2\pi i/d} I_d \in Z(\mathrm{SU}(d))$ acts as $e^{2\pi i(3 - 2)/d} = e^{2\pi i/d} \ne 1$ ($d \ge 2$), so every $\mathrm{SU}(d)$-irrep occurring in this space is nontrivial and has dimension **$\ge d$**. By Schur's lemma, every eigenvalue of $\bar L_o'$ has multiplicity $\ge d$, hence
  $$\|\bar L_o\|_{\mathrm{op}} \;=\; \|\bar L_o'\|_{\mathrm{op}} \;\le\; \sqrt{\frac{\operatorname{Tr}[\bar L_o'^2]}{d}} \;=\; \sqrt{\frac{\operatorname{Tr}[\bar L_o^2]}{2d}} \;=\; O(d^{-3}).$$
  *(This avoids the loose Frobenius bound $\|\bar L_o\|_F = O(d^{-2.5})$, which gave $O(\sqrt{d}\varepsilon)$ and failed on $(d^{-3}, d^{-2}]$.)* Combining with (12),
  $$\big|\operatorname{Tr}[(\bar L_o \otimes I_F) W_{o,\perp\perp}]\big| \;\le\; \|\bar L_o\|_{\mathrm{op}}\,\operatorname{Tr}[W_{o,\perp\perp}] \;=\; O(d^{-3} \cdot d^3 \varepsilon) \;=\; O(\varepsilon) \;\le\; O\!\left(\frac{\sqrt{\varepsilon}}{d}\right) \qquad (\forall\,\varepsilon \le d^{-2}).$$

- **Tight $(V, \perp)$ bound via oblique projections and Schur's lemma:** Let $Q_k : V_d \to V_k$ be the oblique projection along $\bigoplus_{j\ne k} V_j$. All 6 pairwise principal angles satisfy $\|\Pi_{V_i}\Pi_{V_j}\|_{\mathrm{op}} \le 1/d$ ($i \ne j$), so Gershgorin gives $\sum_{k=0}^3 \|v_k\|^2 \le \frac{1}{1 - 3/d}\|v\|^2 \le 4\|v\|^2$ for $d \ge 4$. By operator Cauchy–Schwarz, $W_{o,VV} \preceq 4\sum_{k=0}^3 W_o^{(k)}$ with $0 \preceq W_o^{(k)} = Q_k W_{o,VV} Q_k^\dagger \preceq W^{(k)}$; the reduced slot operators $Z_o^{(k)} \preceq Z^{(k)}$ satisfy $\operatorname{Tr}[Z^{(0)}] \le 4d^2$ and $\operatorname{Tr}[Z^{(1)}], \operatorname{Tr}[Z^{(2)}] \le 4d$. Note that on any isotypic block $I_{\dim\lambda} \otimes R_\lambda$ ($R_\lambda \succeq 0$, even with multiplicity $> 1$), $\|R_\lambda\|_{\mathrm{op}} \le \operatorname{Tr}[R_\lambda] = \operatorname{Tr}[K|_\lambda]/\dim\lambda$.
  - *$k = 1, 2$:* On $(\mathbb C^d)^* \otimes \mathbb C^d = \mathbf 1 \oplus \mathbf{adj}$, $\dim(\mathbf{adj}) = d^2 - 1$, so $\|K_o^{(1)}|_{\mathbf{adj}}\|_{\mathrm{op}} = O(d^{-6})$, contributing $O(d^{-6})\cdot O(d) = O(d^{-5})$. On the trivial line $|\Phi_d^+\rangle_{B_I B_O}$, evaluate $\mathbb E_U[L(U, I_d) W_{VV} L(U, I_d)^\dagger]$. Since $\mathbb E_U[\operatorname{Tr}(L(U, I_d) W L^\dagger)] = 2d$ and $\mathbb E_U[\operatorname{Tr}(L(U, I_d) W_{\perp\perp} L^\dagger)] \le \operatorname{Tr}[W_{\perp\perp}] = O(d^3\varepsilon) = O(d)$ (for $\varepsilon \le d^{-2}$), decomposing $|C_\alpha\rangle\rangle$ under $L(U, I_d)$ isolates coefficients $\ell_{0,\alpha}(U, I_d) + c_\alpha(U)$ along $|I\rangle$ and $b_\alpha(I_d) + e_\alpha$ along $|U\rangle$, yielding $\mathbb E_U\sum_\alpha |\ell_{0,\alpha}(U, I_d) + c_\alpha(U)|^2 = O(1)$ and $\sum_\alpha |b_\alpha(I_d) + e_\alpha|^2 = O(1)$. By triangle inequality and $\sum_\alpha |e_\alpha|^2 \le 4 \operatorname{Tr}[W]/d^3 = O(1)$, we obtain $\sum_\alpha |b_\alpha(I_d)|^2 = O(1)$, hence $\operatorname{Tr}[\Pi_\Phi Z^{(1)}] = \frac{1}{d}\sum_\alpha |b_\alpha(I_d)|^2 = O(1/d)$, contributing $O(d^{-4})\cdot O(1/d) = O(d^{-5})$. Symmetrically for $k = 2$ via $(I_d, V)$ (and $K_A^{(2)}|\Phi_{A_I A_O}\rangle = 0$ identically via $\Pi_a(I-\Pi_a) = 0$).
  - *$k = 0$:* On $\mathrm{End}(\mathbb C^d)^{\otimes 2} = (\mathbf 1 \oplus \mathbf{adj})^{\otimes 2}$, every nontrivial $\mathrm{SU}(d)$-irrep has dimension $\ge d^2 - 1$ (for all $d \ge 2$), so $\|K_o^{(0)}|_{\mathbf 1^\perp}\|_{\mathrm{op}} = O(d^{-7})$, contributing $O(d^{-7})\cdot O(d^2) = O(d^{-5})$. The 2-dim trivial sector is spanned by $|\tau_1\rangle = |\Phi_{A_I A_O}\Phi_{B_I B_O}\rangle$ and $|\tau_2\rangle = |\Phi_{A_I B_O}\Phi_{B_I A_O}\rangle$ ($\langle\tau_1|\tau_2\rangle = 1/d \implies \Pi_{\mathbf 1} \preceq 2(|\tau_1\rangle\langle\tau_1| + |\tau_2\rangle\langle\tau_2|)$). $K_A^{(0)}$ annihilates both $|\tau_1\rangle$ and $|\tau_2\rangle$ identically (since $A_O$ carries $I - \Pi_a$ while both $A_I, B_I$ carry $\Pi_a$). For $K_B^{(0)}$, triangle inequality with $\mathbb E_U\sum_\alpha |c_\alpha(U)|^2 = \frac{1}{d}\operatorname{Tr}[Z^{(2)}] = O(1)$ on $(U, I_d)$ gives $\langle\tau_1|Z^{(0)}|\tau_1\rangle \le \mathbb E_U\sum_\alpha |\ell_{0,\alpha}(U, I_d)|^2 = O(1)$; similarly on $(U, U^\dagger)$, using Li Eq. (16) ($\Pi_{\tau_2} \preceq \mathbb E_U[|U^* \otimes U^\top\rangle\rangle\langle\langle U^* \otimes U^\top|] \preceq I_{d^4}$) and $\mathbb E_U\sum_\alpha |b_\alpha(U^\dagger)|^2 = \frac{1}{d}\operatorname{Tr}[Z^{(1)}] = O(1)$, $\sum|e_\alpha|^2 = O(1)$ gives $\langle\tau_2|Z^{(0)}|\tau_2\rangle \le \mathbb E_U\sum_\alpha |\ell_{0,\alpha}(U, U^\dagger)|^2 = O(1)$ (for $\varepsilon \le d^{-2}$), contributing $O(d^{-5})\cdot O(1) = O(d^{-5})$.
  - *$k = 3$:* Contributes $O(d^{-3})\sum_\alpha |e_{o\alpha}|^2$.

  By Cauchy–Schwarz against $\operatorname{Tr}[W_{\perp\perp}] = O(d^3\varepsilon)$,
  $$\big|\operatorname{Tr}\!\big[(\bar L_o \otimes I_F)(W_{o,V\perp} + W_{o,\perp V})\big]\big| \;\le\; O\!\left(\sqrt{\big(d^{-5} + d^{-3}\textstyle\sum|e|^2\big)\cdot d^3\varepsilon}\right) \;=\; O\!\left(\frac{\sqrt{\varepsilon}}{d} + \sqrt{\varepsilon\textstyle\sum|e|^2}\right). \tag{15}$$

**Step 4 (Probability-1 orthogonal phase-shift ensemble + CS–Bernstein on $\frac{2}{d}\operatorname{Re}\sum \bar e b(I_d)$).**
For even $d \ge 16$, set $V_+ := \mathrm{diag}(e^{i\pi/3}, e^{-i\pi/3}, \dots, e^{i\pi/3}, e^{-i\pi/3})$ ($\operatorname{Tr}(V_+) = d/2$). Sample $R \sim \mathrm{Haar}(\mathrm{U}(d))$, independent uniform phases $\theta_0, \dots, \theta_{d-1} \in [0, 2\pi)$, and a uniform odd shift $s \in \{1, 3, \dots, d-1\}$, and put $P := \mathrm{diag}(e^{i\theta}) X_{\mathrm{shift}}^s$,

$$V \;:=\; R V_+ R^\dagger, \qquad U \;:=\; R P R^\dagger.$$

Then $\mathbb E_R[V] = \frac{1}{2} I_d$, and for **every single realization** (zero bad event!):
- $\langle I|U\rangle = \langle V|U\rangle = \langle I|VU\rangle = \langle V|VU\rangle = 0$ (off-diagonal vs. diagonal);
- $\langle U|VU\rangle = \frac{1}{2}$ and $\operatorname{Tr}([U, V]^\dagger [U, V]) = 3d$, so $\||[U, V]\rangle\| = \sqrt{3}$;
- $|\tilde u\rangle := |U\rangle - \frac{1}{2}|VU\rangle$ has $\|\tilde u\| = \frac{\sqrt{3}}{2}$, $\langle\tilde u|I\rangle = \langle\tilde u|V\rangle = \langle\tilde u|VU\rangle = 0$, and $\langle\tilde u|U\rangle = \frac{3}{4}$.

*(Direct odd-$d \ge 17$ modification preserving the 2-unitary promise: take $V_+ := \mathrm{diag}(e^{i\pi/3}, e^{-i\pi/3}, \dots, 1)$ with $\operatorname{Tr}(V_+) = \frac{d+1}{2}$ and uniform nonzero shift $s \in \{1, \dots, d-1\}$. All off-diagonal inner products remain identically $0$, $\mathbb E_{\theta,s}[|P^*\rangle\rangle\langle\langle P^*|] \preceq \frac{1}{d-1} I$, and $\frac{1}{d-1}\sum_{s=1}^{d-1} d^{-1}\operatorname{Tr}([P, V_+]^\dagger[P, V_+]) = \frac{3}{2} + O(d^{-1}) = \Theta(1)$.)*

Set $\Delta := (\langle 11| - \langle 00|)_{P_C F_C} \otimes I_{P_T F_T}$ ($\Delta\Delta^\dagger = 2 I_{d^2}$) and $\Delta_0 := \langle 00|_{P_C F_C} \otimes I_{P_T F_T}$, and form the **rank-1** test operator on $\mathbb C^{4 d^2}$:

$$M_{\mathrm{test}}(U, V) \;:=\; |u\rangle\langle v|, \qquad |u\rangle \;:=\; \Delta^\dagger |[U, V]\rangle, \qquad |v\rangle \;:=\; \Delta_0^\dagger |\tilde u\rangle.$$

Notice the exact norms **$\|u\| = \sqrt{2} \cdot \sqrt{3} = \sqrt{6}$** (since $\Delta\Delta^\dagger = 2 I_{d^2}$) and $\|v\| = \frac{\sqrt{3}}{2}$, so $\|M_{\mathrm{test}}\|_{\mathrm{op}} = \|u\|\|v\| = \frac{3}{\sqrt{2}}$.
- **Exact vanishing on the target switch:** $\Delta$ annihilates $(I,I), (U,I), (I,V)$ and $\langle\tilde u|VU\rangle = 0$, so $\operatorname{Tr}[M_{\mathrm{test}}(U, V)\,\sigma_S(x, y)] = 0$ identically for all $(x, y) \in [0, 1]^2$ and every $(U, V)$. Hence $f(x, y) := \mathbb E_{R,\theta,s}[\operatorname{Tr}(M_{\mathrm{test}}\sigma_Q(x, y))]$ obeys $|f(x, y)| \le 2\|M_{\mathrm{test}}\|_{\mathrm{op}}\,\varepsilon = 3\sqrt{2}\,\varepsilon$ on $[0, 1]^2$ (so Lemma 6.1 applies with $C := 3\sqrt{2}$).
- **Exact expectation on $\sigma_{VV} := \frac{1}{2d} L(U, V) W_{VV} L(U, V)^\dagger$:** Direct contraction (Cheng Eq. (47)) gives
  $$\mathbb E_{R,\theta,s}\operatorname{Tr}\!\big[M_{\mathrm{test}}(U, V)\,\sigma_{VV}\big] \;=\; \frac{9}{8}\,\mathbb E_R\!\sum_{o,\alpha}\bar e_{o\alpha} b_{o\alpha}(V) \;=\; \frac{9}{16}\sum_{o,\alpha}\bar e_{o\alpha} b_{o\alpha}(I_d).$$
- **Bounding $\sigma_{1,1} - \sigma_{VV} = \sigma_{V\perp} + \sigma_{\perp V} + \sigma_{\perp\perp}$:** Averaging over $(\theta, s)$ first yields $\mathbb E_{\theta,s}[|P^*\rangle\rangle\langle\langle P^*|] = \frac{2}{d}\sum_{k-l\text{ odd}}|k,l\rangle\langle k,l| \preceq \frac{2}{d} I_{A_I A_O}$ (independent of $R$), and $\mathbb E_R[|V^*\rangle\rangle\langle\langle V^*|] = \frac{1}{4}|I\rangle\rangle\langle\langle I| + \frac{3d/4}{d^2-1}(I - \Pi_\Phi) \preceq \frac{1}{4}|I\rangle\rangle\langle\langle I| + \frac{1}{d} I_{B_I B_O}$. For the $|I\rangle\rangle\langle\langle I|$ part paired with $|u\rangle$, notice **$\Delta L(U', I_d)\Pi_{V_d} = 0$ identically**, $\bar Q_{1,1}[\mathrm{Ad}_{U'}, \mathrm{id}_d] = \bar Q_{1,0}[\mathrm{Ad}_{U'}]$, and $\Delta \sigma_S(x, 0)\Delta^\dagger = 0$, so positivity at $x = 1/M$ yields $\mathbb E_{U'}\operatorname{Tr}[\Delta L(U', I_d) W_{\perp\perp} L^\dagger \Delta^\dagger]/(2d) \le 2 e\varepsilon$; combined with the $\frac{1}{d} I_{B_I B_O}$ piece ($\frac{2}{d}\cdot\frac{1}{d}\cdot\frac{\operatorname{Tr}[W_{\perp\perp}]}{2d} = O(\varepsilon)$), we get **$\mathbb E\langle u|\sigma_{\perp\perp}|u\rangle = O(\varepsilon)$**. Meanwhile, $|v\rangle$ only gets $\mathbb E\langle v|\sigma_{\perp\perp}|v\rangle \le O(\frac{1}{d}\cdot d^3\varepsilon) = O(d^2\varepsilon)$ (from $\frac{1}{4}|I\rangle\rangle\langle\langle I|$), which **still suffices** after multiplying by $\frac{2}{d}$ (using $\mathbb E\langle v|\sigma_{VV}|v\rangle = O(1 + d^2\varepsilon) = O(1)$ for $\varepsilon \le d^{-2}$, and $\mathbb E\langle u|\sigma_{VV}|u\rangle = \frac{9}{2}\sum|e|^2$):
  1. $\frac{2}{d}|\mathbb E\langle v|\sigma_{\perp\perp}|u\rangle| \le \frac{2}{d}\sqrt{O(d^2\varepsilon)\cdot O(\varepsilon)} = O(\varepsilon)$;
  2. $\frac{2}{d}|\mathbb E\langle v|\sigma_{V\perp}|u\rangle| \le \frac{2}{d}\sqrt{O(1)\cdot O(\varepsilon)} = O(\sqrt{\varepsilon}/d)$;
  3. $\frac{2}{d}|\mathbb E\langle v|\sigma_{\perp V}|u\rangle| \le \frac{2}{d}\sqrt{O(d^2\varepsilon)\cdot \frac{9}{2}\sum|e|^2} = O(\sqrt{\varepsilon\sum|e|^2})$.
- **Bounding $\gamma_{1,1} := \mathbb E_{R,\theta,s}\langle v|\sigma_{1,1}|u\rangle$ via Lemma 6.1 (CS–Bernstein!):** On the target switch, direct evaluation gives $\mathbb E\langle u|\sigma_S(x, y)|u\rangle = \frac{9}{2} xy$ ($0 \preceq |u\rangle\langle u| \preceq 6 I$) and $\mathbb E\langle v|\sigma_S(x, y)|v\rangle = \frac{9}{32} x(1-y)$ ($0 \preceq |v\rangle\langle v| \preceq \frac{3}{4} I$). Thus at $(x, y) = (1/M, 1/N)$,
  $$A_1 \;\le\; \frac{9}{2 MN} + 6\varepsilon, \qquad B_1 \;\le\; \frac{9}{32 M} + \frac{3}{4}\varepsilon.$$
  Applying Lemma 6.1 with $C = 3\sqrt{2}$ (remembering $|f(x,y)| \le 2\|M_{\mathrm{test}}\|_{\mathrm{op}}\varepsilon = 3\sqrt{2}\varepsilon$):
  $$|\gamma_{1,1}| \;\le\; O\!\big(\varepsilon^{1/3}(A_1 B_1)^{1/3} + \varepsilon\big) \;\le\; O\!\Big(\varepsilon^{1/3}(M^2 N)^{-1/3} + \varepsilon^{2/3}(MN)^{-1/3} + \varepsilon^{2/3} M^{-1/3} + \varepsilon\Big).$$
  Both intermediate cross terms $\varepsilon^{2/3}(MN)^{-1/3}$ and $\varepsilon^{2/3} M^{-1/3}$ are at most $\varepsilon^{2/3} \le \sqrt{\varepsilon}$ (since $\varepsilon \le 1, M, N \ge 1$), and $M^2 N \ge MN$, so dividing by $d$ yields
  $$\frac{2}{d}\left|\operatorname{Re}\sum_{o,\alpha}\bar e_{o\alpha} b_{o\alpha}(I_d)\right| \;\le\; O\!\left(\frac{\sqrt{\varepsilon}}{d} + \sqrt{\varepsilon\textstyle\sum|e|^2} + \varepsilon + \frac{\varepsilon^{1/3}}{d(MN)^{1/3}}\right). \tag{16}$$
  *(For $M = 1$ directly, Lemma 6.1's univariate slice yields $|\gamma_{1,1}| \le O(\sqrt{\varepsilon}\, N^{-1/4} + \varepsilon^{3/4} + \varepsilon) = O(\sqrt{\varepsilon})$, so $\frac{2}{d}|\gamma_{1,1}| = O(\sqrt{\varepsilon}/d)$ directly.)*

**Step 5 (Concluding).**
Insert (15), (16), and the $O(\varepsilon)$ bound on $(\perp, \perp)$ into (14), and absorb $O(\sqrt{\varepsilon\sum|e|^2})$ via AM–GM ($C'\sqrt{\varepsilon S} \le \frac{1}{2} S + \frac{C'^2}{2}\varepsilon$) to get $\sum|e|^2 \le O(\frac{\sqrt{\varepsilon}}{d} + \varepsilon + \frac{\varepsilon^{1/3}}{d(MN)^{1/3}})$. On the other hand, applying Lemma 5.1 to the nonnegative phase-shift polynomial $\frac{1}{6}\mathbb E_{R,\theta,s}\langle u|\sigma_Q(x, y)|u\rangle$ (since $0 \preceq \frac{1}{6}|u\rangle\langle u| \preceq I$, $\frac{1}{6}\mathbb E\langle u|\sigma_S(x, y)|u\rangle = \frac{3}{4} xy$, $\frac{1}{6}\mathbb E\langle u|\sigma_{VV}|u\rangle = \frac{3}{4}\sum|e|^2$, and $\mathbb E\langle u|\sigma_{\perp\perp}|u\rangle = O(\varepsilon)$) gives $\sum|e|^2 \ge \frac{1}{4MN} - O(\varepsilon)$ (and likewise via $\frac{1}{2}\mathbb E_{\mathrm{Haar}}\operatorname{Tr}[\Delta\sigma_Q\Delta^\dagger]$ plus $\operatorname{Tr}[W_{\perp\perp}] = O(d^3\varepsilon)$). Therefore,

$$\frac{1}{MN} \;\le\; O\!\left(\frac{\sqrt{\varepsilon}}{d} + \varepsilon + \frac{\varepsilon^{1/3}}{d(MN)^{1/3}}\right).$$

Rearranging each term individually yields

$$M \cdot N \;\ge\; \Omega\!\left(\min\!\left(\frac{d}{\sqrt{\varepsilon}},\; \frac{1}{\varepsilon},\; \frac{d^{3/2}}{\sqrt{\varepsilon}}\right)\right) \;=\; \Omega\!\left(\frac{d}{\sqrt{\varepsilon}}\right) \qquad \forall\,\varepsilon \in (0, d^{-2}],$$

since $\varepsilon \le d^{-2} \implies \frac{1}{\varepsilon} \ge \frac{d}{\sqrt{\varepsilon}}$ and $d^{3/2} \ge d$. $\square$

---

<a id="7-exact-dilution-barriers"></a>
## 7. Exact Dilution Barriers (Single-Pair, $K$-Port pPBT, and Constant-Order $(a, b)$)

The four results below establish that our single-pair bounds `ASB-14` ($MN = \Omega(\varepsilon^{-1/2})$ at $d = 2$) and `ASB-17` ($MN = \Omega(d/\sqrt{\varepsilon})$ for $\varepsilon \le d^{-2}$) are **order-optimal** within the $(1, 1)$ and constant-order $(a, b)$ diluted-switch paradigms, and determine how many simultaneously active ports $K$ are required to beat $N = \Omega(d/\sqrt{\varepsilon})$.

### 7.1 Weak-Bell-Measurement $(1, 1)$ Simulator (All $d \ge 2$)

**Proposition 7.1 (Weak-Bell $(1, 1)$ Simulator of $R_{\lambda,\mu}$).**
*Let $d \ge 2$, $\lambda \in [0, 1]$, and $0 \le \mu \le d^{-2}$. Put $\alpha := 1 - \sqrt{1 - d^2\mu} = \frac{d^2\mu}{2} + \frac{d^4\mu^2}{8} + \cdots$. There exists an explicit $(1, 1)$ definite-order circuit $C$ ($B$ called before $A$) making at most $1$ call to $A$ and $1$ call to $B$ such that for **every** $(A, B) \in \mathrm{CPTP}_d^2$,*

$$\frac{1}{2}\big\|C[A, B] - R_{\lambda,\mu}[A, B]\big\|_\diamond \;\le\; \lambda\,\frac{\alpha^2}{d^2}\!\left(1 - \frac{1}{d^2}\right) \;=\; \frac{d^2 - 1}{4}\,\lambda\mu^2 + O(d^4\lambda\mu^3)$$

*(with uniform remainder $\le \frac{3}{4} d^4\lambda\mu^3$ on $[0, d^{-2}]$). By swapping $A \leftrightarrow B$, whenever $\min(\lambda, \mu) \le d^{-2}$, the error is at most $\frac{d^2-1}{4}\lambda\mu\min(\lambda,\mu) + O(d^4\lambda\mu\min(\lambda,\mu)^2)$.*

*Proof.* First build a $1 \to 1$ channel simulator $\tilde B_\mu$ of $B_\mu = (1-\mu)\mathrm{id}_d + \mu B$: prepare $|\Phi_d^+\rangle_{B_I B_O}$ and apply $B$ to $B_O$ to obtain $J_{\mathrm{state}}(B)$ ($\operatorname{Tr}_{B_O} J_{\mathrm{state}}(B) = I_{B_I}/d$). Given input $\rho_X$, execute the binary instrument on $X B_I$ ($\epsilon := d^2\mu \in [0, 1]$):

$$K_1 := \sqrt{\epsilon}\,\Pi^{\Phi^+}_{X B_I} \quad(\text{output } B_O), \qquad K_0 := \sqrt{I - \epsilon\,\Pi^{\Phi^+}_{X B_I}} = I - \alpha\,\Pi^{\Phi^+}_{X B_I} \quad(\text{output } X).$$

- On outcome $1$, gate teleportation yields exact $\frac{\epsilon}{d^2} B(\rho) = \mu B(\rho)$.
- On outcome $0$, tracing out $B_O$ leaves $\rho_X \otimes (I_{B_I}/d)$. Using $\operatorname{Tr}_{B_I}[\Pi^{\Phi^+}(\rho\otimes I)] = \rho/d$, $\operatorname{Tr}_{B_I}[\Pi^{\Phi^+}(\rho\otimes I)\Pi^{\Phi^+}] = \operatorname{Tr}(\rho)I/d^2$, and $2\alpha - \alpha^2 = \epsilon = d^2\mu$,
  $$\mathcal E_0(\rho) \;=\; \left(1 - \frac{2\alpha}{d^2}\right)\rho + \frac{\alpha^2}{d^2}\,\Omega(\rho) \;=\; (1 - \mu)\rho + \frac{\alpha^2}{d^2}\big(\Omega(\rho) - \rho\big),$$
  where $\Omega(\rho) := \operatorname{Tr}(\rho) I_d/d$. Thus $\tilde B_\mu - B_\mu = \frac{\alpha^2}{d^2}(\Omega - \mathrm{id}_d)$, whose exact half-diamond norm is $\frac{\alpha^2}{d^2}(1 - d^{-2})$.

Now build $C[A, B]$: flip a coin with probability $\lambda$. With prob. $1 - \lambda$, implement $\mathcal S_d[\mathrm{id}_d, B_\mu] = \mathrm{id}_C \otimes B_\mu$ **exactly** (call $B$ w.p. $\mu$, else do nothing). With prob. $\lambda$, prepare $J_{\mathrm{state}}(B)$ using $1$ call to $B$, and wrap a fixed unitary dilation $W_{\tilde B_\mu}$ of $\tilde B_\mu$ coherently on $|1\rangle_C$ before $A$ and on $|0\rangle_C$ after $A$ around $1$ call to $A$, implementing $\mathcal S_d[A, \tilde B_\mu]$ identically. By diamond-norm contractivity of the 1-slot superchannel $\mathcal S_d[A, \cdot]$, $\frac{1}{2}\|C[A, B] - R_{\lambda,\mu}[A, B]\|_\diamond \le \frac{\lambda}{2}\|\tilde B_\mu - B_\mu\|_\diamond = \lambda\frac{\alpha^2}{d^2}(1 - d^{-2})$. $\square$

*Tightness consequences:*
1. At $\lambda = 1, \mu = 1/N$ ($N \ge d^2$), Proposition 7.1 gives $\varepsilon = \Theta(d^2 / N^2)$, i.e. $N = \Theta(d/\sqrt{\varepsilon})$ for $\varepsilon \le \frac{1}{4d^2}$ — **simultaneously matching** (12) ($\operatorname{Tr}[W_{\perp\perp}] = \Theta(d^3\varepsilon)$), (15) ($\Theta(\sqrt{\varepsilon}/d)$), and Theorem 4 (`ASB-17`)! Thus **$\delta_{\mathrm{full}}(1, \mu) = \Theta(d^2\mu^2)$ is tight in both $d$ and $\mu$**, and no $(1, 1)$ dilution proof can push $M = 1$ past $d/\sqrt{\varepsilon}$.
2. Comparing naive Markov error (2) against Proposition 7.1 (requiring $q \ge d^2$ so $\mu = 1/q \le d^{-2}$): for $M = 1$, $O(q\varepsilon)$ vs $\frac{d^2-1}{4q^2}$ caps $q$ at $O(d^{2/3}/\varepsilon^{1/3})$; for symmetric $M = N = q$, $O(q^2\varepsilon)$ vs $\frac{d^2-1}{4q^3}$ gives $q^5 \sim d^2/\varepsilon$, capping $q$ at **$O(d^{2/5}/\varepsilon^{1/5})$**.

### 7.2 Weak $K$-Port pPBT Simulator (Repaired Constant)

Define the **$K$-unitary $(1, K)$ diluted switch** $R_{1,\mu}^{(1,K)}[A; B_1, \dots, B_K] := \mathcal S_d\big[A,\; (1 - K\mu)\mathrm{id}_d + \mu\sum_{j=1}^K B_j\big]$ for $\mu \in [0, 1/K]$, with total non-identity weight $y := K\mu$.

**Proposition 7.2 (Weak $K$-Port pPBT Ceiling — Repaired).**
*For all $d \ge 2$, $K \ge 1$, and $y \in [0, p_d^*(K))$ where $p_d^*(K) = \frac{K}{K + d^2 - 1}$ is the optimal symmetric $K$-port probabilistic PBT success probability (Ishizaka–Hiroshima 2009; Studziński et al. 2017, [arXiv:1612.09260](https://arxiv.org/abs/1612.09260)), set $\gamma := y / p_d^*(K) \in [0, 1)$. There exists a one-sided fixed-order circuit $\mathcal P_{1,K} \in \mathrm{QC\text{-}CC}(1, K)$ simulating $R_{1,\mu}^{(1,K)}[A; B_1, \dots, B_K]$ with worst-case half-diamond error*

$$\frac{1}{2}\big\|\mathcal P_{1,K}[A; B_1,\dots,B_K] - R_{1,\mu}^{(1,K)}[A; B_1,\dots,B_K]\big\|_\diamond \;\le\; \frac{y^2(d^2 - 1)}{4 K (1 - \gamma)^{3/2}}.$$

*In particular, the asymptotic leading constant as $\gamma \to 0$ is **$\frac{1}{4}$**, and for all $\gamma \le 1/2$ the error is strictly less than $\frac{y^2(d^2-1)}{2K}$ (for projector $E_{\mathrm{succ}}$, e.g. $K = 1$, the exact error is $\frac{y^2(d^2-1)}{K(1+\sqrt{1-\gamma})^2}$, which exceeds the naive $\frac{y^2(d^2-1)}{4K}$ for every $\gamma > 0$). At $\mu = 1/N$ ($y = K/N$, $N \ge 2(K + d^2 - 1)$), the error is $\Theta(K d^2 / N^2)$:*
- *$K = 1 \implies N = \Theta(d/\sqrt{\varepsilon})$; $\quad K = d \implies N = \Theta(d^{3/2}/\sqrt{\varepsilon})$; $\quad K = d^2 \implies N = \Theta(d^2/\sqrt{\varepsilon})$.*

*Proof.* Prepare the optimal $\mathrm{U}(d)$-covariant $K$-port pPBT resource state $|\Psi_K\rangle_{A^K B^K}$ (with $\sigma_A := \operatorname{Tr}_{B^K}|\Psi_K\rangle\langle\Psi_K|$), apply a uniformly random permutation of $B_1, \dots, B_K$ to ports $B^K$, and let $\{E_1, \dots, E_K, E_{\mathrm{fail}}\}$ be the optimal covariant pPBT POVM ($E_{\mathrm{succ}} := \sum_{j=1}^K E_j$, $0 \preceq E_{\mathrm{succ}} \preceq I$, $\operatorname{Tr}[E_{\mathrm{succ}}(\rho \otimes \sigma_A)] = p := p_d^*(K)$ for every state $\rho$). Form the $K \to 1$ channel simulator $\tilde B_{\vec\mu}$ using Kraus operators $M_j := \sqrt{\gamma}\,E_j^{1/2}$ ($j \in [K]$, outputting port $B_j$) and $M_0 := (I - \gamma E_{\mathrm{succ}})^{1/2} =: I - \Delta$ (outputting $T$). Outcomes $j \in [K]$ reproduce exact $\mu\sum_j B_j(\rho)$. On outcome $0$, using $2\Delta = \gamma E_{\mathrm{succ}} + \Delta^2$ and $\mathrm{U}(d)$-covariance,

$$\mathcal E_0(\rho) \;=\; \operatorname{Tr}_A\!\big[(I - \Delta)(\rho \otimes \sigma_A)(I - \Delta)\big] \;=\; (1 - y - q)\,\rho + \mathcal F(\rho),$$

where $q := \operatorname{Tr}[\Delta^2(\frac{I_d}{d}\otimes \sigma_A)]$ and $\mathcal F(\rho) := \operatorname{Tr}_A[\Delta(\rho\otimes\sigma_A)\Delta]$ is a $\mathrm{U}(d)$-covariant CP map of trace $q$ (hence depolarizing). Thus $\tilde B_{\vec\mu} - B_{\vec\mu}$ is a scalar multiple of $\Omega - \mathrm{id}_d$, and letting $u \in [0, 1]$ denote a random eigenvalue of $E_{\mathrm{succ}}$ under the probability measure $\operatorname{Tr}[\cdot(\frac{I_d}{d}\otimes\sigma_A)]$ ($\mathbb E[u] = p$) and $c := 1 - \sqrt{1 - \gamma}$:

$$\frac{1}{2}\|\tilde B_{\vec\mu} - B_{\vec\mu}\|_\diamond \;=\; q - \langle\Phi_d^+|J_{\mathrm{state}}(\mathcal F)|\Phi_d^+\rangle \;\le\; \mathbb E[\Delta^2] - (\mathbb E[\Delta])^2 \;\le\; c^2 p - (1 - \sqrt{1 - \gamma p})^2,$$

where the first inequality uses $\langle\Phi_d^+|J_{\mathrm{state}}(\mathcal F)|\Phi_d^+\rangle \ge |\operatorname{Tr}[\Delta(\frac{I_d}{d}\otimes\sigma_A)]|^2$ by Cauchy–Schwarz, and the second uses convexity of both $u \mapsto (1 - \sqrt{1 - \gamma u})^2$ (upper bound by secant $c^2 u$) and $u \mapsto 1 - \sqrt{1 - \gamma u}$ (Jensen's lower bound) on $[0, 1]$. For $f(p) := (1 - \sqrt{1 - \gamma p})^2$ ($f(0) = 0$, $f(1) = c^2$, $f''(p) = \frac{\gamma^2}{2(1-\gamma p)^{3/2}}$), the linear-interpolation remainder theorem gives $c^2 p - f(p) = \frac{1}{2} f''(\xi)\, p(1 - p) \le \frac{\gamma^2}{4(1-\gamma)^{3/2}} p(1-p) = \frac{y^2(1-p)}{4p(1-\gamma)^{3/2}} = \frac{y^2(d^2-1)}{4K(1-\gamma)^{3/2}}$. Wrapping a unitary dilation of $\tilde B_{\vec\mu}$ around $A$ and applying contractivity of $\mathcal S_d[A, \cdot]$ completes the proof. $\square$

### 7.3 Exact Quadratic Robustness of $T_{\lambda,\mu}$ and $R_{\lambda,\mu}$ at $d = 2$

At $d = 2$, no dual witness can decouple the $\Theta(1)$ bypass block $V_0$ from $V^\perp$ ($\max|F(D_3)| = 8.12\times 10^{-16}$). By duality, Proposition 7.1's $O(\lambda\mu\min(\lambda,\mu)) = O(\lambda^3)$ bound improves to exact $\Theta(\lambda^2\mu^2)$.

**Theorem 5 (Sharp $(1, 1)$ Diluted-Switch Barrier at $d = 2$).**
*For qubits ($d = 2$) and all $(\lambda, \mu) \in [0, 1]^2$ with $\max(\lambda, \mu) \le 1/2$, there exist explicit strictly PSD Choi operators forming an **input-independent 50/50 convex mixture** of one fixed $A \to B$ comb and one fixed $B \to A$ comb such that for **every** pair $(A, B) \in \mathrm{CPTP}_2^2$:*
1. *(Fixed control $|+\rangle$, $128\times 128$):* $(C_{A\prec B} + C_{B\prec A})[A, B] = (1 - \eta_+)\,T_{\lambda,\mu}[A, B] + \eta_+\,\mathcal D_{P_T \to F_C F_T}$, with exact Schur-complement limit
   $$\lim_{\lambda, \mu \to 0^+} \frac{\eta_+(\lambda, \mu)}{\lambda^2 \mu^2} \;=\; \mathbf{4.4119} \qquad (\text{exact float: } 4.411899).$$
2. *(Full control input $P_C$, $256\times 256$):* $(W_{A\prec B} + W_{B\prec A})[A, B] = (1 - \eta_{\mathrm{full}})\,R_{\lambda,\mu}[A, B] + \eta_{\mathrm{full}}\,\mathcal D_{\mathrm{ctrl\text{-}diag}}$, where $\mathcal D_{\mathrm{ctrl\text{-}diag}}(\rho) = \sum_{c=0}^1 |c\rangle\langle c|_{F_C} \otimes \operatorname{Tr}_{P_T}[\langle c|\rho|c\rangle_{P_C}]\frac{I_2}{2}$, with exact Schur-complement limit
   $$\lim_{\lambda, \mu \to 0^+} \frac{\eta_{\mathrm{full}}(\lambda, \mu)}{\lambda^2 \mu^2} \;=\; \mathbf{20.0199} \qquad (\text{exact float: } 20.019908).$$

*Combining with the high-$\lambda/\mu$ mixture patch below and Theorem 1 gives uniform scaling across **all** $(\lambda, \mu) \in [0, 1]^2$:*

$$\delta_+(\lambda, \mu) \;=\; \Theta(\lambda^2 \mu^2), \qquad \delta_{\mathrm{full}}(\lambda, \mu) \;=\; \Theta(\lambda^2 \mu^2).$$

*(Rigorous-arithmetic note: The fixed linear systems for $(\Delta C_{AB}, \Delta C_{BA})$ below are defined over $\mathbb Q$ and solved numerically to residual $\le 5\times 10^{-15}$ — verified against all three exact comb axioms to $\le 2.2\times 10^{-16}$ and across random complex non-unital rank-4 CPTP pairs and arbitrary entangled probes to $\le 2.8\times 10^{-16}$. Exporting a literal $\mathbb Q$-rational solution would remove the numerical residual for arbitrarily tiny $\lambda, \mu \ll 10^{-4}$.)*

*Construction & uniform $[0, 1]^2$ patch.* Write $C_T(\lambda, \mu) = C_{T,0}(\lambda, \mu) + \frac{\lambda\mu}{2} e_{24} e_{24}^\top$. Solve the $(\lambda, \mu)$-independent linear system for real symmetric perturbations $\Delta C_{AB}, \Delta C_{BA} \in \mathrm{Sym}(V) \oplus (V_0 \otimes_{\mathrm{sym}} V^\perp)$ with $(\Delta X_{AB})_{24,24} = (\Delta X_{BA})_{24,24} = 1/4$:

$$\mathcal K_{AB}(\Delta C_{AB}) = 0, \qquad \mathcal K_{BA}(\Delta C_{BA}) = 0, \qquad \Lambda_A \Lambda_B(\Delta C_{AB} + \Delta C_{BA}) = \Lambda_A \Lambda_B\!\left(\tfrac{1}{2} e_{24} e_{24}^\top\right).$$

The $V_0 \times V^\perp$ cross-coherences cancel the $\Theta(\lambda\mu)$ causal-order violations of the two orders while their sum lies strictly inside the channel-output gauge $\ker(\Lambda_A\Lambda_B)$ (invisible on all CPTP inputs). For $\max(\lambda, \mu) \le 1/2$, $C_{T,0}$ has blocks $\Theta((1-\lambda)(1-\mu))$ on $V_0$, $\Theta(\lambda(1-\mu))$ on $V_1$, $\Theta((1-\lambda)\mu)$ on $V_2$, and $\frac{\lambda\mu}{4}$ on $V_3$; the Schur complement of $\frac{1}{2} C_{T,0} + \lambda\mu\Delta C_o$ has minimum eigenvalue $-\frac{c_{\mathrm{Schur}}\,\lambda^2\mu^2}{(1-\lambda)(1-\mu)} + o(\lambda^2\mu^2)$ on $V^\perp$ (where $32\max_o \lambda_{\max}(B_o^\top A_0^{-1} B_o)$ equals `4.411899` for $S_+$ and `20.019908` for $S_{\mathrm{full}}$). Mixing weight $\eta = \Theta(\lambda^2\mu^2)$ of the valid depolarizing comb restores strict PSDness while preserving every comb equation and producing exact white-noise depolarization.

| $\lambda = \mu$ | $\eta_+$ ($S_+$, 50/50) | $\eta_+ / \lambda^4$ | $\eta_{\mathrm{full}}$ ($S_{\mathrm{full}}$, $256\times 256$) | $\eta_{\mathrm{full}} / \lambda^4$ |
| :---: | :---: | :---: | :---: | :---: |
| $0.050$ | $3.055 \times 10^{-5}$ | $4.888$ | $1.389 \times 10^{-4}$ | $22.224$ |
| $0.020$ | $7.351 \times 10^{-7}$ | $4.594$ | $3.337 \times 10^{-6}$ | $20.853$ |
| $0.010$ | $4.502 \times 10^{-8}$ | $4.502$ | $2.043 \times 10^{-7}$ | $20.430$ |
| $0.005$ | $2.786 \times 10^{-9}$ | $4.457$ | $1.264 \times 10^{-8}$ | $20.224$ |
| $0.002$ | $7.088 \times 10^{-11}$ | $4.430$ | — | — |
| $\to 0^+$ (exact Schur limit) | — | **`4.4119`** | — | **`20.0199`** |

- **Patch for $\max(\lambda, \mu) > 1/2$:** The first-order perturbation ansatz loses PSDness in the $(V_2, V_3)$ block once $\lambda$ crosses a threshold $\lambda_* \in (0.5, 0.7)$ (e.g. at $\mu = 0.001$, $\eta_+ / (\lambda\mu)^2 = 8.833$ at $\lambda = 0.5$, matching $4.4119/(0.5\cdot 0.999)$, but jumps to `819.6` at $\lambda = 0.7$ and `7022` at $\lambda = 0.9$, scaling as $O(\mu)$). To cover $\lambda \in (1/2, 1]$ uniformly with error $O(\lambda^2\mu^2)$, simply mix weight $\lambda$ of the Proposition 7.1 weak-Bell $(1, 1)$ simulator (for $\mu \le 1/4$; for $\mu > 1/4$ trivial control-dephasing has error $\le 1/2 \le 32\lambda^2\mu^2$) for $R_{1,\mu}$ (error $\le \frac{3}{4}\mu^2 + O(\mu^3) = O(\mu^2)$) with weight $1 - \lambda$ of exact $R_{0,\mu}$ (error $0$), giving error $O(\lambda\mu^2) \le O(2\lambda^2\mu^2)$ since $\lambda > 1/2$! Symmetrically handle $\mu \in (1/2, 1]$. $\square$

### 7.4 Generalized Constant-Order $(a, b)$ Dilution Barrier at $d = 2$

Let $\delta_+^{(a,b)}(\lambda, \mu)$ denote the minimum worst-case half-diamond error of simulating $T_{\lambda,\mu}$ using an adaptive $\mathrm{QC\text{-}CC}(a, b)$ circuit.

**Theorem 6 (Constant-Order $(a, b)$ Dilution Barrier at $d = 2$).**
*For all integers $1 \le a \le M$, $1 \le b \le N$, and all $(\lambda, \mu) \in [0, 1]^2$,*

$$\delta_+^{(a, b)}(\lambda, \mu) \;\le\; \min\!\left(\delta_+^{(1, 1)}(\lambda, \mu),\;\; \lambda\,\sin^2\!\left(\frac{\pi}{b + 2}\right),\;\; \mu\,\sin^2\!\left(\frac{\pi}{a + 2}\right)\right).$$

*In particular, taking $(\lambda, \mu) = (a/M, b/N)$, as **$\max(a/M, b/N) \to 0$** (by Theorem 5),*

$$\delta_+^{(a, b)}\!\left(\frac{a}{M}, \frac{b}{N}\right) \;\le\; \min\!\left((4.4119 + o(1))\,\frac{a^2 b^2}{M^2 N^2},\;\; \frac{a\,\pi^2}{M(b+2)^2},\;\; \frac{b\,\pi^2}{N(a+2)^2}\right).$$

*Hence for **every fixed constant** $(a, b)$ (including $(2, 2), (3, 3), \dots$), no reduction passing solely through $\delta_+^{(a,b)}(a/M, b/N) \ge \varepsilon$ can beat $MN = \Omega(\varepsilon^{-1/2})$ ($Q_\varepsilon(\mathcal S_2) = \Omega(\varepsilon^{-1/4})$).*

*Proof.* The first bound holds because $\mathrm{QC\text{-}CC}(1, 1) \subseteq \mathrm{QC\text{-}CC}(a, b)$ (discard $a - 1$ calls to $A$ and $b - 1$ calls to $B$). The second runs exact $B_\mu$ (1 call to $B$) with probability $1 - \lambda$, and optimal single-slot $\mathrm{dPBT}(1, b)$ on $(A, B_\mu)$ (error $\le \sin^2(\frac{\pi}{b+2}) \le \frac{\pi^2}{(b+2)^2}$) with probability $\lambda$. The third swaps $A \leftrightarrow B$. *(Note on growing $a = b$ at $M = N = q$: balancing $a^4/q^4$ against $1/(qa)$ gives $a = q^{3/5}$ with upper bound $\delta \le O(q^{-8/5})$, where setting $q^{-8/5} \ge \varepsilon$ corresponds to $q \le O(\varepsilon^{-5/8})$ — weaker as an impossibility ceiling than $q \le O(\varepsilon^{-1/2})$ since $5/8 > 1/2$. In general, $\min(a^4/q^4, 1/(qa)) \ge q^{-2}$ holds whenever $\sqrt{q} \le a \le q$, so any dilution-based lower bound matching $q = \Omega(\varepsilon^{-1/2})$ requires at least $a, b = \Omega(\sqrt{q})$.)* $\square$

---

<a id="8-breaking-1-1-ceiling"></a>
## 8. Breaking the $(1, 1)$ Ceiling for Two-Sided Adaptive $\mathrm{QC\text{-}CC}(1, N)$ (`ASB-18`)

By Proposition 7.2, beating the $(1, 1)$ dilution ceiling $N = \Omega(d/\sqrt{\varepsilon})$ requires interrogating $K = \omega(1)$ simultaneously active distinct unitaries in a single comb execution. We achieve this via a **4-phase adjoint-orbit ensemble**, a **$\Gamma$-weighted comb metric**, **exact 1-parameter Bernstein extraction** (zero $e^{-K}$ loss), **exact symbolic $S_4$ Weingarten analysis** of the 2-slot pre-$A$ operator $K_B^{(A; 1, 2)}$, and **Bell-monogamy register saving**.

**Theorem 7 (`ASB-18`: Breaking the $(1, 1)$ Ceiling for Two-Sided $\mathrm{QC\text{-}CC}(1, N)$).**
*There exist universal constants $c_*, C_1, c_2 > 0$ and $d_0 \ge 4$ such that for every integer $d \ge d_0$ and every adaptive two-sided single-slot circuit $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ simulating $\mathcal S_d[A, B]$ over all $(A, B) \in \mathrm{CPTP}_d^2$ to worst-case half-diamond error $\le \varepsilon$,*

$$N \;\ge\; c_*\,\min\!\left(\frac{1}{\varepsilon},\;\; d^{10/7}\,\varepsilon^{-3/7}\right) \qquad \forall\,\varepsilon \in \big[C_1 (\ln d)^7 d^{-6},\;\; c_2 (\ln d)^{-1} d^{-2}\big]. \tag{17}$$

*Combined with Theorem 4 (`ASB-17`, $N = \Omega(d/\sqrt{\varepsilon})$ for all $\varepsilon \le d^{-2}$), every $d \ge 2$ and $\varepsilon \in (0, d^{-2}]$ obeys*

$$N \;\ge\; \Omega\!\left(\max\!\left(\frac{d}{\sqrt{\varepsilon}},\;\; \frac{1}{\sqrt{\ln d}}\min\!\left(\frac{1}{\varepsilon},\; d^{10/7}\varepsilon^{-3/7}\right)\right)\right),$$

*with no logarithmic factor away from the two boundary slivers $\varepsilon = \Theta(d^{-2})$ and $\varepsilon = \Theta(d^{-6})$. At $\varepsilon = d^{-5/2}$, this gives **$N = \Omega(d^{5/2})$**, strictly beating the $(1, 1)$ dilution ceiling $\Theta(d^{9/4})$ by a full **$d^{1/4}$** factor. By Yoshida et al. ([arXiv:2512.21260v2](https://arxiv.org/abs/2512.21260v2), Fig. 8), the identical lower bound holds for simulating two weak sequential forward calls to a shared random Stinespring dilation of a $d$-dimensional channel in 2-slot adaptive comb (tester) half-diamond distance $\le \varepsilon$ (with 1-bit classical feed-forward $Z_C$ after a final SWAP test on the delayed environments).*

### Complete Self-Contained Proof (All Audit Repairs Incorporated)

**Step 1 (Pinched reduction to $4 \mid d$, parameter choice, and edge slivers).**
Let $d' := 4\lfloor d/4\rfloor \ge \frac{4}{7} d$ (minimum ratio $4/7$ at $d = 7$), with projector $P$ onto $\mathbb C^{d'} \subset \mathbb C^d$ and $Q := I_d - P$. Lift $A, B \in \mathrm{CPTP}_{d'}$ via the **incoherent (pinched) direct sum** $\tilde A(\rho) := A(P\rho P) + Q\rho Q$ (Kraus operators $\{K_\alpha P\} \cup \{Q\}$ — *not* the coherent unitary $U \oplus I_{d-d'}$, which would grant controlled-$U$ access). Any $\mathcal Q \in \mathrm{QC\text{-}CC}(1, N)$ on $\mathbb C^d$ compiles directly to $\mathrm{QC\text{-}CC}(1, N)$ on $\mathbb C^{d'}$ by measuring $\{P, Q\}$ before each oracle slot (calling the oracle on $P$, or on dummy $|0\rangle$ while leaving $Q$ untouched). Probing on $|\Phi_2^+\rangle_{R_C P_C} \otimes |\Phi_{d'}^+\rangle_{R_T P_T}$ (half-diamond error $\le \varepsilon \implies$ half-trace distance $\le \varepsilon$ with zero dimension loss) and retracting via $P$ reduces to $4 \mid d$. Relabel $d' \to d$.

Assume for contradiction $N < c_* \min(1/\varepsilon,\; d^{10/7}\varepsilon^{-3/7})$ (and $N \ge c_3 d/\sqrt{\varepsilon} \ge c_3 d^2$ by Theorem 4). Write $\varepsilon = d^{-a}$ ($a \in [2, 6]$) and choose the integer active-slot target $K$:
- $a \in [2, 5/2]$: $K := \lfloor c_K d^{a-2} \rfloor = \lfloor c_K / (d^2\varepsilon) \rfloor$;
- $a \in [5/2, 6]$: $K := \lfloor c_K d^{(6-a)/7} \rfloor = \lfloor c_K (d^6\varepsilon)^{1/7} \rfloor$.

On $\varepsilon \in [C_1(\ln d)^7 d^{-6},\; c_2(\ln d)^{-1} d^{-2}]$, we have **$4\ln d \le K \le c_K d^{1/2}$** (with small universal $c_K > 0$). Set $r := \lfloor c_0 d^2\rfloor$ (small $c_0 \in (0, 1/16]$ chosen in Step 3), $y_0 := \frac{K}{rN}$ ($r y_0 = K/N \le 1/2$), and trace bias $c := \frac{1}{3\sqrt{K}} \in (0, 1/3]$.

*Edge-sliver check for the combined bound:* At the upper sliver $\varepsilon = (\ln d)^{-\alpha} d^{-2}$ ($\alpha \in [0, 1]$), $\frac{d}{\sqrt{\varepsilon}} = (\ln d)^{\alpha/2} d^2 \ge (\ln d)^{\alpha - 1/2} d^2 = \frac{1}{\sqrt{\ln d}}\frac{1}{\varepsilon}$. At the lower sliver $\varepsilon = C_1(\ln d)^{7\beta} d^{-6}$ ($\beta \le 1$), $\frac{d^{10/7}\varepsilon^{-3/7}}{d/\sqrt{\varepsilon}} = C_1^{1/14}(\ln d)^{\beta/2} \le C_1^{1/14}\sqrt{\ln d}$.

**Step 2 (The 4-phase adjoint-orbit ensemble $V_+$).**
For $c \in (0, 1/3]$, both $x := c + \sqrt{(1 - c^2)/2} \in [1/\sqrt{2}, 1]$ and $y := c - \sqrt{(1 - c^2)/2} \in [-1/\sqrt{2}, -1/3]$ lie in $[-1, 1]$. Put $\alpha := \arccos x$, $\beta := \arccos y$, and define

$$V_+ \;:=\; \mathrm{diag}\big(e^{i\alpha}, e^{-i\alpha}, e^{i\beta}, e^{-i\beta}\big)^{\oplus (d/4)} \in \mathrm{U}(d), \qquad \tilde V_+ \;:=\; \frac{V_+ - c I_d}{\sqrt{1 - c^2}}.$$

Direct algebra gives the exact identities:
1. $\frac{1}{d}\operatorname{Tr}(V_+) = \frac{x+y}{2} = c$, $\quad\frac{1}{d}\operatorname{Tr}(V_+^2) = x^2 + y^2 - 1 = c^2$;
2. $\operatorname{Tr}(\tilde V_+) = 0$, $\quad\frac{1}{d}\operatorname{Tr}(\tilde V_+^\dagger \tilde V_+) = 1$, $\quad$**$\operatorname{Tr}(\tilde V_+^2) = 0$** (killing the spurious transpose pairing!);
3. $\tilde V_+$ is normal ($[\tilde V_+^\dagger, \tilde V_+] = 0$), and $\tilde V_+^\dagger \tilde V_+$ has eigenvalues $1 \mp \frac{\sqrt{2}\,c}{\sqrt{1-c^2}}$, giving
   $$\tau_2 := \frac{1}{d}\operatorname{Tr}\!\big((\tilde V_+^\dagger \tilde V_+)^2\big) = 1 + \frac{2c^2}{1 - c^2} \le \frac{5}{4}, \qquad \frac{1}{d}\operatorname{Tr}\!\big(\tilde V_+^\dagger \tilde V_+^2\big) = -\frac{c}{\sqrt{1 - c^2}}, \qquad \|\tilde V_+\|_{\mathrm{op}} = \sqrt{1 + \frac{\sqrt{2}\,c}{\sqrt{1 - c^2}}} \le \sqrt{\frac{3}{2}}.$$

Draw independent $U, R_1, \dots, R_r \sim \mathrm{Haar}(\mathrm{SU}(d))$ and set $V_j := R_j V_+ R_j^\dagger$, $\tilde V_j := R_j \tilde V_+ R_j^\dagger$. The single-slot mean Choi matrix is strictly positive definite and equals the Choi matrix $J_{\mathcal E_+}$ of a valid CPTP depolarizing channel:

$$\Gamma_B \;:=\; \mathbb E_{R_j}\!\big[|V_j^*\rangle\rangle\langle\langle V_j^*|\big] = g_\Phi P_\Phi + g_{\mathrm{adj}} P_{\mathrm{adj}} = J_{\mathcal E_+}, \qquad g_\Phi := d c^2 = \frac{d}{9K}, \qquad g_{\mathrm{adj}} := \frac{d(1 - c^2)}{d^2 - 1} \ge \frac{8}{9d},$$

where $P_\Phi := |\Phi_d^+\rangle\langle\Phi_d^+|$, $P_{\mathrm{adj}} := I_{d^2} - P_\Phi$, and $\mathcal E_+(\rho) = p_{\mathrm{id}}\rho + (1 - p_{\mathrm{id}})\frac{I_d}{d}$ with $p_{\mathrm{id}} := c^2 - \frac{1-c^2}{d^2-1} \in [0, \frac{1}{9K}]$ (for $K \le d^2/9$). **Key ordering:** for $K \le c_K d^{1/2}$, **$g_\Phi \gg g_{\mathrm{adj}}$**, so $\lambda_{\min}(\Gamma_B) = g_{\mathrm{adj}}$, $g_\Phi^{-1/2} = \frac{3\sqrt{K}}{\sqrt{d}}$, and $g_{\mathrm{adj}}^{-1/2} \le \frac{3}{2\sqrt{2}}\sqrt{d}$. Likewise $\Gamma_A := \mathbb E_U[|U^*\rangle\rangle\langle\langle U^*|] = \frac{1}{d} I_{A_I A_O} = J_\Omega$.

Feed $A = \mathrm{Ad}_U$ and $B_{\vec y} = (1 - \sum_{j=1}^r y_j)\mathrm{id}_d + \sum_{j=1}^r y_j\mathrm{Ad}_{V_j}$ into $\mathcal Q$ (padded to exactly $1$ call to $A$ and $N$ calls to $B$), expanding $\mathcal Q[\mathrm{Ad}_U, B_{\vec y}](\rho_0) = \sum_{\mathbf s \in \{0,\dots,r\}^N} p_{\vec y}(\mathbf s)\,\rho_{\mathbf s}(U, \vec V)$. Partition $[r]$ into $S_0(\mathbf s) = \{j : n_j(\mathbf s) = 0\}$, $S_1(\mathbf s) = \{j : n_j(\mathbf s) = 1\}$ ($K_1 := |S_1|$), and $R(\mathbf s) = \{j : n_j(\mathbf s) \ge 2\}$ ($K_{\mathrm{nz}} := \sum_{j=1}^r n_j$). Under $p_{\vec y_0}$, $K_{\mathrm{nz}} \sim \mathrm{Bin}(N, K/N)$ has mean $K$, so multiplicative Chernoff ($\delta = 3$) gives $\mathbb P(K_{\mathrm{nz}} \ge 4K) \le (e^3 / 4^4)^K \le e^{-2.545 K} \le e^{-2K} \le d^{-8}$ and $\mathbb E[K_1\mathbf 1_{K_{\mathrm{nz}} > 4K}] \le K\,\mathbb P(\mathrm{Bin}(N-1, K/N) \ge 4K) \le K d^{-8} \ll K/N$ (since $N < c_* d^4$).

On $(R_C, R_T, F_C, F_T) \cong \mathbb C^{4d^2}$, the ideal state is $\tau_{\vec y} = (1 - \sum y_j)|\psi_A\rangle\langle\psi_A| + \sum_{j=1}^r y_j|\psi_{\mathrm{sw}, j}\rangle\langle\psi_{\mathrm{sw}, j}|$, with $|\psi_A\rangle := |\Phi_2^+\rangle|U\rangle$, $|\psi_{\tilde S_j}\rangle := \frac{1}{\sqrt{2}}(|00\rangle|\tilde V_j U\rangle + |11\rangle|U\tilde V_j\rangle)$, $|\psi_{\mathrm{sw}, j}\rangle = c|\psi_A\rangle + \sqrt{1-c^2}|\psi_{\tilde S_j}\rangle$, $\langle\psi_A|\psi_{\tilde S_j}\rangle = 0$, $\|\psi_{\tilde S_j}\| = 1$, and $(G_{\mathrm{all}})_{jk} := \langle\psi_{\tilde S_j}|\psi_{\tilde S_k}\rangle = \frac{1}{d}\operatorname{Tr}(\tilde V_j^\dagger \tilde V_k)$.

**Step 3 (Gram concentration on $\mathrm{SU}(d)^r$ and unobserved-slot averaging).**
For any unit vector $w \in \mathbb C^r$, $f_w(R_1, \dots, R_r) := d^{-1/2}\|\sum_{j=1}^r w_j R_j \tilde V_+ R_j^\dagger\|_F$ obeys $f_w^2 = w^\dagger G_{\mathrm{all}} w$, $\mathbb E[f_w^2] = 1$, and $L^2$-Hilbert–Schmidt Lipschitz constant $\le \frac{2\|\tilde V_+\|_{\mathrm{op}}}{\sqrt{d}}\|w\|_2 \le \sqrt{6/d}$. Since $\mathrm{Ric}(\mathrm{SU}(d)) = \frac{d}{2} g_{\mathrm{HS}}$, Gromov–Lévy concentration (Meckes 2019, Thm. 5.17) gives $\mathbb P(|f_w - \mathbb E f_w| > t) \le 2 e^{-c_{\mathrm{GL}} d^2 t^2}$ and $\mathbb E f_w = 1 - O(d^{-2})$. Union-bounding over a $\frac{1}{8}$-net of $S^{2r-1}$ (size $\le 17^{2r}$) with $c_0 \in (0, 1/16]$ sufficiently small yields $\mathbb P(\mathcal E^c) \le 2 e^{-c_2 d^2}$ for $\mathcal E := \{\|G_{\mathrm{all}} - I_r\|_{\mathrm{op}} \le 1/4\}$.

Set $S := S_1(\mathbf s) \cup R(\mathbf s)$, $P := \Pi_{\mathcal V_{\mathbf s}^{\mathrm{out}}}$, and $R_{\mathrm{all}} := \Pi_{\mathcal V_{\mathrm{all}}^{\mathrm{out}}}$. On $\mathcal E$, the Schur complement $G_{S_0 \mid S} \succeq \frac{3}{4} I_{|S_0|}$, so $\mathbf 1_{\mathcal E}(R_{\mathrm{all}} - P) \preceq \frac{4}{3}(I - P)(\sum_{j\in S_0}|\psi_{\tilde S_j}\rangle\langle\psi_{\tilde S_j}|)(I - P)$. Using $\mathbb E_{R_j}[|\psi_{\tilde S_j}\rangle\langle\psi_{\tilde S_j}|] \preceq \frac{1}{d^2 - 1}(I_{4d^2} - |\psi_A\rangle\langle\psi_A|)$ (independent of $\rho_{\mathbf s}$!) and Markov on $\mathcal H_S := \{\mathbb P_{S_0}(\mathcal E^c \mid S) \le 1/4\}$ ($\mathbb P(\mathcal H_S^c) \le 8 e^{-c_2 d^2}$; on $\mathcal H_S$, $\frac{3}{4} - \frac{4r}{3(d^2-1)} \ge 0.661 > \frac{1}{2}$ for $c_0 \le 1/16, d \ge 4$), $\varepsilon_{\mathbf s} := \mathbb E_{U,\vec R}\operatorname{Tr}[(I - P)\rho_{\mathbf s}]$ obeys

$$\mathbb E_{\mathbf s \sim p_{\vec y_0}}[\varepsilon_{\mathbf s}] \;\le\; 2\varepsilon + 8 e^{-c_2 d^2} \;\le\; 3\varepsilon \qquad (\varepsilon \ge d^{-6},\; d \ge d_0).$$

**Step 4 ($\Gamma$-weighted comb metric and spectral gap $\ge 1/2$).**
Fix $\mathbf s$ with $K_{\mathrm{nz}}(\mathbf s) \le 4K$ and fix the repeated unitaries $\vec V_{\mathrm{rep}} = \{V_l : l \in R(\mathbf s)\}$. Filling $s_i = 0$ with $\mathrm{id}_d$ and repeated slots with $\mathrm{Ad}_{V_l}$ leaves an adaptive comb $W = \sum_{t=0}^{K_1} W^{(t)} \in \mathrm{QC\text{-}CC}(1, K_1)$ ($\operatorname{Tr}[W] = 2 d^{K_1 + 2}$, $t$ = number of singleton $B$-slots queried before $A$). Define

$$\Gamma \;:=\; \Gamma_A \otimes \bigotimes_{j=1}^{K_1} \Gamma_{B_j} \otimes I_{P, F}, \qquad \tilde W \;:=\; \Gamma^{1/2} W \Gamma^{1/2} \;=\; \sum_{t=0}^{K_1} \tilde W^{(t)}.$$

Since $\Gamma_A = J_\Omega$ and $\Gamma_{B_j} = J_{\mathcal E_+}$ are valid CPTP Choi matrices, **$\operatorname{Tr}[\tilde W] = 2d$ identically**. Define the static support subspace $\mathcal V_{\mathbf s}(\vec V_{\mathrm{rep}}) := V_A \oplus \mathcal U$, $\mathcal U := \operatorname{span}(\{V_{S_j}^{\mathrm{adj}}\}_{j=1}^{K_1} \cup \{V_{R_l}\}_{l\in R})$:
- $V_A := \{|I\rangle\rangle_{P_C F_C}|I\rangle\rangle_{P_T A_I}|I\rangle\rangle_{A_O F_T}\otimes |\zeta_A\rangle_{B_{[K_1]}}\}$ ($\|\cdot\|^2 = 2d^2\|\zeta_A\|^2$);
- $V_{S_j}^{\mathrm{adj}} := \{|S_d^{\mathrm{adj}(j)}\rangle\rangle \otimes |\zeta_j\rangle_{B_{-j}}\}$, $|S_d^{\mathrm{adj}}\rangle\rangle := (I - P_\Phi)_{B_j}|S_d\rangle\rangle$ ($\|\cdot\|^2 = 2d(d^2-1)\|\zeta_j\|^2$);
- $V_{R_l} := \{|S_d^{\mathrm{adj}}(\tilde V_l)\rangle\rangle_{P,A,F} \otimes |\zeta_l\rangle_{B_{[K_1]}}\}$ ($\|\cdot\|^2 = 2d^2\|\zeta_l\|^2$).

Then: (i) $V_A \perp \mathcal U$ identically; (ii) $\Gamma^{1/2}$ **commutes identically** with $P_{V_A}, P_{V_{S_j}^{\mathrm{adj}}}, P_{V_{R_l}}, P_{\mathcal V_{\mathbf s}}$, and $P_\perp := I - P_{\mathcal V_{\mathbf s}}$ (since $|S_d^{\mathrm{adj}(j)}\rangle\rangle \in \operatorname{ran}(P_{\mathrm{adj}}^{(B_j)})$); (iii) pairwise angles are $\|P_{V_{S_j}^{\mathrm{adj}}} P_{V_{S_k}^{\mathrm{adj}}}\|_{\mathrm{op}} = \frac{1}{d^2-1}$ ($j \ne k$), $\|P_{V_{S_j}^{\mathrm{adj}}} P_{V_{R_l}}\|_{\mathrm{op}} = \frac{1}{\sqrt{d^2-1}}$, and $\|P_{V_{R_l}} P_{V_{R_{l'}}}\|_{\mathrm{op}} = |(G_R)_{l,l'}|$. Define the good repeated-unitary event (including **both** lower and upper bounds on $G_R$!):

$$\mathcal H_R \;:=\; \Big\{\|G_R - I_{|R|}\|_{\mathrm{op}} \le \tfrac{1}{4},\;\;\; \mathbb P_{S_1}(\mathcal E_S^c \mid \vec V_{\mathrm{rep}}) \le e^{-c_2 d^2/2}\Big\}, \qquad \mathcal E_S := \{G_S \succeq \tfrac{3}{4} I_{|S|}\}.$$

By Markov, $\mathbb P(\mathcal H_R^c) \le 4 e^{-c_2 d^2/2}$. On $\mathcal H_R$ (for $K_{\mathrm{nz}} \le 4K \le c_1 d$), the oblique Gram matrix satisfies $\frac{1}{2} I \preceq \mathcal G \preceq \frac{3}{2} I$, so $|w\rangle = |w_A\rangle + \sum_j |w_{S_j}\rangle + \sum_l |w_{R_l}\rangle$ obeys $\frac{1}{2}(\|w_A\|^2 + \sum_j\|w_{S_j}\|^2 + \sum_l\|w_{R_l}\|^2) \le \|w\|^2 \le 2(\dots)$.

Writing $\varepsilon_{\mathbf s}(\vec V_{\mathrm{rep}}) = \frac{1}{2d}\operatorname{Tr}[\tilde W(I - \mathcal M_{d, K_1})]$ with $\mathcal M_{d, K_1} := \mathbb E_{U, R_{[K_1]}}[d|U^*\rangle\rangle\langle\langle U^*|_A \otimes \bigotimes_j (\Gamma_{B_j}^{-1/2}|V_j^*\rangle\rangle\langle\langle V_j^*|\Gamma_{B_j}^{-1/2}) \otimes \Pi_{\mathcal V_{\mathbf s}^{\mathrm{out}}}]$, we have $(I - \mathcal M_{d, K_1})P_{\mathcal V_{\mathbf s}} = 0$. On $\mathcal E_S$, $\Pi_{\mathcal V_{\mathbf s}^{\mathrm{out}}} \preceq |\psi_A\rangle\langle\psi_A| + \frac{4}{3}\sum_{i\in S}|\psi_{\tilde S_i}\rangle\langle\psi_{\tilde S_i}|$:
- $\mathcal M_A$ and $\mathcal M_{R_l}$ have exact spectrum $\{1, \frac{1}{d^2-1}, 0\}$ by $\mathrm{SU}(d)_L \times \mathrm{SU}(d)_R$ Schur's lemma.
- $\mathcal M_{S_j}$: on the $U$-average's $\mathrm{adj}_L \times \mathrm{adj}_R$ block, $\tilde V_j\tilde V_j^\dagger \preceq \frac{3}{2} I$ gives norm $\le \frac{3}{2(d^2-1)}$. On the $B_j$ factor: $(P_\Phi, P_\Phi) \preceq \frac{1}{d^2-1} I$; $(P_\Phi, P_{\mathrm{adj}})$ is governed by the 3rd moment $T_3$ of norm $\frac{\sqrt{2}\,c}{\sqrt{(1-c^2)(d^2-1)(d^2-4)}} = O(c/d^2)$; $(P_{\mathrm{adj}}, P_{\mathrm{adj}})$ acts on $\mathrm{adj}^{\otimes 2} = \mathbf 1 \oplus \mathrm{adj}_A \oplus \mathrm{adj}_S \oplus (2,-2) \oplus (2,-1,-1) \oplus (1,1,-2) \oplus (1,1,-1,-1)$ with eigenvalue $1$ on $|\Phi_{\mathrm{adj}}\rangle$, **$0$** on $\mathrm{adj}_A$ ($\tilde V_+$ is normal!), $\frac{4c^2}{(d^2-4)(1-c^2)}$ on $\mathrm{adj}_S$, and $O(d^{-2})$ on each $\Theta(d^4)$-dim irrep (since $\operatorname{Tr}[M_{\mathrm{adj}}^2] = \frac{(d^2-1)^2}{d^4}\mathbb E_R|\operatorname{Tr}(\tilde V_+^\dagger R\tilde V_+ R^\dagger)|^4 = O(1)$ by Gromov–Lévy on $\mathrm{SU}(d)$, Lipschitz constant $\le \sqrt{6d}$). On the control $|00\rangle\langle 11|$ block, the anti-switch vector lies in $\ker\mathcal M_{S_j}$, so PSDness yields $\|P_\perp \mathcal M_{S_j} P_\perp\|_{\mathrm{op}} \le \max(\|M_{00}|_\perp\|, \|M_{11}|_\perp\|) = O(d^{-2})$.
- On $\mathcal E_S^c$: $\langle\langle V_j^*|\Gamma_{B_j}^{-1}|V_j^*\rangle\rangle = d^2$ identically, so the norm is $\le d^{2K_1 + 2} = e^{O(d^{1/2}\ln d)} \ll e^{c_2 d^2/2}$.

Thus on $\mathcal H_R$, $\|P_\perp \mathcal M_{d, K_1} P_\perp\|_{\mathrm{op}} \le O(K/d^2) + e^{O(d^{1/2}\ln d) - c_2 d^2/2} \le \frac{1}{2}$ (for $d \ge d_0$), giving

$$\operatorname{Tr}[\tilde W_{\perp\perp}] \;\le\; 4 d\,\varepsilon_{\mathbf s}(\vec V_{\mathrm{rep}}), \qquad \mathbb E_{\mathbf s, \vec V_{\mathrm{rep}}}\!\big[\mathbf 1_{\mathrm{good}}\,\operatorname{Tr}[\tilde W_{\perp\perp}]\big] \;\le\; 12 d\,\varepsilon,$$

where $\mathrm{good} := \{K_{\mathrm{nz}}(\mathbf s) \le 4K\} \cap \mathcal H_R$.

**Step 5 (Exact 1-parameter Bernstein extraction with cross-overlap bias & repaired $E_{\mathrm{rep}}$).**
For each $j \in [r]$, set $y_0' := \frac{y_0}{1 - y_0}$ ($(r-1)y_0' < 1$), $B_{-j} := (1 - (r-1)y_0')\mathrm{id}_d + y_0'\sum_{i\ne j}\mathrm{Ad}_{V_i}$, and $B^{(j)}(z) := (1-z)B_{-j} + z\mathrm{Ad}_{V_j}$ ($z \in [0, 1]$). Then $B^{(j)}(y_0) = B_{\vec y_0}$ identically, and $\mathcal Q[\mathrm{Ad}_U, B^{(j)}(z)](\rho_0) = \sum_{m=0}^N B_{N,m}(z)\,\bar\rho_{j,m}$ with $\bar\rho_{j,m}$ independent of $z$.

1. *Signal polynomial:* $h_j(z) := \frac{1}{1-c^2}\mathbb E_{U,\vec R}\langle\psi_{\tilde S_j}|\rho^{(j)}(z)|\psi_{\tilde S_j}\rangle = \sum_{m=0}^N B_{N,m}(z)\,\alpha_{j,m}$ ($\alpha_{j,m} \ge 0$). On the ideal state $\tau^{(j)}(z)$, the $i \ne j$ cross-overlap adds a small positive bias $(1-z)(r-1)y_0'\,\mathbb E|\frac{1}{d}\operatorname{Tr}(\tilde V_j^\dagger \tilde V_i)|^2 = \frac{(1-z)(r-1)y_0'}{d^2 - 1} \le \frac{2K}{(d^2 - 1)N} = o(1/N)$, so $|h_j(z) - z| \le \frac{2K}{(d^2-1)N} + \frac{9}{8}\varepsilon$.
   - For $m \ge 2$, evaluating at $z = m/N$ (using $B_{N,m}(m/N) \ge \frac{1}{3\sqrt{m}}$ for all $1 \le m \le N$) gives $\alpha_{j,m} \le 3 m^{3/2}(\frac{2}{N} + \frac{9}{8}\varepsilon)$. Summing over $m \ge 2$ at $z = y_0 = K/(rN)$ and $j \in [r]$ yields $H_{\mathrm{rep}} := \mathbb E[\sum_{l\in R} h_l^{(\mathbf s)}] = O\!\big(\frac{K^2}{d^2}(\frac{1}{N} + \varepsilon)\big)$.
   - For $m = 0$, $\bar\rho_{j,0}$ is independent of $R_j$, so $\alpha_{j,0} \le \frac{1}{d^2-1}(\frac{2K}{N} + 3\varepsilon)$. Evaluating at $z = \frac{1}{kN}$ (large constant $k$) gives $\alpha_{j,1} \ge \frac{1}{2N} - C k\varepsilon$, and summing over $j \in [r]$ with $B_{N,1}(y_0) \ge (1 - K/r) N y_0$ gives $H_1 := \mathbb E[\sum_{j\in S_1} h_j^{(\mathbf s)}] \in [\frac{K}{3N} - C'K\varepsilon,\; \frac{2K}{N} + C'K\varepsilon]$.
   - Translating to oblique weights $|e_j^{\mathrm{obl}}|^2 := \frac{1}{2d}\sum_{t,\nu}\|\tilde w_{\nu, S_j}^{(t)}\|^2$ and $|e_l^{\mathrm{obl}}|^2 := \frac{1}{2d}\sum_{t,\nu}\|\tilde w_{\nu, R_l}^{(t)}\|^2$, the independent $j \ne k$ cross-term contributes $\frac{K_1|R|}{d^2-1} E_1$ with $|R|, K_1 \le 4K$ and $E_1 = O(\frac{K}{N} + K\varepsilon)$, yielding the exact repaired bound
     $$E_1 := \mathbb E\!\Big[\mathbf 1_{\mathrm{good}}\sum_{j\in S_1}|e_j^{\mathrm{obl}}|^2\Big] = \Theta\!\left(\frac{K}{N}\right) - O(K\varepsilon), \qquad E_{\mathrm{rep}} := \mathbb E\!\Big[\mathbf 1_{\mathrm{good}}\sum_{l\in R}|e_l^{\mathrm{obl}}|^2\Big] \;\le\; O\!\left(\frac{K^3}{d^2 N} + \frac{K^3}{d^2}\,\varepsilon\right).$$
2. *Off-diagonal same-slot polynomial:* $f_j(z) := \mathbb E_{U,\vec R}\langle\psi_A|\rho^{(j)}(z)|\psi_{\tilde S_j}\rangle = \sum_{m=0}^N B_{N,m}(z) f_j^{(m)}$ has **exact zero** $i \ne j$ bias ($\mathbb E_{R_j}[\tilde V_j] = 0$), so $|f_j(z) - c\sqrt{1-c^2}\,z| \le \varepsilon$ (as $|\langle a|(\rho-\tau)|b\rangle| \le \mathrm{TD}(\rho, \tau)$ for orthogonal unit vectors $|a\rangle \perp |b\rangle$). Also $f_j^{(0)} = 0$ and $|f_j^{(m)}| \le \sqrt{\alpha_{j,m}} \le O(m^{3/4}(N^{-1/2} + \varepsilon^{1/2}))$ for $m \ge 2$. Evaluating at $z = \min(\frac{1}{2N}, \varepsilon^{1/2} N^{-3/4})$ (note $\varepsilon^{1/2} N^{-3/4} \le \frac{1}{2N}$ for $N \le 1/\varepsilon, N \ge 16$) yields
   $$|f_j^{(1)}| \;\le\; \frac{2c}{N} + O\!\left(\frac{\varepsilon^{1/2}}{N^{1/4}}\right).$$

**Step 6 (Summed $\Gamma$-weighted Cheng operator and exact adaptive-$T$ cancellation).**
With $\bar L_A^{(j)}, \bar L_B^{(j)}$ the Haar-twirled Cheng operators from §6 acting on $(P, A, B_j, F)$, set $\tilde L_o^{(j)} := \Gamma_A^{-1/2}\Gamma_{B_j}^{-1/2}\bar L_o^{(j)}\Gamma_A^{-1/2}\Gamma_{B_j}^{-1/2} \otimes I_{B_{-j}}$, $\tilde S_B^{(t)} := \sum_{j\le t}\tilde L_B^{(j)}$, and $\tilde S_A^{(t)} := \sum_{j > t}\tilde L_A^{(j)}$. Plugging CPTP $\mathcal E_+$ into all $B_m$ ($m \ne j$) turns $W^{(t)}$ into a valid $(1, 1)$ causal sub-comb ($B_j \prec A$ if $j \le t$; $A \prec B_j$ if $j > t$), so causality implies identically

$$0 \;=\; \sum_{t=0}^{K_1} \operatorname{Tr}\!\big[(\tilde S_B^{(t)} + \tilde S_A^{(t)})\,\tilde W^{(t)}\big]. \tag{18}$$

**Lemma 8.1 (Exact $L_A / L_B$ Matching).** *For all $d \ge 2$, both $o \in \{A, B\}$, and every traceless $\xi \perp |\Phi_d^+\rangle$ on $B_j$:*

$$\langle S_d|\bar L_o|S_d\rangle = 1, \quad \langle V_A(\Phi)|\bar L_o|V_A(\Phi)\rangle = 0, \quad \langle V_A(\Phi)|\bar L_o|S_d^{\mathrm{adj}}\rangle = +\frac{1}{\sqrt{d}}, \quad \langle V_A(\xi)|\bar L_o|S_d^{\mathrm{adj}}\rangle = 0, \quad \langle S_d^{\mathrm{adj}}|\bar L_o|S_d^{\mathrm{adj}}\rangle = \frac{d-2}{d}.$$

Consequently, the stopping time $t$ cancels out of *both* the signal and the same-slot $V_A \times V_{S_j}^{\mathrm{adj}}$ cross term! Since $|e_j^{\mathrm{obl}}|^2 = (1 - c^2)\|\tilde\zeta_j\|^2$ and $f_{j,\mathrm{main}}^{(\mathbf s)} = c\sqrt{d(1-c^2)}\langle\tilde\zeta_j|\tilde\zeta_A\rangle$ (with $V_A(\mathrm{adj}^{(j)}) \times V_{S_j}^{\mathrm{adj}}$ vanishing identically since $\mathbb E_{R_j}[\operatorname{Tr}(V_j\xi)] = 0$),

$$\sum_{t=0}^{K_1}\operatorname{Tr}\!\big[\tilde L_{o(j,t)}^{(j)}(\tilde W_{S_j, S_j}^{(t)} + \tilde W_{A, S_j}^{(t)} + \tilde W_{S_j, A}^{(t)})\big] \;=\; \frac{d - 2}{d(1 - c^2)}\,|e_j^{\mathrm{obl}}|^2 + \frac{2}{c d\sqrt{1 - c^2}}\operatorname{Re} f_{j,\mathrm{main}}^{(\mathbf s)},$$

and note $\frac{d - 2}{d(1 - c^2)} \ge \frac{d - 2}{d} \ge \frac{1}{2}$ for all $d \ge 4$.

**Step 7 (Traces of $\bar L_o^2$, post-$A$ cancellation, repaired Lemma B, positivity dominance, Lemma C, and `C13*`).**
First record the exact traces and $Z(\mathrm{SU}(d))$ operator norms:
- $\operatorname{Tr}[\bar L_A^2] = \frac{12(3d^2 + 6d - 8)}{(d-1)^3(d+1)(d+2)(d+3)(d+4)} \sim \frac{36}{d^5}$.
- **$\operatorname{Tr}[\bar L_B^2] = O(d^{-5})$:** Expanding $\operatorname{Tr}[L_B(U) L_B(V)] = \frac{1}{2d^2(d-1)^2}\sum_{a,b} P_{ab}^2 M_{\mathrm{tr}}(P)_{ab}$ (where $P_{ab} = |(U^\dagger V)_{ab}|^2$ and every positive monomial of $\sum_{a,b} P_{ab}^2 M_{\mathrm{tr}}(P)_{ab}$ has degree $k \le 5$ with leading positive term $d^2\sum_{a,b} P_{ab}^5$), Hölder's inequality and $\mathbb E[P_{ab}^k] = k!/d^{\overline k}$ give $\mathbb E[\sum_{a,b} P_{ab}^2 M_{\mathrm{tr}}(P)_{ab}] = O(1/d)$ (leading term $120/d$, giving $\operatorname{Tr}[\bar L_B^2] \le \frac{300}{d^3(d-1)^2} = O(d^{-5})$; numerically $d^5\operatorname{Tr}[\bar L_B^2] \to \approx 60$).
- By the $Z(\mathrm{SU}(d))$ center-charge $+1 \pmod d$ bound of §6 Step 3, $\|\bar L_o\|_{\mathrm{op}} \le \sqrt{\operatorname{Tr}[\bar L_o^2]/(2d)} = O(d^{-3})$ for both $o \in \{A, B\}$, and $\|\tilde L_o^{(j)}\|_{\mathrm{op}} \le \Gamma_A^{-1} g_{\mathrm{adj}}^{-1}\|\bar L_o\|_{\mathrm{op}} = \frac{d^2-1}{1-c^2}\|\bar L_o\|_{\mathrm{op}} \le 2 d^2\|\bar L_o\|_{\mathrm{op}} = O(d^{-1})$.

Now bound the $(V, \perp)$ leakage blocks via $\operatorname{Tr}[S\tilde W_{V,\perp}] = \operatorname{Tr}[S\tilde W P_\perp] - \operatorname{Tr}[S\tilde W_{\perp\perp}]$ and Cauchy–Schwarz across $t$:

1. **Post-$A$ block $\tilde S_A^{(t)}$:** For $t < j < k$, $\bar L_A^{(j)}$ commutes with $\Gamma_{B_k}$, so $\Gamma_{B_k}^{-1/2}$ cancels $\Gamma_{B_k}^{1/2}$ on both sides, leaving $d\operatorname{Tr}[\bar L_A^{(j)}\bar L_A^{(k)}(I_{A,j,k}\otimes \Gamma_{-j,-k}) W^{(t)}] = 0$ identically because $t$ is decided before $B_k$ and $\operatorname{Tr}_{B_{k,O}}(\bar L_A^{(k)}) = 0$. Hence $\sum_t \operatorname{Tr}[(\tilde S_A^{(t)})^2 \tilde W^{(t)}] \le \sum_{j=1}^{K_1}\operatorname{Tr}[(\tilde L_A^{(j)})^2 \tilde W] = O(K d^{-3} + d^{-1} E_1 + K d^{-1}(E_1 + E_{\mathrm{rep}}) + K d^{-1}\varepsilon)$, giving
   $$\Big|\mathbb E\sum_t \operatorname{Tr}\!\big[\tilde S_A^{(t)}\tilde W_{V,\perp}^{(t)}\big]\Big| \;\le\; O\!\left(\frac{\sqrt{K\varepsilon}}{d} + \frac{K\sqrt{\varepsilon}}{\sqrt{N}} + K\varepsilon\right).$$

2. **Pre-$A$ block $\tilde S_B^{(t)}$ on $V_A \times \perp$:** For diagonal $j = k$, set $H_0 := \operatorname{Tr}_{P,A}[\rho_{V_A}\bar L_B^2] = c_\phi P_\Phi + c_{\mathrm{adj}} P_{\mathrm{adj}}$, where $\operatorname{Tr}(H_0) = O(d^{-4})$, $c_\phi = \operatorname{Tr}(H_0)/d = O(d^{-5})$, and $c_{\mathrm{adj}} = O(d^{-6})$. With outer $\Gamma_{B_j}^{-1}$, the $P_\Phi$ eigenvalue is $g_\Phi^{-1} c_\phi = \frac{9K}{d} O(d^{-5}) = O(K d^{-6})$ (times $d^2$ gives $O(K d^{-4}) \ll O(d^{-3})$ directly, since $K \le c_K d^{1/2}$!) and the $P_{\mathrm{adj}}$ eigenvalue gives $O(d^{-3})$, total diagonal $O(K d^{-3})$. For cross pairs $1 \le j < k \le t$, $\operatorname{Tr}[\tilde L_B^{(j)}\tilde L_B^{(k)}\tilde W_A^{(t)}] = d\operatorname{Tr}[K_B^{(A; j,k)} Z_A^{(t; j,k)}]$, where $K_B^{(A; 1,2)} := \langle V_A|\bar L_B^{(1)}\bar L_B^{(2)}|V_A\rangle$ on $(0,1,2,3) = (B_{1,I}^*, B_{1,O}, B_{2,I}^*, B_{2,O}) \cong \mathbb C^{d^4}$ contracts to $\frac{1}{2d^2(d-1)^2}\mathbb E_{U,R}[\sum_{i,j} W_{ij}(P) E_i(U)\otimes E_j(UR)]$ with $W_{ij}(P) = d^2 P_{ij}^2 + 2d P_{ij} - d r_i - d c_j + s - 2$ (zero row and column sums identically).

   **Lemma 8.2 (Repaired Exact Symbolic $S_4$ Weingarten Spectrum of $K_B^{(A; 1, 2)}$).**
   *Writing $P_{ab} := \Pi_{\Phi^+}^{(a,b)} \otimes I_{\text{other two}}$, $P_{\mathrm{sing},01} := \Pi_{\Phi^+}^{(0,1)}\otimes \Pi_{\Phi^+}^{(2,3)}$, and $P_{\mathrm{sing},12} := \Pi_{\Phi^+}^{(1,2)}\otimes \Pi_{\Phi^+}^{(0,3)}$, the full $d^4$-dimensional $\mathrm{SU}(d)$-decomposition $\mathbf 1^{\oplus 2} \oplus \mathrm{adj}^{\oplus 4} \oplus (2,-2) \oplus (2,-1,-1) \oplus (1,1,-2) \oplus (1,1,-1,-1)$ has exact closed-form rational eigenvalues (for all $d \ge 4$):*
   - $\lambda_{(2,-2)}(d) = \dfrac{2(d-2)(3d^4+15d^3+9d^2-d-2)}{d^4(d-1)^2(d+1)^2(d+2)^2(d+3)^2} < \dfrac{6}{d^7}$;
   - $\lambda_{(2,-1,-1)}(d) = \lambda_{(1,1,-2)}(d) = -\dfrac{2(7d^2+5d+2)}{d^3(d-1)^2(d+1)^2(d+2)^2(d+3)} < 0$;
   - $\lambda_{(1,1,-1,-1)}(d) = -\dfrac{2(3d^3+4d^2+d-2)}{d^4(d-1)^2(d+1)^2(d+2)(d+3)} < 0$;
   - *$\mathbf 1^{\oplus 2}$ (basis $P_{\mathrm{sing},01}, P_{\mathrm{sing},12}$, Gram $G_1$): $M_1 = \begin{pmatrix}0 & m_{01}\\ m_{01} & m_{11}\end{pmatrix}$ with $m_{01} = \frac{3d+2}{d^3(d-1)(d+1)(d+2)}$, $m_{11} = \frac{2(7d^2+5d+2)}{d^4(d-1)(d+1)(d+2)(d+3)}$;*
   - *$\mathrm{adj}^{\oplus 4}$ (basis $P_{01}, P_{23}, P_{12}, P_{03}$, Gram $G_{\mathrm{adj}}$): $M_{11} = M_{22} = 0$, $M_{12} = \frac{3d+2}{d^2(d-1)^2(d+1)^2(d+2)}$, $M_{13} = M_{14} = M_{23} = M_{24} = \frac{3d+2}{d^3(d-1)(d+1)^2(d+2)}$, $M_{34} = \frac{2(7d^2+5d+2)}{d^4(d-1)(d+1)^2(d+2)(d+3)}$, and — including the exact $S_2$ Weingarten cross-term $-2\operatorname{Re}\mathbb E_U[U_{00}^* U_{01} U_{10} U_{11}^*] = +\frac{2}{d(d^2-1)}$ inside $\mathbb E_U[|U_{00}^* U_{01} - U_{10}^* U_{11}|^2] = \frac{2}{d(d+1)} + \frac{2}{d(d^2-1)} = \frac{2}{d^2 - 1}$ —*
     $$M_{33}^{\mathrm{true}}(d) \;=\; M_{44}^{\mathrm{true}}(d) \;=\; \frac{3d^4 + 11d^3 - 8d^2 - 10d - 4}{d^4(d-1)^2(d+1)^2(d+2)(d+3)}.$$
   *(All six trace identities vanish symbolically: $\operatorname{Tr}[K_B] \equiv 0$, $\operatorname{Tr}[K_B P_{01}] \equiv 0$, $\operatorname{Tr}[K_B P_{12}] \equiv M_{1,11} + (d^2-1)M_{33}^{\mathrm{true}}$, $\operatorname{Tr}[K_B P_{\mathrm{sing},12}] \equiv M_{1,11}$, plus $\mathrm{SWAP}_{02}$ and $\mathrm{SWAP}_{02}\mathrm{SWAP}_{13}$.)*

   *Substituting $d = t + 4$ ($t \ge 0$) and clearing positive denominators, every resulting integer polynomial in $t$ has **strictly positive** coefficients:*
   - *$\frac{6}{d^7} - \lambda_{(2,-2)}$ (min coeff `42`), $-\lambda_{(2,-1,-1)}$ (min coeff `14`), $-\lambda_{(1,1,-1,-1)}$ (min coeff `6`);*
   - *$\frac{3}{d^5} G_1^2 - M_1 \succ 0$ (Sylvester min coeffs `3` and `18`);*
   - *$\frac{9}{d^6} G_{\mathrm{adj}}^2 - M_{\mathrm{adj}}^{\mathrm{true}} \succ 0$ (block-diagonalized in the even/odd basis $(e_1 \pm e_2, e_3 \pm e_4)$; all four Sylvester shifted polynomials have strictly positive integer coefficients, min coeffs `6, 564, 12, 6`; generalized eigenvalue $d^6\lambda_{\max}(M_{\mathrm{adj}}^{\mathrm{true}}, G_{\mathrm{adj}}^2) \in [3.2061, 8.9532]$ for $d \in [4, 1000]$).*

   *Therefore, for **every** $d \ge 4$,*
   $$K_B^{(A; 1, 2)} \;\preceq\; K_B^+ \;:=\; \frac{6}{d^5}\big(P_{\mathrm{sing},01} + P_{\mathrm{sing},12}\big) + \frac{18}{d^6}\big(P_{01} + P_{23} + P_{12} + P_{03}\big) + \frac{6}{d^7}\, I_{d^4}.$$

   **Exact positivity dominance & repaired causal marginals:** Since $P_{V_A} = \frac{1}{2d^2}|V_A\rangle\langle V_A| \preceq I_{PAF}$ and $V_A \perp \mathcal U \oplus V_\perp$, $0 \preceq \sum_{t\ge k} Z_A^{(t)} = \frac{1}{2d^2}\sum_{t\ge k}\operatorname{Tr}_{PAF}[P_{V_A} W^{(t)}] \preceq \frac{1}{2d^2}\operatorname{Tr}_{PAF}[W] =: Z^{\mathrm{all}}_{1\dots K_1}$, a single normalized causal comb on $B_1 \to \dots \to B_{K_1}$. On every 2-slot causal marginal $Z = Z'_{012} \otimes I_3$ ($\operatorname{Tr} Z = d^2$, with $\mathcal E_+$ in all $m \notin \{j, k\}$), exact partial traces give $\operatorname{Tr}[P_{01} Z] = \operatorname{Tr}[P_{23} Z] = \operatorname{Tr}[P_{03} Z] = \mathbf{1}$, $\operatorname{Tr}[P_{\mathrm{sing},01} Z] = \mathbf{1/d^2}$, and $\operatorname{Tr}[P_{\mathrm{sing},12} Z] = d^{-2}\operatorname{Tr}[P_{12} Z] \le \mathbf{1}$ (attained on the wire comb).

   **Lemma 8.3 (Bell Monogamy + Adaptive Register-Saving Circuit for $P_{12}$).**
   *For all $d, M \ge 1$, $\|\sum_{k=1}^M \Pi_{\Phi^+}^{(0,k)}\|_{\mathrm{op}} \le 1 + \frac{M-1}{d}$.*
   *Proof:* Write $\Pi_{\Phi^+}^{(0,k)} = B_k^\dagger B_k$ where $B_k|\psi\rangle = \langle\Phi_d^+|_{0,k}\psi\rangle$. Then $B_j B_j^\dagger = I$ and $B_j B_k^\dagger = \frac{1}{d} U_{jk}$ ($j \ne k$, unitary swap), so $\sum_{j,k}\langle u_j|B_j B_k^\dagger|u_k\rangle \le (1 + \frac{M-1}{d})\sum_j\|u_j\|^2$. $\square$

   Fix $j$ and sample $b_m \sim \mathrm{Bern}(p_{\mathrm{id}})$ independently for $m = j+1, \dots, K_1$ to expand $\mathcal E_+ = p_{\mathrm{id}}\mathrm{id}_d + (1-p_{\mathrm{id}})\Omega$. Feed half of $|\Phi_d^+\rangle_{R, B_{j,O}}$ into $B_{j,O}$ and simulate $Z^{\mathrm{all}}$ forward: if $b_m = 0$, save $B_{m,I}$ intact into quantum memory and inject fresh $I_d/d$ into $B_{m,O}$; if $b_m = 1$, wire $B_{m,I} \to B_{m,O}$ identically. The reduced state on $(R, B_{k,I})$ for every $k > j$ with $b_k = 0$ is the exact conditional Choi state $\rho^{(j, k \mid \mathbf b)}$ (independent of $b_k$!). Applying Lemma 8.3 and taking $\mathbb E_{\mathbf b}$ gives $\sum_{k > j}\operatorname{Tr}[\Pi_{\Phi^+}^{(R, B_{k,I})}\rho^{(j,k)}] \le \frac{1}{1-p_{\mathrm{id}}}(1 + \frac{K_1 - 1}{d}) \le \frac{9}{8}(1 + \frac{K_1 - 1}{d})$. Since $\operatorname{Tr}[P_{12}^{(j,k)} Z^{\mathrm{all};(j,k)}] = d^2\operatorname{Tr}[\Pi_{\Phi^+}\rho^{(j,k)}]$, substituting Lemma 8.2 (including *both* $P_{\mathrm{sing},01}$ and $P_{\mathrm{sing},12}$!) yields

   $$\sum_{1 \le j < k \le K_1} d\,\operatorname{Tr}\!\big[K_B^+ Z^{\mathrm{all};(j,k)}\big] \;\le\; d\!\left[\frac{18}{d^6}\cdot\frac{9}{8} d^2 K_1\!\left(1 + \frac{K_1}{d}\right) + K_1^2\!\left(\frac{6}{d^5}(d^{-2} + 1) + \frac{54}{d^6} + \frac{6 d^2}{d^7}\right)\right] \;=\; O\!\big(K_1 d^{-3} + K_1^2 d^{-4}\big).$$

   Multiplying by $\operatorname{Tr}[\tilde W_{\perp\perp}] = O(d\varepsilon)$ and taking square roots yields $O\!\big(\frac{\sqrt{K\varepsilon}}{d} + \frac{K\sqrt{\varepsilon}}{d^{3/2}}\big)$.

3. **4-line closure of `C13*` / `C10` (pre-$A$ $\tilde S_B^{(t)}$ on $V_{S_k}^{\mathrm{adj}} \times \perp$):**
   For $K \le c_K d^{1/2}$, $g_\Phi \ge g_{\mathrm{adj}} \implies \Gamma_{B_j}^{-1} \preceq g_{\mathrm{adj}}^{-1} I_{d^2} = O(d) I_{d^2}$. For $j \ne k$, $\operatorname{Tr}_{B_k, F}(|S_d^{\mathrm{adj}(k)}\rangle\langle S_d^{\mathrm{adj}(k)}|) \preceq 2\operatorname{Tr}_{B_k, F}(|S_d^{(k)}\rangle\langle S_d^{(k)}|) + \frac{2}{d}\rho_{V_A}$ with $\operatorname{Tr}_{B_k, F}(|S_d^{(k)}\rangle\langle S_d^{(k)}|) = d(\rho_{V_A})_{p_C=0} + I_{P_T A_I A_O}$. Using $H_0 = c_\phi P_\Phi + c_{\mathrm{adj}} P_{\mathrm{adj}}$ ($c_\phi = O(d^{-5}), c_{\mathrm{adj}} = O(d^{-6})$), multiplying by $g_{\mathrm{adj}}\cdot d\cdot g_{\mathrm{adj}}^{-1} = O(d)$ and outer $\Gamma_{B_j}^{-1}$ yields $O(K d^{-4})$ on $P_\Phi$ and $O(d^{-3})$ on $P_{\mathrm{adj}}$ (the $I_{P_T A_I A_O}$ piece gives $O(K d^{-5} + d^{-5})$ via $\operatorname{Tr}[\bar L_B^2] = O(d^{-5})$). Hence $\|\tilde L_B^{(j)}|\tilde w_{S_k}\rangle\| = O(d^{-3/2})|e_k^{\mathrm{obl}}|$; summing over $j \ne k$ and $t$ and pairing with $\sqrt{\operatorname{Tr}[\tilde W_{\perp\perp}]} = O(\sqrt{d\varepsilon})$ gives **$O\!\big(\frac{K^2\sqrt{\varepsilon}}{d\sqrt{N}} + \frac{K^2\varepsilon}{d}\big)$**. Same-slot $j = k$ gives $\|\tilde L_B^{(j)}|\tilde w_{S_j}\rangle\| = O(d^{-1/2})|e_j^{\mathrm{obl}}|$ directly from $\|\bar L_B\|_{\mathrm{op}} = O(d^{-3})$, summing via Cauchy–Schwarz to **$O\!\big(\frac{K\sqrt{\varepsilon}}{\sqrt{N}} + K\varepsilon\big)$**. (For $V_{R_l} \times \perp$, crude $\|\tilde L_o^{(j)}\|_{\mathrm{op}} = O(d^{-1})$ paired with $E_{\mathrm{rep}} = O(\frac{K^3}{d^2 N} + \frac{K^3}{d^2}\varepsilon)$ gives **$O\!\big(\frac{K^3\sqrt{\varepsilon}}{d\sqrt{N}} + \frac{K^3\varepsilon}{d}\big)$**.)

**Step 8 (Complete all-$d$ analytic proofs of all seven secondary cross-norms).**
Recall $\mathbb E_{u\sim\mathrm{Haar}(S^{2d-1})}[|u\rangle\langle u|^{\otimes k}] = \frac{1}{d(d+1)\cdots(d+k-1)}\sum_{\pi\in S_k} P_\pi$ ($k \le 4$), with $\Gamma$-weights $g_\Phi^{-1} = \frac{9K}{d}$, $(g_\Phi g_{\mathrm{adj}})^{-1/2} = O(\sqrt{K})$, $g_{\mathrm{adj}}^{-1} = O(d)$. Every $V \in \{\tilde V_l\}$ satisfies $\operatorname{Tr}(V) = 0$, $\|V\|_F = \sqrt{d}$, $\|V\|_{\mathrm{op}} \le \sqrt{3/2}$ (non-unitary!). *(Convention: with $|V\rangle\rangle_{x,y} = V_{y,x}$, $\langle u|V|u\rangle$ abbreviates $\langle u|V^\top|u\rangle$.)*

1. **`Op_B(V)`** ($k = 2, 3$): $\mathrm{Op}_B(V) = \frac{d}{d-1}\mathbb E_u[\langle u|V|u\rangle |u^* u\rangle\langle u^* u|]$. Then $(P_\Phi, P_\Phi) = 0$; $\mathrm{Op}_B(V)|\Phi\rangle = \frac{1}{\sqrt{d}(d^2-1)}|V\rangle\rangle \implies \|P_{\mathrm{adj}}\mathrm{Op}_B(V)P_\Phi\|_{\mathrm{op}} = \frac{1}{d^2-1}$. On traceless $X, Y$, only the two 3-cycles survive: $\langle Y|\mathrm{Op}_B(V)|X\rangle = \frac{1}{(d^2-1)(d+2)}\operatorname{Tr}(Y^\dagger\{V, X\})$, so $\|P_{\mathrm{adj}}\mathrm{Op}_B(V)P_{\mathrm{adj}}\|_{\mathrm{op}} \le \frac{2\|V\|_{\mathrm{op}}}{(d^2-1)(d+2)} = O(d^{-3})$. $\Gamma$-weighted norm: **$O(\sqrt{K}/d^2)$**.
2. **`Op_A(V)`** ($k = 2, 3$): $\mathrm{Op}_A(V) = \frac{d}{d-1}\mathrm{Op}_B(V) - \frac{1}{(d-1)^2(d+1)}(V^\top \otimes I_d)$. Then $(P_\Phi, P_\Phi) = 0$, $\|P_{\mathrm{adj}}\mathrm{Op}_A(V)P_\Phi\|_{\mathrm{op}} = \frac{1}{d^2-1}$, $\|P_{\mathrm{adj}}\mathrm{Op}_A(V)P_{\mathrm{adj}}\|_{\mathrm{op}} \le \frac{(3d+2)\|V\|_{\mathrm{op}}}{(d-1)^2(d+1)(d+2)} = O(d^{-3})$. $\Gamma$-weighted norm: **$O(\sqrt{K}/d^2)$**.
3. **`T_B, T_A` (`C5a, C5b`, $k = 2, 3$):** With prefactor $M_{C5} = \sqrt{d/(d^2-1)}$: $(P_\Phi, P_\Phi) = 0$; $T_A|\Phi\rangle = T_B|\Phi\rangle$ has norm $\frac{1}{\sqrt{d(d^2-1)}}$ ($P_{\mathrm{adj}} \to P_\Phi$ has norm $\le d^{-3/2}$), weighted by $M_{C5}(g_\Phi g_{\mathrm{adj}})^{-1/2} = O(\sqrt{K/d}) \implies$ **$O(\sqrt{K}/d^2)$** (`C5a`). On $(P_{\mathrm{adj}}, P_{\mathrm{adj}})$, $\|P_{\mathrm{adj}} T_B P_{\mathrm{adj}}\|_{\mathrm{op}} = \frac{\sqrt{2(d^2-4)/d}}{(d^2-1)(d+2)} = O(d^{-5/2})$, and $T_A$ adds $-\frac{1}{(d-1)^2(d+1)}$ times $X \mapsto (Y, Z) \mapsto \operatorname{Tr}(Y^\dagger Z^\dagger X)$ (norm $\le \sqrt{d}$), giving $O(d^{-5/2})$; times $M_{C5} g_{\mathrm{adj}}^{-1} = O(\sqrt{d}) \implies$ **$O(d^{-2})$** (`C5b`).
4. **`DiagA(V)`** ($k = 2, 3, 4$, valid for **non-unitary** $\tilde V_l$, with repaired constant-$d$ coefficient):
   - *Constant-$d$ piece:* exact **$-\frac{1}{d-1} P_\Phi + \frac{1}{(d-1)^2(d+1)} P_{\mathrm{adj}}$** ($\Gamma$-weighted $O(K/d^2)$).
   - *$-\langle u|V^\dagger V|u\rangle$ piece:* write $V^\dagger V = I + M_0$ ($\operatorname{Tr} M_0 = 0, \|M_0\|_{\mathrm{op}} \le 1/2$); contributes $+\frac{1}{d(d-1)} P_\Phi$ plus $O(K/d^3 + \sqrt{K}/d^3)$ $\Gamma$-weighted.
   - *$-(d-1)|\langle u|V|u\rangle|^2$ piece ($k = 4$):* $(P_\Phi, P_\Phi) = +\frac{1}{d(d+1)}$ (combining with the two pieces above to exact $-\frac{1}{d-1} + \frac{1}{d(d-1)} + \frac{1}{d(d+1)} = -\frac{1}{d+1}$!); $(P_\Phi, P_{\mathrm{adj}}) = O(d^{-3})$; on $(P_{\mathrm{adj}}, P_{\mathrm{adj}})$, each of the $24$ permutations $\pi \in S_4$ yields norm $\le \|V\|_F^2 = d$, divided by $d^{\overline 4} \implies O(d^{-3})$ ($\Gamma$-weighted $O(d^{-2})$). Total $\Gamma$-weighted norm: **$O(K/d^2)$**.
5. **`R_B(V_1, V_2), R_A(V_1, V_2)`** ($k = 2, 3, 4$): $R_B(V_1, V_2) \equiv \mathrm{Op}_B(V_2 V_1^\dagger - (G_R)_{12} I)$ ($\Gamma$-weighted **$O(\sqrt{K}/d^2)$**); $R_A(V_1, V_2)$ decomposes identically to `DiagA` with $V^\dagger V \to V_2 V_1^\dagger$ (trace $d(G_R)_{12}$) and $|\langle u|V|u\rangle|^2 \to \langle u|V_1^\top|u\rangle^* \langle u|V_2^\top|u\rangle$ ($\Gamma$-weighted **$O(K/d^2)$**).
6. **`N_B, N_A`** ($k = 2, 3, 4$, with **true conjugation** $\Pi_a^* \otimes \Pi_a \otimes \Pi_a \otimes \Pi_a^*$ in `N_A` $p_C = 1$): prefactor $M_{S_2, S_3} g_{\mathrm{adj}}^{-1} = \frac{1}{1-c^2} = O(1)$. In `N_B`, only 1 wire is conjugated, so every $\pi \in S_3$ produces at most one $|I\rangle\rangle\langle\langle I|$ (norm $d$) $\implies \|N_B\|_{\mathrm{op}} \le \frac{6d}{(d-1)(d+1)(d+2)} = O(d^{-2})$. In `N_A`, $p_C = 0$ gives $O(d^{-2})$; $p_C = 1$ has 2 conjugated wires ($\Pi_a^* \otimes \Pi_a \otimes \Pi_a \otimes \Pi_a^*$), so every $\pi \in S_4$ obeys $\|P_\pi^{T_{0,2}}\|_{\mathrm{op}} \le d^2$ (attained at $\pi = (1, 0, 3, 2)$) $\implies \|p_C = 1\|_{\mathrm{op}} \le \frac{24 d^2}{(d-1)(d+1)(d+2)(d+3)} = O(d^{-2})$.
7. **`RS_B(V_1), RS_A(V_1)`** ($k = 2, 3, 4$): In `RS_B`, $V_1^\dagger$ factors out on $B_{2,O}$, reducing to $\|V_1\|_{\mathrm{op}}\|T_B^\dagger\|$ ($\Gamma$-weighted $\times M_{R_l, S_k} = O(\sqrt{K}/d^2)$). In `RS_A`, $p_C = 0$ gives $O(d^{-3/2})$ on $P_\Phi$ ($\Gamma$-weighted $O(K/d^3)$) and $O(\sqrt{K}/d^2)$ on $P_{\mathrm{adj}}$; in $p_C = 1$ ($k = 4$), $\operatorname{Tr}(V_1) = 0$ kills $\pi(0) = 0$, and every remaining $\pi \in S_4$ has operator norm $\|\mathrm{RSA}_\pi\|_{\mathrm{op}} \le \|V_1\|_F \cdot d = d^{3/2}$, divided by $d^{\overline 4} \implies O(d^{-5/2})$, times $M_{R_l, S_k} g_{\mathrm{adj}}^{-1} = O(\sqrt{d}) \implies$ **$O(d^{-2})$**. Also $\langle V_{S_k}^{\mathrm{adj}}|\tilde L_B^{(j)}|V_{S_k}^{\mathrm{adj}}\rangle \equiv 0$, while $\langle V_{S_k}^{\mathrm{adj}}|\tilde L_A^{(j)}|V_{S_k}^{\mathrm{adj}}\rangle$ has exact $\Gamma$-weighted entries $-\frac{9K}{d(d+1)}$ on $P_\Phi$ and $+\frac{1}{(1-c^2)d(d+1)}$ on $P_{\mathrm{adj}}$ (contributing $O(\frac{K^2}{d^2} E_1)$ in `C4`).

**Step 9 (Complete repaired error-term ledger & exponent optimization).**
Compare every term in $\mathbb E[\mathbf 1_{\mathrm{good}}\sum_t \operatorname{Tr}[(\tilde S_A^{(t)} + \tilde S_B^{(t)})\tilde W^{(t)}]] = 0$ against the signal $\frac{d-2}{d(1-c^2)} E_1 = \Omega(K/N) - O(K\varepsilon)$, writing $N = d^n$, $K = d^b$ ($0 \le b \le 1/2$), $\varepsilon = d^{-a}$ ($a \in [2, 6]$):

| ID | Term | Repaired upper bound | Exponent constraint ($\ll K/N$) |
| :--- | :--- | :--- | :--- |
| **C1** | Signal Bernstein & $(\perp, \perp)$ of $\tilde S_A, \tilde S_B$ | $O(K\varepsilon)$ | **$n < a$** |
| **C2** | Diagonal $(V_A, \perp)$ leakage ($\tilde S_A, \tilde S_B$) | $O(\sqrt{K\varepsilon}/d)$ | **$n < 1 + \frac{b}{2} + \frac{a}{2}$** |
| **C3** | Pre-$A$ cross $(V_A, \perp)$ leakage (Lemmas 8.2–8.3) | $O(K\sqrt{\varepsilon}/d^{3/2})$ | $n < \frac{3}{2} + \frac{a}{2}$ |
| **C4** | Oblique angles, `DiagSA`, $N_o$, `DiagA`, $R_o$, $RS_o$ | $O\!\big(\frac{K^3}{d^2}\frac{K}{N} + K\varepsilon\big)$ | $b < 2/3$ |
| **C5a** | $\langle V_A|\tilde L_o^{(j)}|V_{S_k}^{\mathrm{adj}}\rangle$ ($j\ne k$, $P_\Phi^{(B_j)}$ piece, $O(\frac{\sqrt{K}}{d^2})|e_k|$) | $O(K^{5/2}/(d^2\sqrt{N}))$ | **$n < 4 - 3b$** |
| **C5b** | $\langle V_A|\tilde L_o^{(j)}|V_{S_k}^{\mathrm{adj}}\rangle$ ($j\ne k$, $P_{\mathrm{adj}}^{(B_j)}$ piece, $O(\frac{1}{d^2})|e_k|$) | $O(K^2/(d^2\sqrt{N}))$ | $n < 4 - 2b$ |
| **C6** | $\langle V_A|\tilde L_o^{(j)}|V_{R_l}\rangle$ ($\Gamma$-weighted `Op_o` $= O(\sqrt{K}/d^2)$) | $O\!\big(\frac{K^{7/2}}{d^3\sqrt{N}} + \frac{K^{7/2}\sqrt{\varepsilon}}{d^3}\big)$ | $n < \min(6 - 5b,\; 3 - \frac{5}{2}b + \frac{a}{2})$ |
| **C7** | Same-slot $M_{\mathrm{test}}$ Bernstein ($\frac{2}{cd}|f_j^{(1)}|$, $\times K$) | $O\!\big(\frac{K}{dN} + \frac{K^{3/2}\varepsilon^{1/2}}{d N^{1/4}}\big)$ | $n < \frac{2}{3}(2 - b + a)$ |
| **C8** | Same-slot $M_{\mathrm{test}}$ $(V_A, \perp)$ leakage ($\|T_3\|_{\mathrm{op}} = O(c/d)$, $c$ cancels!) | $O(K\sqrt{\varepsilon}/d^2)$ | $n < 2 + \frac{a}{2}$ |
| **C9** | $M_{\mathrm{test}}$ cross $V_A \times V_{S_k}^{\mathrm{adj}}$, $V_A \times V_{R_l}$ (single-pair $\frac{1}{\sqrt{d^2-1}}$), $(V_{S_k}, \perp)$, $(\perp,\perp)$ | $O\!\big(\frac{K^2}{d^2\sqrt{N}} + \frac{K^{7/2}}{d^3\sqrt{N}} + \frac{K^{7/2}\sqrt{\varepsilon}}{d^3} + \frac{K^{5/2}\sqrt{\varepsilon}}{d^2\sqrt{N}} + \frac{K^{3/2}\varepsilon}{d}\big)$ | dominated by C5a, C6, C1 |
| **C10** | $(V_{S_k}, \perp)$ (`C13*`) & $(V_{R_l}, \perp)$ leakage of $\tilde S_A, \tilde S_B$ | $O\!\big(\frac{K\sqrt{\varepsilon}}{\sqrt{N}} + \frac{K^2\sqrt{\varepsilon}}{d\sqrt{N}} + \frac{K^3\sqrt{\varepsilon}}{d\sqrt{N}} + \frac{K^3\varepsilon}{d} + K\varepsilon\big)$ | $n < \min(a,\; 2 - 4b + a,\; 1 - 2b + a) = a$ *(for $b \le \frac{1}{2}$, small $c_K$)* |

*(In `C8`, $\tilde Q_j := \mathbb E_{U,R_j}[d|U^*\rangle\rangle\langle\langle U^*|\otimes \Gamma_{B_j}^{-1/2}|V_j^*\rangle\rangle\langle\langle V_j^*|\Gamma_{B_j}^{-1/2}\otimes |\psi_{\tilde S_j}\rangle\langle\psi_A|]$ obeys $\tilde Q_j^\dagger P_{V_A} = 0$, $P_\perp \tilde Q_j^\dagger P_{V_{S_j}^{\mathrm{adj}}} = 0$, $\tilde Q_j P_{\mathcal U} = 0$, $P_\perp \tilde Q_j P_{V_A(\Phi^{(j)})} = 0$, and $P_\Phi \tilde Q_j P_{V_A(\mathrm{adj}^{(j)})} = 0$ by $\operatorname{Tr}(\tilde V_+^2) = 0$, leaving only $T_3$ of norm $\frac{\sqrt{2}\,c}{\sqrt{(1-c^2)(d^2-4)}}$; dividing by $cd$ cancels $c$ identically! Also in `C10`, at $b = 1/2$, $K^2/d \le c_K^2$ and $K^3\sqrt{\varepsilon}/(d\sqrt{N}) = (K^2/d)\cdot K\sqrt{\varepsilon}/\sqrt{N} \le c_K^2 K\sqrt{\varepsilon}/\sqrt{N}$, matching `C1`.)*

The three binding constraints across all $a \in [2, 6]$ are **C1** ($n < a$), **C2** ($n < 1 + \frac{b}{2} + \frac{a}{2}$), and **C5a** ($n < 4 - 3b$):
- For $a \in [2, 5/2]$: $b = a - 2 \in [0, 1/2]$ yields **$n = a$** (`C1 = C2`, with `C5a` $= 10 - 3a \ge 5/2 \ge a$, `C6` $\ge \min(3.5, 3) > 2.5$, `C7` $= \frac{8}{3} > a$).
- For $a \in [5/2, 6]$: balancing $1 + \frac{b}{2} + \frac{a}{2} = 4 - 3b$ yields $b = \frac{6 - a}{7} \in [0, 1/2]$ and **$n = \frac{10 + 3a}{7}$** (with `C1` $= a \ge n$, `C3` $= \frac{3}{2} + \frac{a}{2} > n$, `C6` $> n$, and `C7` $= \frac{16 + 16a}{21} > n$).

Choosing small enough universal constants $c_K, c_* > 0$ forces the sum of all error terms to be strictly less than $\frac{1}{4} E_1 \le \frac{d-2}{d(1-c^2)} E_1$, contradicting (18). $\square$
