# Sharpened Upper Bounds, Two-Sided Qubit Mixtures, Known-Basis Schur Bounds, Metrological Barriers, and Rotated Werner–Holevo Families

> **Status:** Exploratory, self-contained analytical proofs and certified SDP benchmarks (covering **ASB-23**, **ASB-24**, **ASB-25**, and **ASB-26** in [RESULTS.md](../RESULTS.md)), with exact zero-residual rational ($\mathbb Q$) Schur dual certificate in [`evidence/thm3_schur_rational_cert.json`](../evidence/thm3_schur_rational_cert.json), checked by [`checks/verify_rational_certs.py`](../checks/verify_rational_certs.py). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.**

---

## Contents

1. [Summary and Scope](#1-summary-and-scope)
2. [Sharpened Universal dPBT Upper Bounds and Error-Metric Comparison (`ASB-23`)](#2-sharpened-dpbt-upper-bounds)
3. [Two-Sided Upper Bounds: $C_{u3}^{\Phi^+}$ and Beating Qubit dPBT for All $q \ge 3$ (`ASB-23`)](#3-two-sided-upper-bounds)
4. [Restricted Channel Classes and Known-Basis Schur / Dephasing Channels (`ASB-24`)](#4-known-basis-schur-channels)
5. [Complementary Barriers, Small-$q$ Minimax, Local QFI No-Go, and Hidden-Basis Dephasing (`ASB-25`)](#5-complementary-barriers-qfi-dephasing)
6. [High-Rank Rotated Werner–Holevo Switch Families (`ASB-26`)](#6-rotated-werner-holevo-families)

---

<a id="1-summary-and-scope"></a>
## 1. Summary and Scope

Conventions match [05-precision-and-joint-lower-bounds.md](05-precision-and-joint-lower-bounds.md): $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$, half diamond distance $\frac{1}{2}\|\mathcal E - \mathcal F\|_\diamond$, Uhlmann **squared** fidelity $F(\rho, \sigma) := \|\sqrt{\rho}\sqrt{\sigma}\|_1^2$, normalized Choi state $J(\Phi) := (\mathrm{id}_d \otimes \Phi)(|\Phi_d^+\rangle\langle\Phi_d^+|)$ (writing $J_{\mathrm{un}}(\Phi) = d\,J(\Phi)$ when unnormalized), and vectorization $|W\rangle := d^{-1/2}\sum_{a,b} W_{ba}|a\rangle|b\rangle$.

| ID | Section / Result | Headline Statement | Status |
| :--- | :--- | :--- | :--- |
| **ASB-23** | [§2](#2-sharpened-dpbt-upper-bounds) Sharpened dPBT & metrics | $n_{\mathrm{sharp}}$ gives $N+1 \sim \frac{3\pi}{2} d^2/\sqrt{\varepsilon} \approx 4.712\,d^2/\sqrt{\varepsilon}$ ($2\sqrt{2}\times$ tighter than `ASB-06`); continuum gap-box gives $N \sim 2.065\,d^2/\sqrt{\varepsilon}$ ($6.45\times$); `ASB-07` saves slot 1; uniform converse $1 - F_d^*(N) \ge \frac{1}{154}(\frac{d^2-1}{N+d^2-2})^2$; error-metric table rules out $\Omega(d^2/\varepsilon)$ in half-diamond norm | Proved (analytical) |
| **ASB-23** | [§3](#3-two-sided-upper-bounds) Thms. 3.1–3.2 ($C_{u3}^{\Phi^+}$ & $\mathcal M_N$) | $C_{u3}^{\Phi^+}$ obeys full-diamond error $\le \frac{1}{2}(1 - \lambda_{\min}(d\operatorname{Tr}_{\mathrm{out}}(J(B)^2))) \le \frac{1}{2}(1-d^{-2})$ ($d=2$: $3/8$); **disproof** of naive $d \ge 3$ rank-$r$ bound $\frac{1}{2}(1-1/r)$ via explicit rank-2 counterexample giving $\frac{1}{2}(1-1/d)$; $\mathcal M_N = \alpha C_{u3}^{\Phi^+} + (1-\alpha)\mathrm{dPBT}(1, N)$ strictly beats $\sin^2(\frac{\pi}{q+1})$ for **every** $q \ge 3$ (analytic `0.31998` at $q=3 < q=4$ dPBT `0.34549`!) | Proved (8-line Bell-basis RSW proof) |
| **ASB-24** | [§4](#4-known-basis-schur-channels) Thms. 4.1–4.2, Prop. 4.3 (Schur) | Known-basis Schur / dephasing upper bound $N+1 \sim \pi d/\sqrt{\varepsilon}$; exact **zero-residual $\mathbb Q$** qubit lower bound (`thm3_schur_rational_cert.json`, 3.8 KB, $\gamma_0^{\mathrm{Schur}} = 7/48$): $MN \ge 0.02012\,\varepsilon^{-1/2}$, $M=1: N \ge 0.03297\,\varepsilon^{-1/2}$; high-$d$ tight adaptive $U(1)^d$ `dSAR` converse $F \le \frac{1}{d} + \frac{d-1}{d^2}\min(m,d)$, giving $q_B = \Omega(\delta^4 d)$ & $MN = \Omega(\min(d, 1/\varepsilon))$ | Proved + exact $\mathbb Q$ certificate |
| **ASB-25** | [§5](#5-complementary-barriers-qfi-dephasing) Props. 5.1–5.4 | Flagged rank-2 speedup $q_B = \lceil\log_2(1/\varepsilon)\rceil$ (unknown-$y$: $\le \frac{1}{e(q_B-1)}$); chained Thm. 5 nonzero saturation floors; small-$q$ $\mathrm{SU}(2)$-covariant minimax table; universal local QFI no-go ($\le 4\times$, fixed Casimir sum); hidden-basis dephasing heralded $O(d/p)$ & unconditional Zeno $\le 1/d$ + parallel $\chi^2$ identity | Proved *(+ empirical numerics explicitly marked)* |
| **ASB-26** | [§6](#6-rotated-werner-holevo-families) Props. 6.1–6.7, Thms. 6.4 & 6.8 | Rotated Werner–Holevo ($\mathrm{COE}(d)$ & $\mathrm{CUE}(d)$): exact unit coherence at rank $\Theta(d^2)$, SQL QFI $\le 8q(d-1)$, memoryless 1-slot no-go, adaptive measure-and-operate $\Omega(\delta^2 d^2)$, exact $d=2, q=2$ SDP (`prod_bell = 74/135`!), $B_{3,3}(d)$ `COE` SDP $d=2..10$ (`ch_seq > st_par` at $d \ge 6$ + unbalanced PBT mechanism), **corrected** `CUE` $q=2$ table ($v_2 - v_1 \approx \frac{1}{4d}$), exact `CUE` 2nd-moment bound $\mathbb E[\tilde H_{\mathcal R}^2] \preceq d^{-2} I_M$ | Proved + certified SDPs *(primal LBs noted at $d=10,20$)* |

---

<a id="2-sharpened-dpbt-upper-bounds"></a>
## 2. Sharpened Universal dPBT Upper Bounds and Error-Metric Comparison (`ASB-23`)

### 2.1 Self-Contained Identity $F_d^*(n+1) = F_{\mathrm{est, par}}^*(n)$ and Diamond-Norm Exactness

For any $\mathrm{SU}(d)$-covariant depolarizing channel $\Lambda(\rho) = (1-p)\rho + p\frac{I_d}{d}$, its Choi state is $J(\Lambda) = (1-a)\Pi_{\Phi^+} + a\frac{I - \Pi_{\Phi^+}}{d^2 - 1}$ with $a = p(1 - d^{-2}) = 1 - F_{\mathrm{ent}}(\Lambda)$. Unitary covariance guarantees $|\Phi_d^+\rangle$ maximizes the diamond norm (purifying the $\mathrm{SU}(d)$-twirl of any $|\psi\rangle_{SR}$ with a classical flag and applying data processing), so

$$\frac{1}{2}\|\Lambda - \mathrm{id}_d\|_\diamond \;=\; \frac{1}{2}\|J(\Lambda) - \Pi_{\Phi^+}\|_1 \;=\; 1 - F_{\mathrm{ent}}(\Lambda)$$

with **no square-root loss**. *(Source note: Christandl et al. [arXiv:1809.10751](https://arxiv.org/abs/1809.10751) Prop. 1.7 Eq. (1.9) and Cor. 3.5 give the exact factor $2(1 - F(\Lambda))$, whereas their Appendix Lemma D.3 Eq. (D.3) contains a harmless typo printing $2(1 - \sqrt{F}(\Lambda))$; likewise their Eq. (1.5) writes $\mathrm{OS}_d$ for the $(d-1)$-dimensional ordered simplex $\mathrm{OS}_{d-1}$.)*

To pass directly from $n$-call parallel unitary estimation to $(n+1)$-port optimal dPBT (matching Yoshida et al. [arXiv:2408.11902v3](https://arxiv.org/abs/2408.11902v3) Thm. 1), compare Christandl et al. Eq. (3.8) ($N = n + 1$, setting $w_\mu := \sqrt{c_\mu d_\mu m_{d,\mu}/d^N}$) with Yang–Renner–Chiribella (YRC, [arXiv:2007.10363](https://arxiv.org/abs/2007.10363), Eq. (B14)):

$$F_d^*(n+1) \;=\; \frac{1}{d^2}\max_{\|w\|_2=1,\, w \ge 0}\sum_{\alpha \vdash_d n}\!\left(\sum_{\mu = \alpha + \square} w_\mu\right)^2 \;=\; \frac{1}{d^2}\big\|A_{n, n+1}^{(d)}\big\|_{\mathrm{op}}^2 \;=\; \frac{1}{d^2}\max_{\|v\|_2=1,\, v \ge 0}\big\|(A_{n, n+1}^{(d)})^\top v\big\|_2^2 \;=\; F_{\mathrm{est, par}}^*(n),$$

where $A_{n, n+1}^{(d)}$ is the entrywise nonnegative $0$–$1$ bipartite Young-lattice adjacency matrix between partitions $\alpha \vdash_d n$ and $\mu \vdash_d n+1$ (Perron–Frobenius guarantees nonnegative singular vectors). Note also that all partitions $\lambda \vdash_d k$ induce pairwise inequivalent $\mathrm{SU}(d)$-irreps (if $\lambda_i - \tilde\lambda_i = c$ for all $i$, summing gives $dc = k - k = 0 \implies c = 0$).

### 2.2 Non-Asymptotic $2\sqrt{2}\times$ Constant Sharpening (`n_sharp`) and Harmless YRC $M = 1$ Note

**Proposition 2.1 (Sharpened Universal Single-Slot dPBT Query Count).**
*For all $d \ge 2$ and $\varepsilon \in (0, 1]$, define the integers*

$$M(d, \varepsilon) \;:=\; \max\!\left\{2,\; \left\lceil \frac{\pi(d - 1)}{d\sqrt{\varepsilon}} \right\rceil\right\}, \qquad n_{\mathrm{sharp}}(d, \varepsilon) \;:=\; \frac{\big((3d - 2)M(d, \varepsilon) - d + 2\big)(d - 1)}{2}.$$

*Then $N := n_{\mathrm{sharp}}(d, \varepsilon) + 1$ port calls to $B$ and $1$ online call to $A$ (total $N + 1 = n_{\mathrm{sharp}}(d, \varepsilon) + 2$ queries, compiled as $\mathcal S_d[A, B \circ T_N]$ per [02-optimized-pbt-upper-bound.md](02-optimized-pbt-upper-bound.md)) simulate $\mathcal S_d[A, B]$ within half-diamond error $\le \varepsilon$, with asymptotic leading count*

$$N + 1 \;\sim\; \frac{3\pi}{2}\,\frac{d^2}{\sqrt{\varepsilon}} \;\approx\; 4.712\,\frac{d^2}{\sqrt{\varepsilon}} \qquad \big(2\sqrt{2}\times\text{ fewer queries than `ASB-06`'s } 3\pi\sqrt{2} \approx 13.329\,\tfrac{d^2}{\sqrt{\varepsilon}}\big).$$

*Proof.* First check integrality of $n_{\mathrm{sharp}}$: if $d$ is odd, $d - 1$ is even; if $d$ is even, $(3d - 2)M - d + 2$ is even. Set the YRC hyper-cube $S_{\mathrm{Young}}$ with side length $M \ge 2$ and residual $n_0 = 0$ (every row gap satisfies $\lambda_i - \lambda_{i+1} \ge 2 > 0$ and $\lambda_d = (d-1)(M-1) - \sum_{i=1}^{d-1}\tilde\lambda_i \ge 0$). On the normalized discrete sine weights $g_k := \frac{2}{M}\sin^2\!\big(\frac{(k+1)\pi}{M}\big)$ ($k = 0, \dots, M-1$, $\sum_{k=0}^{M-1} g_k = 1$ for every $M \ge 2$), the product-to-sum identity $2\sin A\sin B = \cos(A-B) - \cos(A+B)$ yields the **exact** overlap defect

$$\epsilon_g \;:=\; 1 - \sum_{k=0}^{M-2}\sqrt{g_k g_{k+1}} \;=\; \frac{M - 1}{M}\!\left(1 - \cos\frac{\pi}{M}\right) \;\le\; \frac{\pi^2}{2 M^2}$$

($2\times$ tighter than YRC Eq. (B35)'s $\pi^2/M^2$). Across the $\binom{d}{2}$ lattice edges $e_i - e_j$, the Dirichlet energy yields

$$1 - F_d^*(n_{\mathrm{sharp}} + 1) \;\le\; \frac{2(d - 1)^2 \epsilon_g - (d-1)(d-2)\epsilon_g^2}{d^2} \;\le\; \frac{2(d - 1)^2}{d^2}\,\epsilon_g \;\le\; \frac{\pi^2(d - 1)^2}{d^2 M^2} \;\le\; \varepsilon. \qquad \square$$

- *Sample total query counts ($N + 1$):* $(d=2, \varepsilon=0.1)$: `31` $\to$ **`12`** (exact qubit dPBT optimum: `9`; Li §4.4: `80`); $(d=2, \varepsilon=0.01)$: `91` $\to$ **`34`** (exact qubit optimum: `31`; Li §4.4: `800`); $(d=16, \varepsilon=0.01)$: `28,742` $\to$ **`10,247`** (`9,902` using exact $\cos(\pi/M)$; Li §4.4: `96,000`). Beats Li §4.4's $4d^2/\varepsilon$ for all large $d$ whenever $\varepsilon < (8/(3\pi))^2 \approx 0.7205$ (vs. $0.090$).
- *Harmless YRC Eq. (B34) $M = 1$ edge case:* In YRC Appendix B with $M = \lfloor \frac{1}{3d-2}(\frac{2n}{d-1} + d - 2)\rfloor$, for $d \ge 3$ and $2d(d-1) \le n \le \lfloor\frac{5d^2-7d+2}{2}\rfloor$ (e.g. $n=12$ at $d=3$, $n\in[24,26]$ at $d=4$), $M = 1$ and $g_0 = 2\sin^2(\pi/2) = 2 \ne 1$ is unnormalized. This is completely harmless to YRC Theorem 2 and `ASB-06`: whenever $M \le 1$, $\frac{2a_d^2}{n^2} \ge 11.94 > 1$ is vacuously true, and for every $\varepsilon \in (0, 1]$ the choice $n = \lceil a_d\sqrt{2/\varepsilon}\rceil$ forces $M \ge 5$ (and `n_sharp` explicitly enforces $M \ge 2$).
- **`ASB-07` slot-1 saving (sequential forward random dilation):** In an $m$-slot sequential forward random-dilation simulator ([02-optimized-pbt-upper-bound.md](02-optimized-pbt-upper-bound.md) §3), slot $k = 1$'s input is already available before querying $\Lambda$, so only $m - 1$ dPBT blocks are needed alongside 1 direct call inside Yoshida et al.'s parallel random-dilation superchannel ([arXiv:2512.21260v2](https://arxiv.org/abs/2512.21260v2), Thm. 3): total query count is **$1 + (m - 1)\big(n_{\mathrm{sharp}}(d_{\mathrm{in}}, \varepsilon/(m - 1)) + 1\big) = O(m^{3/2} d_{\mathrm{in}}^2/\sqrt{\varepsilon})$** (at $m = 2$, cutting $2N(\varepsilon/2)$ to $N(\varepsilon) + 1$, an extra $2\sqrt{2}\times$ reduction).

### 2.3 Continuum Gap-Box Constant ($2.065\,d^2/\sqrt{\varepsilon}$) and Uniform $(d, N)$ dPBT Converse

1. **Continuum Dirichlet Laplacian gap-box ($6.45\times$ asymptotic reduction over `ASB-06`):** In gap coordinates $s_i := x_i - x_{i+1} \ge 0$ ($1 \le i \le d - 1$), the ordered simplex $\mathrm{OS}_{d-1} = \{x_1 \ge \dots \ge x_d \ge 0,\; \sum x_i = 1\}$ contains the box $\prod_{i=1}^{d-1}[0, \ell_i]$ whenever $\sum_{i=1}^{d-1} i\ell_i \le 1$ (since $x_d = (1 - \sum_{i=1}^{d-1} i s_i)/d \ge 0$). The linear map $x \mapsto s$ has constant Jacobian, and the product sine test function $f(s) = \prod_{i=1}^{d-1}\sqrt{2/\ell_i}\sin(\pi s_i/\ell_i)$ has vanishing cross integrals $\int \phi_i\phi_i' = 0$, giving Rayleigh quotient $2\pi^2\sum_{i=1}^{d-1}\ell_i^{-2}$. Minimizing via Hölder's inequality ($\ell_i \propto i^{-1/3}$) gives
   $$\lambda_1(\mathrm{OS}_{d-1}) \;\le\; 2\pi^2\!\left(\sum_{i=1}^{d-1} i^{2/3}\right)^3 \;\sim\; \frac{54\pi^2}{125}\, d^5,$$
   so Christandl et al. ([arXiv:1809.10751](https://arxiv.org/abs/1809.10751), Thm. 1.4) gives $1 - F_d^*(N) \le \frac{54\pi^2}{125}\frac{d^4}{N^2}(1 + o_d(1)) + O_d(N^{-3}) \approx 4.264\,d^4/N^2$ (exact $\pi^2/N^2$ at $d = 2$), i.e. **$N \sim \sqrt{54/125}\,\pi\, d^2/\sqrt{\varepsilon} \approx 2.065\,d^2/\sqrt{\varepsilon}$**.

2. **Uniform non-asymptotic joint $(d, N)$ dPBT converse & one-sided `B^N -> A` barrier:** For all integers $d \ge 2$ and $N = n + 1 \ge 1$,
   $$1 - F_d^*(N) \;\ge\; \frac{1}{154}\!\left(\frac{d^2 - 1}{N + d^2 - 2}\right)^2$$
   (for $d = 2$, $\sin^2(\frac{\pi}{n+3}) \ge \frac{4}{(n+3)^2}$; for $d \ge 3$, combine the Schur–Weyl Holevo bound $I(U:\hat U) \le \ln\binom{n+\nu}{\nu}$ ($\nu = d^2 - 1$), the $\mathrm{U}(d)$ Haar ball volume via $\operatorname{vol}_F(\mathrm{U}(d)) = (2\pi)^{d(d+1)/2}/\prod_{k=1}^{d-1} k!$ and $\exp$ Jacobian $\le 1$, Fubini phase quotient with $\alpha = \sqrt{2}/\nu$, and Donsker–Varadhan at $\beta = \nu/(2\varepsilon)$). Consequently, any **one-sided** fixed-order circuit `B^N -> A` (adaptive calls to $B$ strictly before 1 call to $A$) achieving error $\le \varepsilon$ on $B = \mathrm{Ad}_U$ and pure replacement $A = \mathcal P_\psi$ compiles to an $N$-call adaptive unitary dSAR protocol with $1 - F_{\mathrm{ent}} \le \frac{d+1}{d}\varepsilon$ (Horodecki–Nielsen), forcing $\varepsilon \ge \frac{d}{154(d+1)}\big(\frac{d^2-1}{N+d^2-1}\big)^2$, i.e. **$N = \Theta(d^2/\sqrt{\varepsilon})$** (tight via Bisio et al. [arXiv:0903.0543](https://arxiv.org/abs/0903.0543)).

### 2.4 Error-Metric Comparison Table (Why $\Omega(d^2/\varepsilon)$ Fails in Half-Diamond Norm)

Any $\Omega(d^2/\varepsilon)$ lower bound in half-diamond distance is refuted by Proposition 2.1's $O(d^2/\sqrt{\varepsilon})$ simulator. There is also no contradiction with Haah–Kothari–O'Donnell–Tang (HKOT, [arXiv:2302.14066](https://arxiv.org/abs/2302.14066)) $\Theta(d^2/\delta)$ unitary tomography: HKOT outputs a *single classical unitary estimate* $\hat U$ whose diamond error scales linearly in the angle $\delta$, whereas YRC's *averaged* measure-and-operate channel $\int d\hat U\,p(\hat U|U)\mathrm{Ad}_{\hat U}$ cancels the $O(\delta)$ commutator $i\delta[H, \rho]$, leaving depolarizing half-diamond error $1 - F_{\mathrm{ent}} = \Theta(\delta^2) = \Theta(d^4/N^2)$.

| Error Metric | Error of $\mathcal S_d[A, B \circ T_N]$ | Query Count for Error $\le \mathrm{tol}$ | Explanation |
| :--- | :--- | :--- | :--- |
| Half-diamond $\varepsilon = \frac{1}{2}\|\mathcal C - \mathcal S_d\|_\diamond$ | $\le 1 - F_{\mathrm{ent}}(T_N) = O(d^4 / N^2)$ | **$O(d^2 / \sqrt{\varepsilon})$** | For covariant depolarizing $T_N$, $\frac{1}{2}\|T_N - \mathrm{id}_d\|_\diamond = 1 - F_{\mathrm{ent}}(T_N)$ (no square root). |
| Entanglement infidelity $\eta_{\mathrm{ent}} = 1 - F_{\mathrm{ent}}$ | $O(d^4 / N^2)$ | **$O(d^2 / \sqrt{\eta_{\mathrm{ent}}})$** | Identical to half-diamond on covariant depolarizing error. |
| Bures / purified distance $\delta = \sqrt{1 - F}$ | $\le \sqrt{2\varepsilon} = O(d^2 / N)$ | **$O(d^2 / \delta)$** | Fuchs–van de Graaf square root converts $\varepsilon^{-1/2}$ into $\delta^{-1}$ (matches HKOT pure-unitary diamond scaling $\delta$). |
| Unnormalized Choi trace norm $\varepsilon_{\mathrm{un}} = \|J_{\mathrm{un}} - J'_{\mathrm{un}}\|_1$ | $4 d\cdot\mathrm{TD} = O(d^5 / N^2)$ | **$O(d^{5/2} / \sqrt{\varepsilon_{\mathrm{un}}})$** | Input $C \otimes X$ has dimension $2d$, so $J_{\mathrm{un}} = 2d\,J$; rescaling $\varepsilon = \varepsilon_{\mathrm{un}}/(4d)$ multiplies queries by $\sqrt{d}$. |
| Unoptimized Bell-pair PBT (Li §4.4) | $O(d^2 / N)$ | $O(d^2 / \varepsilon)$ | Suboptimal EPR resource state has SQL $1/N$ scaling instead of Heisenberg $1/N^2$. |

---

<a id="3-two-sided-upper-bounds"></a>
## 3. Two-Sided Upper Bounds: $C_{u3}^{\Phi^+}$ and Beating Qubit dPBT for All $q \ge 3$ (`ASB-23`)

Recall the 3-query two-sided circuit $C_{u3}$ (`B -> A -> B`, exact whenever $B$ is unitary): prepare a dummy register $D$ (optionally entangled with a discarded reference $R$); on $|0\rangle_C$ route $D \to B_1$ and $P_T \to A \to B_2$; on $|1\rangle_C$ route $P_T \to B_1 \to A$ and $D \to B_2$; trace out $D$ (and $R$).

### 3.1 Exact Universal Full-Diamond Error of $C_{u3}^{\Phi^+}$ (and Counterexample to Naive $d \ge 3$ Rank-$r$ Bound)

**Theorem 3.1 (Exact Worst-Case Full-Diamond Error of $C_{u3}$ and $C_{u3}^{\Phi^+}$).**
1. **Product dummy $|0\rangle_D$ fails to beat $1/2$:** At $d = 2$, taking $A = \mathrm{id}_2$ and the **rank-2 complete dephasing channel** $B(\rho) = |0\rangle\langle 0|\rho|0\rangle\langle 0| + |1\rangle\langle 1|\rho|1\rangle\langle 1|$ on input $|+\rangle_C |1\rangle_T$ yields exact half-trace distance **$1/2$** (since $B_1$ sees $|0\rangle_D$ on $|0\rangle_C$ and $|1\rangle_T$ on $|1\rangle_C$, projecting the dummy outputs onto orthogonal Kraus indices and completely dephasing $C$). *(The QC channel $B(|0\rangle\langle 0|)=|0\rangle\langle 0|, B(|1\rangle\langle 1|)=I_2/2$ likewise yields exact $1/2$, with Kraus rank 3.)*
2. **Maximally entangled dummy $|\Phi_d^+\rangle_{DR}$ ($C_{u3}^{\Phi^+}$) beats $1/2$ for every $d \ge 2$:** For **all** $A, B \in \mathrm{CPTP}_d$ (including non-unital rank-$d^2$ channels),
   $$\frac{1}{2}\big\|C_{u3}^{\Phi^+}[A, B] - \mathcal S_d[A, B]\big\|_\diamond \;\le\; \mathrm{ub}_{C_{u3}}(B) \;:=\; \frac{1}{2}\Big(1 - \lambda_{\min}\!\big(d\operatorname{Tr}_{\mathrm{out}}(J(B)^2)\big)\Big) \;\le\; \frac{1}{2}\!\left(1 - \frac{1}{d^2}\right), \tag{1}$$
   where $J(B) = (\mathrm{id}_d \otimes B)(|\Phi_d^+\rangle\langle\Phi_d^+|)$ ($\operatorname{Tr} J(B) = 1$). Equality holds at $B = \mathcal D_{\mathrm{dep}}$ ($d = 2$: exact **$3/8 = 0.37500$**, strictly beating both $\mathrm{dPBT}(1, 2) = 0.50000$ and control-dephasing $0.50000$). For qubit amplitude damping $\mathrm{AD}_\gamma$, $\mathrm{ub}_{C_{u3}}(\mathrm{AD}_\gamma) = \frac{6\gamma - 4\gamma^2}{8}$, attaining exact maximum **$9/32 = 0.28125$** at $\gamma = 3/4$ (on $|+\rangle_C|1\rangle_T$, $A = \mathrm{id}_2$).

*Proof of Item 2.* Write $B(\rho) = \sum_\alpha K_\alpha \rho K_\alpha^\dagger$ in canonical Hilbert–Schmidt orthogonal Kraus form: $\frac{1}{d}\operatorname{Tr}(K_\beta^\dagger K_\alpha) = \lambda_\alpha \delta_{\alpha\beta}$, where $\lambda_\alpha \ge 0$ are the eigenvalues of $J(B)$ ($\sum_\alpha \lambda_\alpha = 1$). Tracing out $(D, R)$ after $B_1, B_2$ leaves the diagonal control blocks $(0, 0)$ and $(1, 1)$ **exact** ($0$ error), while scaling the $(0, 1)$ off-diagonal Kraus pairing by $\langle\Phi_d^+|(K_\beta^\dagger K_\alpha \otimes I_R)|\Phi_d^+\rangle = \frac{1}{d}\operatorname{Tr}(K_\beta^\dagger K_\alpha) = \lambda_\alpha\delta_{\alpha\beta}$. Setting $\Delta := C_{u3}^{\Phi^+}[A, B] - \mathcal S_d[A, B]$, its only nonzero blocks are $(0, 1)$ and $(1, 0)$, with

$$\Delta_{01}(X) \;=\; -\sum_{\alpha, \gamma} (1 - \lambda_\alpha)\, K_\alpha A_\gamma X (A_\gamma K_\alpha)^\dagger.$$

For any pure reference-entangled input $|\chi\rangle_{CXR'} = \alpha|0\rangle|u_0\rangle + \beta|1\rangle|u_1\rangle$, block off-diagonality yields $\frac{1}{2}\|\Delta\|_\diamond = \frac{1}{2}\|\Delta_{01}\|_\diamond = \frac{1}{2}\|\Delta_{01}^\dagger\|_{\mathrm{cb}}$. Applying operator Cauchy–Schwarz to $L_{\alpha,\gamma} = \sqrt{1-\lambda_\alpha}\,K_\alpha A_\gamma$ and $R_{\alpha,\gamma} = \sqrt{1-\lambda_\alpha}\,A_\gamma K_\alpha$ with $M := \sum_\alpha (1 - \lambda_\alpha) K_\alpha^\dagger K_\alpha = I_d - \sum_\alpha \lambda_\alpha K_\alpha^\dagger K_\alpha$ and unital CP map $A^\dagger(\cdot) = \sum_\gamma A_\gamma^\dagger(\cdot)A_\gamma$ gives

$$\|\Delta_{01}\|_\diamond \;\le\; \big\|A^\dagger(M)\big\|_{\mathrm{op}}^{1/2}\,\|M\|_{\mathrm{op}}^{1/2} \;\le\; \|M\|_{\mathrm{op}} \;=\; 1 - \lambda_{\min}\!\left(\sum_\alpha \lambda_\alpha K_\alpha^\dagger K_\alpha\right).$$

Direct index contraction gives $\sum_\alpha \lambda_\alpha K_\alpha^\dagger K_\alpha = d\,\big(\operatorname{Tr}_{\mathrm{out}}(J(B)^2)\big)^\top$ (same spectrum without transpose). For any unit vector $|0\rangle \in \mathbb C^d$ extended to an orthonormal basis $\{|j\rangle\}_{j=0}^{d-1}$,

$$\langle 0|\operatorname{Tr}_{\mathrm{out}}(J(B)^2)|0\rangle \;=\; \frac{1}{d^2}\sum_{j=0}^{d-1}\operatorname{Tr}\!\big(B(|0\rangle\langle j|) B(|j\rangle\langle 0|)\big) \;\ge\; \frac{1}{d^2}\operatorname{Tr}\!\big(B(|0\rangle\langle 0|)^2\big) \;\ge\; \frac{1}{d^3}$$

(each $j \ne 0$ term is $\operatorname{Tr}(Y^\dagger Y) \ge 0$, and $\operatorname{Tr}(\sigma^2) \ge 1/d$ for any density state $\sigma$). Multiplying by $d$ yields $\lambda_{\min} \ge d^{-2}$. At $B = \mathcal D_{\mathrm{dep}}$ ($J = I_{d^2}/d^2$, $\lambda_\alpha = d^{-2}$) and $A = \mathrm{id}_d$, $M = (1 - d^{-2})I_d$ attains exact equality $\frac{1}{2}(1 - d^{-2})$. $\square$

> **Explicit Counterexample — Naive $d \ge 3$ Mixed-Unitary Rank-$r$ Bound Is FALSE:** One might conjecture that for every rank-$r$ mixed-unitary channel $B = \sum_{\alpha=1}^r p_\alpha \mathrm{Ad}_{U_\alpha}$, $\mathrm{ub}_{C_{u3}}(B) \le \frac{1}{2}(1 - 1/r)$ holds in *all* dimensions $d \ge 2$. **This fails for every $d \ge 3$ already at $r = 2$!** Take $U_1 = I_d$, $U_2 = \mathrm{diag}(1, \dots, 1, -1)$, $B := \frac{1}{2}\mathrm{id}_d + \frac{1}{2}\mathrm{Ad}_{U_2}$ (a rank-2 pinching channel with canonical orthogonal Kraus operators $K_+ = P_{<d-1}$, $\lambda_+ = \frac{d-1}{d}$, and $K_- = |d-1\rangle\langle d-1|$, $\lambda_- = \frac{1}{d}$), $A = \mathrm{id}_d$, and input $|+\rangle_C |d-1\rangle_T$. Then $C_{u3}^{\Phi^+}[A, B]$ outputs $\begin{pmatrix}1/2 & 1/(2d)\\ 1/(2d) & 1/2\end{pmatrix}_C \otimes |d-1\rangle\langle d-1|_T$, giving **exact half-trace distance**
>
> $$\mathrm{TD} \;=\; \mathrm{ub}_{C_{u3}}(B) \;=\; \frac{1}{2}\!\left(1 - \frac{1}{d}\right) \;>\; \frac{1}{4} \qquad (\forall\,d \ge 3)$$
>
> ($1/3$ at $d = 3$, $3/8$ at $d = 4$, $9/20$ at $d = 10$, approaching $1/2$ as $d \to \infty$!). Algebraically, $\operatorname{Tr}_{\mathrm{out}}(|U_\alpha\rangle\langle U_\beta|) = \frac{1}{d}(U_\beta^\dagger U_\alpha)^\top$ (not $\frac{1}{d}\langle U_\beta|U_\alpha\rangle I_d$), so the cross terms in $d\operatorname{Tr}_{\mathrm{out}}(J(B)^2) = \sum_\alpha p_\alpha^2 I_d + \sum_{\alpha\ne\beta} p_\alpha p_\beta \frac{\operatorname{Tr}(U_\alpha^\dagger U_\beta)}{d}(U_\beta^\dagger U_\alpha)^\top$ can have negative eigenvalues for $d \ge 3$.
>
> **Valid scopes for $\frac{1}{2}(1 - 1/r)$:** The bound $\le \frac{1}{2}(1 - 1/r)$ *does* hold (a) at **$d = 2$** for *all* unital rank-$r$ qubit channels (since Bloch shift $t = 0 \implies 2\operatorname{Tr}_{\mathrm{out}}(J^2) = \operatorname{Tr}(J^2) I_2 \succeq \frac{1}{r} I_2$); (b) in any $d \ge 2$ when the unitaries are **pairwise HS-orthogonal** ($\operatorname{Tr}(U_\alpha^\dagger U_\beta) = 0$ for $\alpha \ne \beta$); or (c) on the **fixed maximally entangled probe** $|\Phi_d^+\rangle$ (where $\mathrm{TD} = \frac{1}{2}(1 - \operatorname{Tr} J(B)^2) \le \frac{1}{2}(1 - 1/r)$).

### 3.2 Two-Sided Mixture Strictly Beats Optimal One-Sided Qubit dPBT for Every $q \ge 3$

At $d = 2$, optimal $N$-port qubit dPBT is depolarizing: $T_N = (1 - \frac{4}{3}\varepsilon_N)\mathrm{id}_2 + \frac{4}{3}\varepsilon_N\mathcal D_{\mathrm{dep}}$ with $\varepsilon_N := \sin^2(\frac{\pi}{N+2})$. It has error $\varepsilon_N$ on unitaries and $0$ on $\mathcal D_{\mathrm{dep}}$ — exactly complementary to $C_{u3}^{\Phi^+}$! For every $q = N + 1 \ge 3$ ($N \ge 2$) and $\alpha \in [0, 1]$, form the two-sided classical mixture

$$\mathcal M_N(\alpha) \;:=\; \alpha\, C_{u3}^{\Phi^+} + (1 - \alpha)\,\mathrm{dPBT}(1, N) \;\in\; \mathrm{QC\text{-}CC}(1, N).$$

By contractivity of $\mathcal S_2[A, \cdot]$ and the triangle inequality, for all $(A, B) \in \mathrm{CPTP}_2^2$,

$$\frac{1}{2}\big\|\mathcal M_N(\alpha)[A, B] - \mathcal S_2[A, B]\big\|_\diamond \;\le\; \alpha\,\mathrm{ub}_{C_{u3}}(B) + (1 - \alpha)\,\varepsilon_N \cdot \frac{4}{3} d_{\mathrm{bd}}(B), \qquad d_{\mathrm{bd}}(B) \;:=\; \frac{1}{2}\|B - B\circ\mathcal D_{\mathrm{dep}}\|_\diamond.$$

**Theorem 3.2 (Sharp RSW Tradeoff & Universal Improvement Over Qubit dPBT for All $q \ge 3$).**
*Put $B \in \mathrm{CPTP}_2$ in Ruskai–Szarek–Werner (RSW) normal form $B(\frac{I + r\cdot\sigma}{2}) = \frac{I + (t + \Lambda r)\cdot\sigma}{2}$ with $\Lambda = \mathrm{diag}(\lambda_1, \lambda_2, \lambda_3)$, $1 \ge \lambda_1 \ge \lambda_2 \ge |\lambda_3| \ge 0$:*

$$\mathrm{ub}_{C_{u3}}(B) \;=\; \frac{1}{8}\!\left(3 - \|t\|^2 - \|\lambda\|^2 + 2\sqrt{\sum_{k=1}^3 t_k^2\lambda_k^2}\right), \qquad d_{\mathrm{bd}}(B) \;=\; \frac{1}{4}\max\!\big(2\lambda_1,\; \lambda_1 + \lambda_2 + |\lambda_3|\big).$$

*Set $s := 3 - 4 d_{\mathrm{bd}}(B) \in [0, 3]$. Then for **every** $B \in \mathrm{CPTP}_2$,*

$$8\,\mathrm{ub}_{C_{u3}}(B) \;\le\; \min\!\left(3,\; 3s - \frac{7}{12} s^2\right) \;\le\; 3s \qquad\Longleftrightarrow\qquad 1 - \frac{4}{3} d_{\mathrm{bd}}(B) \;\ge\; \frac{8}{9}\,\mathrm{ub}_{C_{u3}}(B), \tag{2}$$

*where the linear slope $c = 8/9$ is sharp (approached by $\mathrm{AD}_\gamma$ as $\gamma \to 0^+$: $s = 2\gamma + O(\gamma^2)$, $8\,\mathrm{ub}_{C_{u3}} = 6\gamma - 4\gamma^2$). Setting $\alpha_N := \frac{8\varepsilon_N}{9 + 8\varepsilon_N}$ guarantees, in **full half-diamond norm**, for **every** integer $q = N + 1 \ge 3$:*

$$\sup_{A, B \in \mathrm{CPTP}_2} \frac{1}{2}\big\|\mathcal M_N(\alpha_N)[A, B] - \mathcal S_2[A, B]\big\|_\diamond \;\le\; \frac{9\,\varepsilon_N}{9 + 8\,\varepsilon_N} \;=\; \varepsilon_N - \frac{8}{9}\varepsilon_N^2 + O(\varepsilon_N^3) \;<\; \varepsilon_N \;=\; \sin^2\!\left(\frac{\pi}{q + 1}\right).$$

*Proof (8-line Bell-basis argument).* By Pauli covariance of $B - B\circ\mathcal D_{\mathrm{dep}}$, $d_{\mathrm{bd}}(B) = \frac{1}{2}\|J(B - B\circ\mathcal D_{\mathrm{dep}})\|_1 = \frac{1}{4}\max(2\lambda_1, \lambda_1+\lambda_2+|\lambda_3|)$ (both signs of $\lambda_3$). In the Bell basis $\{|\Phi^+\rangle, |\Psi^+\rangle, |\Psi^-\rangle, |\Phi^-\rangle\}$, complete positivity of $B$ reads

$$4 J(B) \;=\; \begin{pmatrix}
d_0 & t_1 & -i t_2 & t_3 \\
t_1 & d_1 & -t_3 & i t_2 \\
i t_2 & -t_3 & d_2 & t_1 \\
t_3 & -i t_2 & t_1 & d_3
\end{pmatrix} \;\succeq\; 0,$$

with $d_0 = 1 + \lambda_1 + \lambda_2 + \lambda_3$, $d_1 = 1 + \lambda_1 - \lambda_2 - \lambda_3$, $d_2 = 1 - \lambda_1 + \lambda_2 - \lambda_3$, $d_3 = 1 - \lambda_1 - \lambda_2 + \lambda_3$. Principal $2\times 2$ minors of the lower-right $3\times 3$ submatrix $M_3 \succeq 0$ give $t_1^2 \le d_2 d_3$, $t_2^2 \le d_1 d_3$, $t_3^2 \le d_1 d_2$, and $\det(M_3) = d_1 d_2 d_3 - (d_1 t_1^2 + d_2 t_2^2 + d_3 t_3^2) \ge 0$. Also $8\,\mathrm{ub}_{C_{u3}}(B) \le 3$ by Theorem 3.1. Three exhaustive cases cover all $1 \ge \lambda_1 \ge \lambda_2 \ge |\lambda_3| \ge 0$:

- **Case 1 ($\lambda_1 \ge \lambda_2 \ge \lambda_3 \ge 0$ and $\lambda_2 + \lambda_3 \ge \lambda_1$):** Here $4 d_{\mathrm{bd}} = \lambda_1 + \lambda_2 + \lambda_3$, so $s = d_1 + d_2 + d_3$ with $d_1 \ge d_2 \ge d_3 \ge 0$. If $s \ge 2$, then $3s - \frac{7}{12}s^2 \ge \frac{11}{3} > 3 \ge 8\,\mathrm{ub}_{C_{u3}}$. For $s \in [0, 2]$: if $d_3 > 0$, dividing $\det(M_3) \ge 0$ by $d_3$ gives $\|t\|^2 \le \frac{d_1}{d_3}t_1^2 + \frac{d_2}{d_3}t_2^2 + t_3^2 \le d_1 d_2$; if $d_3 = 0$, $t_1 = t_2 = 0$ and $t_3^2 \le d_1 d_2$. Thus $\|t\|^2 \le d_1 d_2 \le (\frac{d_1+d_2}{2})^2 \le \frac{s^2}{4}$, so $\|t\| \le \frac{s}{2} \le 1$. Since $u \mapsto 2u - u^2$ increases on $[0, 1]$, $-\|t\|^2 + 2\sqrt{\sum t_k^2\lambda_k^2} \le -\|t\|^2 + 2\|t\| \le s - \frac{s^2}{4}$. By Cauchy–Schwarz, $\sum_{k=1}^3(1 - \lambda_k^2) = 2s - \sum_{k=1}^3(1 - \lambda_k)^2 \le 2s - \frac{s^2}{3}$. Adding gives $8\,\mathrm{ub}_{C_{u3}} \le 3s - \frac{7}{12}s^2$.
- **Case 2 ($\lambda_3 < 0$ and $\lambda_1 + \lambda_2 + |\lambda_3| > 2\lambda_1$):** Since $d_3 = 1 - \lambda_1 - \lambda_2 - |\lambda_3| \ge 0$, $4 d_{\mathrm{bd}} \le 1 \implies s \ge 2 \implies 3s - \frac{7}{12}s^2 \ge \frac{11}{3} > 3 \ge 8\,\mathrm{ub}_{C_{u3}}$.
- **Case 3 ($4 d_{\mathrm{bd}} = 2\lambda_1$):** If $\lambda_1 \le 1/2$, $s \ge 2$ and we are done. If $\lambda_1 \in (1/2, 1]$, then $s = 3 - 2\lambda_1 \in [1, 2]$. Using $\lambda_2 \ge |\lambda_3|$ and $\sqrt{a^2 + b^2} \le a + b$ gives $2\sqrt{\sum t_k^2\lambda_k^2} \le 2|t_1|\lambda_1 + 2\lambda_2\sqrt{t_2^2+t_3^2}$; completing squares gives $8\,\mathrm{ub}_{C_{u3}} \le 3 - (\lambda_1 - |t_1|)^2 - (\lambda_2 - \sqrt{t_2^2+t_3^2})^2 - \lambda_3^2 \le 3 - (\lambda_1 - |t_1|)^2$. Since $|t_1| \le \sqrt{d_2 d_3} \le \frac{d_2+d_3}{2} = 1 - \lambda_1$, $\lambda_1 - |t_1| \ge 2\lambda_1 - 1 = 2 - s \ge 0$, so $8\,\mathrm{ub}_{C_{u3}} \le 3 - (2 - s)^2 = 4s - s^2 - 1$. Finally, $(3s - \frac{7}{12}s^2) - (4s - s^2 - 1) = \frac{5}{12}(s - \frac{6}{5})^2 + \frac{2}{5} > 0$. $\square$

*(All analytic bounds in Table 3.1 are **strictly rounded UP** at the 5th decimal place at the exact optimal $\alpha^*$—displayed rounded to 4 decimals in parentheses; the quadratic bounds also hold at the displayed 4-digit $\alpha$—so every displayed number is a certified full-diamond upper bound. The final column reports **heuristic / uncertified** Powell numerical optimizations of $\sup_{B\in\mathrm{CPTP}_2}[\alpha\,\mathrm{ub}_{C_{u3}}(B) + (1-\alpha)\frac{4}{3}\varepsilon_N d_{\mathrm{bd}}(B)]$, **not** proved global upper bounds.)*

| Total queries $q$ ($N$) | Optimal one-sided $\mathrm{dPBT}(1, N)$ | Linear $8/9$ analytic UB ($\alpha$) | **Quadratic $7/12$ analytic UB ($\alpha$)** | Heuristic Powell target ($\alpha$, *uncertified*) | Note |
| :---: | :---: | :---: | :---: | :---: | :--- |
| **3** ($N=2$) | $0.50000$ | $0.34616$ *(exact $9/26$; $0.3077$)* | **`0.31998`** *($0.4339$)* | $0.29888$ *($0.506$)* | **Analytically beats $q=4$ dPBT (`0.34549`)!** |
| **4** ($N=3$) | $0.3454915$ | $0.26432$ *($0.2349$)* | **`0.25336`** *($0.3083$)* | $0.24105$ *($0.383$)* | Heuristic target below $q=5$ dPBT (`0.25000`) |
| **5** ($N=4$) | $0.25000$ | $0.20455$ *(exact $9/44$; $0.1818$)* | **`0.19972`** *($0.2250$)* | $0.19398$ *($0.303$)* | $20.1\%$ analytic reduction |
| **6** ($N=5$) | $0.1882551$ | $0.16127$ *($0.1433$)* | **`0.15900`** *($0.1697$)* | $0.15593$ *($0.2035$)* | $15.5\%$ analytic reduction |
| **7** ($N=6$) | $0.1464466$ | $0.12958$ *($0.1152$)* | **`0.12844`** *($0.1319$)* | — | — |
| **9** ($N=8$) | $0.0954915$ | $0.08803$ *($0.0782$)* | **`0.08768`** *($0.0858$)* | — | — |
| **11** ($N=10$) | $0.0669873$ | $0.06323$ *($0.0562$)* | **`0.06310`** *($0.0600$)* | — | Asymptotically $\varepsilon_N - \frac{8}{9}\varepsilon_N^2$ |

*Table 3.1: Note that $\mathcal M_N$ improves every finite $q \ge 3$ strictly without altering the asymptotic leading constant $\pi/\sqrt{\varepsilon}$.*

---

<a id="4-known-basis-schur-channels"></a>
## 4. Restricted Channel Classes and Known-Basis Schur / Dephasing Channels (`ASB-24`)

### 4.1 Summary of Exact and Faster Restricted Channel Classes ($A$ Arbitrary)

| Class promised for slot $B$ (slot $A \in \mathrm{CPTP}_d$ completely arbitrary) | Total Queries ($B + A$) | Half-diamond error | Construction |
| :--- | :--- | :---: | :--- |
| Unitary ($r = 1$), $B = \mathrm{Ad}_U$ | **$3$** ($2 + 1$); $\mathcal S[U, U]$: **$2$** | $0$ (exact) | Controlled-SWAP with dummy $|0\rangle_D$ ($U|0\rangle_D$ factors out) |
| Near-unitary, $B = (1-\delta)\mathrm{Ad}_U + \delta\mathcal N$ | **$3$** ($2 + 1$) | $\le 2\delta - \delta^2$ | Same 3-query circuit (if $\frac{1}{2}\|B - \mathrm{Ad}_U\|_\diamond \le \delta$, error $\le 3\delta$) |
| Mixture of known HS-orthogonal unitaries (e.g. Pauli channels) | **$2$** ($1 + 1$) | $0$ (exact) | Measure $J(B)$ in Bell basis $\{|P_a\rangle\}$ to sample $a \sim p$, apply ctrl-$P_a$ online |
| Measure-and-prepare (CQ), known $m$-PVM $\{P_j\}$, unknown $\sigma_j$ | **$m + 1$** ($d+1$ for basis) | $0$ (exact) | Prepare $\bigotimes_{j=1}^m \sigma_j$ offline; coherent PVM record + ctrl-$j$ $\mathrm{SWAP}_{X, P_j}$ |
| **Known-basis Schur / dephasing** $B(\rho) = C \odot \rho$ ($r \le d$) | **$N + 1 \sim \pi d/\sqrt{\varepsilon}$** | $\le \varepsilon$ | **[Theorem 4.1](#thm-4-1)** (tight for `B^N -> A`; saves factor $d$) |
| Arbitrary CPTP channel ($r \le d^2$) | **$N + 1 \sim \frac{3\pi}{2} d^2/\sqrt{\varepsilon}$** | $\le \varepsilon$ | Single-slot optimized dPBT ([Prop. 2.1](#2-sharpened-dpbt-upper-bounds)) |

### 4.2 $O(d/\sqrt{\varepsilon})$ Simulator for Known-Basis Schur / Dephasing Channels

<a id="thm-4-1"></a>
**Theorem 4.1 (Known-Basis Schur / Dephasing Upper Bound).**
*Let $B(|j\rangle\langle k|) = c_{jk}|j\rangle\langle k|$ be an unknown Schur multiplier channel in a known computational basis ($C \succeq 0$, $c_{jj} = 1$, arbitrary Kraus rank $r \le d$), and let $A \in \mathrm{CPTP}_d$ be completely arbitrary. For any $\varepsilon \in (0, 1]$, put $M := \max\!\big\{2, \lceil\frac{\pi(d-1)}{d\sqrt{\varepsilon}}\rceil\big\}$ and $N := (d - 1)M + 1$. An offline-parallel single-slot circuit making $N$ calls to $B$ and $1$ call to $A$ (total $N + 1 = O(d/\sqrt{\varepsilon}) \sim \pi d/\sqrt{\varepsilon}$) simulates $\mathcal S_d[A, B]$ to half-diamond error $\le \varepsilon$.*

*(At $d = 16, \varepsilon = 0.01$, this uses **452** queries vs. **10,247** for `n_sharp` — a $22.7\times$ reduction. For one-sided `B^N -> A`, restricting $B$ to diagonal unitaries $\mathrm{U}(1)^{d-1}$ with $\dim\operatorname{Sym}^N(\mathbb C^d) = \binom{N+d-1}{d-1}$ proves tightness $N = \Theta(d/\sqrt{\varepsilon})$.)*

*Proof.* Write diagonal Kraus operators $K_\alpha = \mathrm{diag}(v_{\alpha,0}, \dots, v_{\alpha, d-1})$ ($\sum_\alpha v_{\alpha,j} v_{\alpha,k}^* = c_{jk}$, $\sum_\alpha |v_{\alpha,j}|^2 = 1$).
1. Sample a uniform classical permutation $\pi \in S_d$ offline (relabeling coordinates; write $\pi = \mathrm{id}$ first). Define the product sine distribution $q_{\vec n} := \prod_{a=0}^{d-2} g_{n_a - 1}$ on types $\vec n \in \mathbb Z_{\ge 1}^d$ with $\sum_{j=0}^{d-1} n_j = N$ and $n_a \in \{1, \dots, M\}$ for $a \le d - 2$ (automatically $n_{d-1} \ge 1$). Prepare $|\psi\rangle_{B^N} := \sum_{x \in [d]^N}\sqrt{p_x}|x\rangle_{B^N}$ with $p_x := q_{\mathrm{type}(x)} / \binom{N}{\mathrm{type}(x)}$, and apply $B^{\otimes N}$ offline to obtain $\sigma_B = B^{\otimes N}(|\psi\rangle\langle\psi|)$.
2. Define the known isometry $V_{\mathrm{Schur}} : \mathcal H_X \otimes \mathcal H_{B^N} \to \mathcal H_X \otimes \big((\mathcal H_I \otimes \mathcal H_{B^{N-1}}) \oplus \mathcal H_{\mathrm{fail}}\big)$ by
   $$V_{\mathrm{Schur}}|j\rangle_X |x\rangle_{B^N} \;:=\; \begin{cases} |j\rangle_X \otimes \frac{1}{\sqrt{n_j(x)}}\sum_{i : x_i = j}|i\rangle_I |x_{\setminus i}\rangle_{B^{N-1}} & (n_j(x) \ge 1), \\ |j\rangle_X \otimes |\mathrm{fail}, x\rangle & (n_j(x) = 0), \end{cases}$$
   and extend to a unitary $U_{\mathrm{Schur}}$. Isometry holds because $(j, i, x_{\setminus i})$ uniquely recovers $x$; on $\operatorname{supp}(\psi)$, $n_j(x) \ge 1$ everywhere so $|\mathrm{fail}\rangle$ gets zero amplitude.
3. Tracing out $(I, B^{N-1})$ after $U_{\mathrm{Schur}}(\rho_X \otimes \sigma_B)U_{\mathrm{Schur}}^\dagger$, using $\sum_{\alpha_t}|v_{\alpha_t, z_t}|^2 = 1$ ($t \ne i$), $\sum_{\alpha_i} v_{\alpha_i, j} v_{\alpha_i, k}^* = c_{jk}$, and $(m_j + 1)\binom{N}{\vec m + e_j} = N\binom{N-1}{\vec m}$, maps $|j\rangle\langle k|$ to
   $$c_{jk}\!\left(\sum_{\vec m \in \Delta_{N-1}}\sqrt{q_{\vec m + e_j}\, q_{\vec m + e_k}}\right)|j\rangle\langle k| \;=\; (B \circ T_N^{\mathrm{Schur}})(|j\rangle\langle k|),$$
   with $t_{jj} = 1$, $t_{j, d-1} = 1 - \epsilon_g$ ($j < d - 1$), and $t_{jk} = (1 - \epsilon_g)^2$ ($j \ne k < d - 1$).
4. Wrapping $U_{\mathrm{Schur}}^{(\pi)}$ coherently around $1$ online call to $A$ and averaging over uniform $\pi \in S_d$ yields $\mathcal S_d[A, B \circ \bar T_N]$, where $\bar T_N = t\,\mathrm{id}_d + (1 - t)\Delta$ ($\Delta$ = complete dephasing) and $1 - t = \frac{2(d-1)}{d}\epsilon_g - \frac{d-2}{d}\epsilon_g^2 \le \frac{\pi^2(d-1)}{d M^2}$. Since $\Delta - \mathrm{id}_d = \frac{1}{d}\sum_{k=1}^{d-1}(\mathrm{Ad}_{Z^k} - \mathrm{id}_d)$ obeys $\frac{1}{2}\|\Delta - \mathrm{id}_d\|_\diamond \le 1 - \frac{1}{d}$, contractivity gives $\frac{1}{2}\|\mathcal S_d[A, B] - \mathcal S_d[A, B\circ \bar T_N]\|_\diamond \le (1-t)(1 - \frac{1}{d}) \le \frac{\pi^2(d-1)^2}{d^2 M^2} \le \varepsilon$. $\square$

### 4.3 Exact Zero-Residual Rational Qubit Schur Lower Bound (`thm3_schur_rational_cert.json`)

**Theorem 4.2 (Exact Rational Qubit Schur Lower Bound — 4 Diagonal Cliffords Suffice).**
*Restrict $A$ to 2-unitary mixtures $(1-x)\mathrm{id}_2 + x\mathrm{Ad}_U$ ($U \in \mathrm{Cl}_1$) and $B$ to rank-$\le 2$ computational-basis diagonal (Schur/dephasing) channels $B_y = (1-y)\mathrm{id}_2 + y\mathrm{Ad}_D$ with $D \in \{I, S, Z, S^\dagger\}$ ($S = \mathrm{diag}(1, i)$). For any adaptive $\mathcal Q \in \mathrm{QC\text{-}CC}(M, N)$ simulating $\mathcal S_+[A, B]$ to half-trace error $\le \varepsilon \in (0, 1/2)$ on $|\Phi_2^+\rangle$ (a fortiori half-diamond error $\le \varepsilon$):*
1. **Exact impossibility:** Exact simulation ($\varepsilon = 0$) is impossible for every finite $(M, N)$.
2. **General $(M, N)$:** **$M \cdot N \ge (0.02012 - o(1))\,\varepsilon^{-1/2}$** (`0.02012284`), fixed split **$q_{\mathrm{fix}} \ge (0.2837 - o(1))\,\varepsilon^{-1/4}$** (`0.28371006`), variable split **$q_{\mathrm{var}} \ge (0.1418 - o(1))\,\varepsilon^{-1/4}$** (`0.14185503`).
3. **Two-sided single-slot $\mathrm{QC\text{-}CC}(1, N)$:** **$N \ge (0.03297 - o(1))\,\varepsilon^{-1/2}$** (`0.03297602`) — matching Theorem 4.1's $\pi\varepsilon^{-1/2}$ within **$95.3\times$** (`95.28×`)!

| Regime (`thm3_schur_rational_cert.json`, exact zero residual) | $MN \cdot \sqrt{\varepsilon} \ge$ | $q_{\mathrm{fix}} \cdot \varepsilon^{1/4} \ge$ | $q_{\mathrm{var}} \cdot \varepsilon^{1/4} \ge$ | $M=1:\; N \cdot \sqrt{\varepsilon} \ge$ |
| :--- | :---: | :---: | :---: | :---: |
| **Asymptotic $\varepsilon \to 0$** (`4 / 2 C_sp`) | **`0.02012`** *(0.02012284)* | **`0.2837`** *(0.28371006)* | **`0.1418`** *(0.14185503)* | **`0.03297`** *(0.03297602)* |
| **Asymptotic w/ `9 / 3 C_sp`** | `0.01971` *(0.01971076)* | `0.2807` | `0.1403` | `0.03260` *(0.03260857)* |
| **All $\varepsilon \in (0, 10^{-6}]$** | `0.01967` *(0.01967620)* | `0.2805` | `0.1402` | `0.03257` *(0.03257364)* |
| **All $\varepsilon \in (0, 10^{-4}]$** | `0.01937` *(0.01937029)* | `0.2783` | `0.1391` | `0.03226` *(0.03226244)* |
| **All $\varepsilon \in (0, 10^{-2}]$** | `0.01675` *(0.01675205)* | `0.2588` | `0.1294` | `0.02944` *(0.02944094)* |
| **All $\varepsilon \in (0, 1/4]$** | `0.01040` *(0.01040949)* | `0.2040` | `0.1020` | `0.02113` *(0.02113944)* |
| **All $\varepsilon \in (0, 1/2)$** | **`0.00869`** *(0.00869191)* | **`0.1864`** *(0.18646090)* | **`0.0932`** *(0.09323045)* | **`0.01842`** *(0.01842900)* |

*Proof.* Because every $B_y$ is diagonal ($B_I = B_O$), the link product depends only on the $64\times 64$ diagonal compression $C_{\mathrm{diag}} = C_{AB,\mathrm{diag}} + C_{BA,\mathrm{diag}}$ of the $128\times 128$ Choi matrix $C$ of $\bar Q_{1,1}$, with exact trace $\operatorname{Tr}[C_{\mathrm{diag}}] = 4$.
1. **Exact $\mathbb Q[i]$ + pivoted rational $LDL^\top$ proof of $\gamma_0^{\mathrm{Schur}} = 7/48$:** Representing $\mathrm{Cl}_1/\mathrm{U}(1)$ ($24$ elements) and $\{I, S, Z, S^\dagger\}$ ($4$ elements) in exact $\mathbb Q[i]$ arithmetic ($96$ pairs total), $\Omega_{\mathrm{Schur}} := \frac{1}{96}\sum_{U,D} L_{\mathrm{diag}}(U, D)^\dagger \Pi_{H(U,D)}^\perp L_{\mathrm{diag}}(U, D)$ is literally real symmetric over $\mathbb Q$ ($\operatorname{Im} \equiv 0$). Exact pivoted rational $LDL^\top$ yields:
   - on $\Omega_{\mathrm{Schur}}$: **49 positive, 0 negative, 15 zero pivots** ($\ker\Omega_{\mathrm{Schur}} = V_{\mathrm{Schur}}$, $\dim = 15$ exact);
   - on $\Omega_{\mathrm{Schur}} - \frac{7}{48}(I_{64} - P_{V_{\mathrm{Schur}}})$: **48 positive, 0 negative, 16 zero pivots**, certifying **$\gamma_0^{\mathrm{Schur}} = 7/48 = 0.145833\ldots$** (multiplicity 1, zero floating-point error).
2. **Exact zero-residual rational certificate [`evidence/thm3_schur_rational_cert.json`](../evidence/thm3_schur_rational_cert.json) (3.8 KB):** Using the **strict adaptive** dual system (no invalid scalar constraint on $\operatorname{Tr}_{\neg P} C_{AB}$; valid for all complex non-scalar-marginal $M_A + M_B = I_2$), the admissible intersection has exact dimension **`42`** over $\mathbb Q$ (`U_AB = 57, U_BA = 69, U_G = 79`). The unique 1-constraint ($\operatorname{Tr}[M_G C_3] = 1/2$) KKT witness has **`nnz = (6, 8, 32)`** in the integer Pauli basis (max denominator digits `10`). Remarkably, *every single one* of the 32 nonzero Pauli strings of $M_G$ carries $Y$ on $B_{\mathrm{diag}}$ — reflecting $Y = \frac{1}{2}J_I^\top - J_S^\top + \frac{1}{2}J_Z^\top$, which shows structurally why $S = \mathrm{diag}(1, i)$ is essential beyond Pauli channels! Exact `Fraction` checks in [`checks/verify_rational_certs.py`](../checks/verify_rational_certs.py) certify $E_s^\top(M_{AB} - M_G)E_s \equiv E_s^\top(M_{BA} - M_G)E_s \equiv 0$, $\operatorname{Tr}[M_G C_0] = \operatorname{Tr}[M_G C_1] = \operatorname{Tr}[M_G C_2] \equiv 0$, $\operatorname{Tr}[M_G C_3] \equiv 1/2$, and exact $\mathbb Q[i]$ link-product expansion over $\mathcal U_{10} \times \{I, S, Z\}$.
3. **Exact rational Rump Cholesky + $\ell_1$ Gershgorin norms** ($\frac{\lambda\mu}{2}$ normalization; multiply by $2$ for $\lambda\mu$ normalization):
   $$b_{V\perp} \le 0.606361458630, \qquad b_{\perp\perp} \le 0.456205672686, \qquad C_{\mathrm{spread}} \le 5.360571293041 \quad (C_{\mathrm{op}} \le 6.646752).$$
   With $\operatorname{Tr}[C_{\mathrm{diag}}] = 4$ and $L \le \frac{2e^2}{\gamma_0^{\mathrm{Schur}}}\varepsilon$ (or $\frac{2e}{\gamma_0^{\mathrm{Schur}}}\varepsilon$ at $M = 1$):
   - General $(M, N)$: $\frac{1}{2MN} \le 24.4158955701\sqrt{\varepsilon} + 46.2298876543\,\varepsilon + C_{\mathrm{spread}}(2M+1)(2N+1)\varepsilon$;
   - Single-slot $M = 1$: $\frac{1}{2N} \le 14.8089892476\sqrt{\varepsilon} + 17.0070252357\,\varepsilon + C_{\mathrm{spread}}(2N+1)\varepsilon$.
   Solving the quadratics yields every entry in the table above. $\square$

*(Sharp group-theoretic threshold: Pauli channels $\{I, X, Y, Z\}$ take **2** queries exact; for $A \in \{I, X\}, B \in \{I, S, Z\}$, the switch residual in $\ker(\mathcal K_{AB}|_V) + \ker(\mathcal K_{BA}|_V)$ is `0`; for the symmetric two-axis set $A \in \{I, \sqrt{X}, X, \sqrt{X}^\dagger\}, B \in \{I, S, Z, S^\dagger\}$, $\dim\ker\Omega = 41$. Adding $S, S^\dagger$ against $\mathrm{Cl}_1$ triggers impossibility for all finite $q$.)*

### 4.4 High-$d$ Known-Basis Schur Dimension Bounds (Repaired Tight Adaptive `dSAR` Converse)

**Proposition 4.3 (High-$d$ Known-Basis Schur Dimension Lower Bounds).**
*Restrict $A$ to unitaries (or 2-unitary mixtures) and $B$ to computational-basis diagonal mixtures of $D(\theta) = \mathrm{diag}(e^{i\theta_1}, \dots, e^{i\theta_d}) \in \mathrm{U}(1)^d$. Then:*
1. *(Two-sided single-slot $\mathrm{QC\text{-}CC}(1, q_B)$):* For any $\varepsilon \in [0, 1/2)$, $q_B = \Omega\big((1/2 - \varepsilon)^4\, d\big)$ (ruling out any $d$-independent $O(\varepsilon^{-1/2})$ simulator).
2. *(General $(M, N)$):* For any $\varepsilon \in (0, 1/2)$, $M \cdot N = \Omega(\min(d, 1/\varepsilon))$, hence $Q_\varepsilon(\mathcal S_d^{\mathrm{Schur}}) = \Omega(\min(\sqrt{d}, \varepsilon^{-1/2}))$.

*Combined with Theorem 4.2, two-sided $\mathrm{QC\text{-}CC}(1, q_B)$ obeys $\Omega(\max(d, \varepsilon^{-1/2})) \le q_B \le O(d/\sqrt{\varepsilon})$.*

*Proof (complete repaired ingredients).*
1. **Tight adaptive $\mathrm{U}(1)^d$ `dSAR` converse (covers subnormalized combs directly):** Pad any trace-non-increasing adaptive $m$-query storing comb to exactly $m$ forward queries to $D(\theta) = \mathrm{diag}(e^{i\theta_1}, \dots, e^{i\theta_d})$ via dummy $|1\rangle$ calls, and dilate to a subnormalized vector $|\Psi(\theta)\rangle = \sum_{\mathbf k \in \mathbb Z_{\ge 0}^d,\,|\mathbf k|=m} e^{i\mathbf k\cdot\theta}|\psi_{\mathbf k}\rangle$ with $\sum_{|\mathbf k|=m}\|\psi_{\mathbf k}\|^2 = \mathbb E_\theta\|\Psi(\theta)\|^2 \le 1$ (Parseval on $\mathrm{U}(1)^d$). For any trace-non-increasing retrieval map $\{R_\alpha\}$ ($\sum_\alpha R_\alpha^\dagger R_\alpha \preceq I$, absorbing $\operatorname{Tr}_E$), since **$\langle D(\theta)|_{RF} = \frac{1}{\sqrt{d}}\sum_{a=1}^d e^{-i\theta_a}\langle a, a|$**, the overlap is
   $$\langle D(\theta)|(I_R \otimes R_\alpha)\big(|\Psi(\theta)\rangle|\Phi_d^+\rangle_{RX}\big) \;=\; \frac{1}{d}\sum_{|\mathbf k|=m}\sum_{a=1}^d e^{i(\mathbf k - e_a)\cdot\theta}\, c_{\alpha,\mathbf k, a}, \qquad c_{\alpha,\mathbf k, a} := \langle a|R_\alpha(|\psi_{\mathbf k}\rangle|a\rangle),$$
   which under $\mathbb E_\theta|\cdot|^2$ pairs **$\mathbf k - e_a = \mathbf k' - e_b =: \mathbf n$** ($|\mathbf n| = m - 1$, *not* $\mathbf k + e_a$!). Let $S(\mathbf n) := \{a \in [d] : \mathbf n + e_a \in \mathbb Z_{\ge 0}^d\}$: then $|S(\mathbf n)| = d$ if $\mathbf n \in \mathbb Z_{\ge 0}^d$ (i.e. $k_a \ge 1$ for $\mathbf k = \mathbf n + e_a$), $|S(\mathbf n)| = 1$ if $\mathbf n$ has a single $-1$ entry (i.e. $k_a = 0$), and $|S(\mathbf n)| = 0$ otherwise. Applying Cauchy–Schwarz on $S(\mathbf n)$, re-indexing $\mathbf k = \mathbf n + e_a$, using $\sum_\alpha |c_{\alpha,\mathbf k, a}|^2 \le \|\psi_{\mathbf k}\|^2$, and writing $s(\mathbf k) := |\{a \in [d] : k_a \ge 1\}| \le \min(m, d)$:
   $$F_{\mathrm{dSAR}}^{\mathrm{U}(1)^d, \mathrm{adapt}}(m) \;=\; \frac{1}{d^2}\sum_\alpha\sum_{\mathbf n}\Big|\sum_{a\in S(\mathbf n)} c_{\alpha, \mathbf n + e_a, a}\Big|^2 \;\le\; \frac{1}{d^2}\sum_{|\mathbf k|=m}\big(d + (d-1)s(\mathbf k)\big)\|\psi_{\mathbf k}\|^2 \;\le\; \frac{1}{d} + \frac{d-1}{d^2}\min(m, d) \;\le\; \min\!\left(1,\, \frac{m+1}{d}\right).$$
   *(Exact equality holds at $m = 0$ [$1/d$], $m = 1$ [$(2d-1)/d^2$, attained by storing $d^{-1/2}\sum_k e^{i\theta_k}|k\rangle$ with $R_0 = \sum_a |a\rangle\langle a|_M\langle a|_X$ interfering all $d$ terms at $\mathbf n = \mathbf 0$ plus $R_{k,a} = |a\rangle\langle k|_M\langle a|_X$ for $k \ne a$], and $m = d$ [$1$]!)*
2. **Diagonal unused-pair bound:** For fixed $U_0 \in \mathrm{U}(d)$ and uniform $D \in \mathrm{U}(1)^d$, entrywise $\mathbb E_D[|U_0 D\rangle\langle D U_0|]_{(a,b),(c,e)} = \frac{1}{d}\delta_{ae}(U_0)_{ba}(U_0)_{ac}^*$. Acting on any matrix $X$ yields $Y_{ab} = \frac{1}{d}(U_0)_{ba}\,(U_0^* X)_{aa}$, so $\|Y\|_F^2 = \frac{1}{d^2}\sum_a |(U_0^* X)_{aa}|^2 \le \frac{1}{d^2}\|X\|_F^2$ and $\|\mathbb E_D[|U_0 D\rangle\langle D U_0|]\|_{\mathrm{op}} = \frac{1}{d}$.
3. **Log-free Steinhaus Gram concentration:** For $r_B$ i.i.d. uniform $D_j \in \mathrm{U}(1)^d$ and $A = \mathrm{Ad}_U$ ($r_A = 1$), $S_0^\dagger S_0 = S_1^\dagger S_1 = G_D$ identically, the Gram matrix of $r_B$ i.i.d. isotropic sub-Gaussian Steinhaus vectors $v_j = (e^{i\theta_{j,1}}, \dots, e^{i\theta_{j,d}})^\top/\sqrt{d} \in \mathbb C^d$. By Vershynin Thm. 4.6.1, $\mathbb E\|G_D - I_{r_B}\|_{\mathrm{op}} \le C(\sqrt{r_B/d} + r_B/d)$. Plugging (1)–(3) into the single-slot adaptive switch master inequality with $r_B = \lfloor c_2\delta^2 d\rfloor$ ($\delta = \frac{1}{2} - \varepsilon$) gives $q_B = \Omega(\delta^4 d)$.
4. **Proof of Part (2):** For independent Haar $U \in \mathrm{SU}(d)$ and uniform $D \in \mathrm{U}(1)^d$, exact Weingarten calculation gives $\mathbb E_{U,D}|\frac{1}{d}\operatorname{Tr}(U^\dagger D^\dagger U D)|^2 = \frac{3}{d(d+1)}$, $\mathbb E_D|\frac{1}{d}\operatorname{Tr}(D)|^2 = \frac{1}{d}$, $b_d^{\mathrm{Schur}} \le \frac{2}{d} + \frac{1}{d^2 - 1}$ (from $F_{\mathrm{dSAR}}^{\mathrm{U}(1)^d}(1) = \frac{2d-1}{d^2} < \frac{2}{d}$), $q_d \ge \frac{1}{4}(1 - 1/d)^2$, and $\mathbb E\|\Pi_{H_d}|r^+\rangle\|^2 = O(1/d)$. Running [05-precision-and-joint-lower-bounds.md](05-precision-and-joint-lower-bounds.md) Theorem 3 verbatim gives $M \cdot N = \Omega(\min(d, 1/\varepsilon))$ for all $\varepsilon \in (0, 1/2)$. $\square$

---

<a id="5-complementary-barriers-qfi-dephasing"></a>
## 5. Complementary Barriers, Small-$q$ Minimax, Local QFI No-Go, and Hidden-Basis Dephasing (`ASB-25`)

### 5.1 After-Call-Flagged Rank-2 Exponential Speedup

**Proposition 5.1 (Exponential Speedup When Classical Branch Flags Are Revealed).**
*For the after-call-flagged rank-2 mixed-unitary channel $B_{\mathrm{flag}}(\rho) = (1-y)|0\rangle\langle 0|_F \otimes \rho + y|1\rangle\langle 1|_F \otimes V\rho V^\dagger$ (unknown $V \in \mathrm{U}(d)$, any $d \ge 2$) and arbitrary $A \in \mathrm{CPTP}_d$, a two-sided adaptive $\mathrm{QC\text{-}CC}(1, q_B)$ protocol (1 call before $A$, $q_B - 1$ calls after $A$) achieves worst-case full half-diamond error $\le y(1 - y)^{q_B - 1}$:*
- *At fixed $y = 1/2$:* error $\le 2^{-q_B}$, so **$q_B = \lceil\log_2(1/\varepsilon)\rceil$** (independent of $d$!).
- *Maximized over unknown $y \in [0, 1]$ ($q_B \ge 2$):* attained at $y^* = 1/q_B$, value
  $$\frac{1}{q_B}\!\left(1 - \frac{1}{q_B}\right)^{q_B - 1} \;=\; \frac{1}{q_B - 1}\!\left(1 - \frac{1}{q_B}\right)^{q_B} \;\le\; \frac{1}{e\,(q_B - 1)} \qquad (\forall\,q_B \ge 2)$$
  *(note $(1 - 1/q_B)^{q_B - 1} > 1/e$ for every finite $q_B$, so the denominator is $q_B - 1$, not $q_B$!)*, giving $q_B = O(1/\varepsilon)$ independent of $d$.

*Proof.* Before $A$, query $B_{\mathrm{flag}}$ on target $T$ if $C = 1$ or dummy $|0\rangle_D$ if $C = 0$, reading $j_1 \in \{0, 1\}$ (input-independent!). If $j_1 = 0$, apply $A$ to $T$ and stop (exact $\mathrm{id}_d$ branch). If $j_1 = 1$, apply $A$ to $T$ (giving $A|\psi\rangle$ on $C=0$, $AV|\psi\rangle$ on $C=1$); then for $b = 2, \dots, q_B$, apply $B_{\mathrm{flag}}$ to $T$ if $C=0$ or $|0\rangle_D$ if $C=1$ and read $j_b$. While $j_b = 0$, both branches are untouched; at the first $j_b = 1$, both branches match $\mathcal S_d[A, \mathrm{Ad}_V]$ identically, so stop. Failure occurs *only* when $j_1 = 1, j_2 = \dots = j_{q_B} = 0$ (prob. $y(1-y)^{q_B-1}$). $\square$

### 5.2 Chained Theorem 5 on $(M, N)$ Diluted Switches Saturates

**Proposition 5.2 (Saturation of Additive Lifting of the $d = 2$ $(1,1)$ Primal Comb).**
Lift the $d = 2$ $(1,1)$ primal perturbation $(\Delta C_{AB}, \Delta C_{BA})$ (computed via Dykstra alternating projections in an orthonormalized $\mathrm{SWAP}_{A\leftrightarrow B}$-symmetric basis, giving $(1,1)$ limit $\eta_+/\lambda^4 \to 8.5385$, `9.4688` at $\lambda = 0.05$) additively to an $(M, N)$ schedule $\sigma$:

$$W_{\mathrm{fwd}} \;=\; \frac{1}{2} W_{T,0} + \frac{\lambda^2}{MN}\sum_{i=1}^M\sum_{j=1}^N \Delta C_{o_\sigma(i,j)}^{(i,j)} \otimes \Big(\frac{I_4}{2}\Big)^{\otimes(M+N-2)},$$

with $W_{\mathrm{rev}}$ reversing $A \leftrightarrow B$. Mixing $(1-\eta)(W_{\mathrm{fwd}} + W_{\mathrm{rev}}) + \eta\,\mathcal D_{\mathrm{dep}}$ gives exact $(1-\eta)T_{\lambda,\lambda}[A, B] + \eta\,\mathcal D_{\mathrm{dep}}$:

| $(M, N)$ & Schedule | $\eta_+ / \lambda^4$ ($\lambda = 0.05$) | Ratio vs $(1,1)$ | Schur $\|X_{(M,N)}\|_{\mathrm{op}}^2$ ratio ($\lambda \to 0$) |
| :--- | :---: | :---: | :---: |
| $(1, 1)$ `A-B` | $9.4688$ | $1.000\times$ | $1.0000\times$ |
| $(1, 2)$ `A-B1-B2` (`fwd` / max `fwd,rev`*) | $4.7810$ / $4.8836^*$ | $0.505\times$ | $0.5250\times$ |
| $(1, 2)$ `B1-A-B2` | $4.9231$ | $0.520\times$ | — |
| $(1, 3)$ `A-B1-B2-B3` / $(1, 4)$ `A-B^4` | — | — | $0.3873\times$ / $0.3269\times$ |
| $(1, \infty)$ mean-field lower bound | — | — | **$\ge 0.1562\times$** *(floor $\ge 0.010398$)* |
| $(2, 2)$ `A1-A2-B1-B2` / `A1-B1-B2-A2` | $2.8641$ / $2.6120$ | $0.302\times$ / $0.276\times$ | — |
| $(2, 2)$ `A1-B1-A2-B2` (alternating) | **$2.4623$** | **$0.260\times$** | — |
| $(\infty, \infty)$ mean-field lower bound | — | — | **$\ge 0.0535\times$** *(floor $\ge 0.003560$)* |

*\*Verified on 20 random rank-4 complex $\mathrm{CPTP}_2^2$ pairs: max identity error `1.11e-15`. Note: the mean-field numbers `0.010398` and `0.003560` are maxima of the product-state numerical range $\sum_r |\langle v_A, v_B|O_r|v_A, v_B\rangle|^2$ over 10,000 random unit vectors $(v_A, v_B)$ — strictly valid **lower bounds** certifying nonzero saturation floors as $M, N \to \infty$ (nonzero even for traceless $O_r$). Hence additive chaining cannot beat $\Theta(1/q^2)$.*

### 5.3 Small-$q$ $\mathrm{SU}(2)$-Covariant Qubit Minimax Combs (Empirical Fixed-Probe Study)

Strictly feasible $\mathrm{SU}(2)$-covariant combs (`comb_err <= 4.5e-16`, $\lambda_{\min}(C) > 0$) evaluated **empirically on the fixed probe $|+\rangle_C|\Phi_2^+\rangle_{PR}$** over a 160-pair training bank and a 600-pair held-out bank (**not** certified worst-case full-diamond norms):

| $q$ & Schedule | Train-160 max (avg) | Held-out-600 max | Held-out rank-$\le 2$ max | $\mathrm{comb\_err}$ | $\lambda_{\min}(C)$ |
| :--- | :---: | :---: | :---: | :---: | :---: |
| $q = 2$ `AB` | $0.38942$ ($0.2624$) | $0.36396$ | $0.32046$ | $3.2\times 10^{-16}$ | $+2.7\times 10^{-7}$ |
| $q = 2$ `50/50 (AB+BA)` | $0.37228$ ($0.2502$) | $0.32885$ | — | $< 10^{-15}$ | $> 0$ |
| $q = 3$ `BBA` (one-sided) | $0.25298$ ($0.1671$) | $0.23080$ | $0.22413$ | $3.4\times 10^{-16}$ | $+9.4\times 10^{-7}$ |
| **$q = 3$ `BAB` (two-sided, $C_{u3}$ init)** | **$0.22489$** ($0.1300$) | **$0.22372$** | **$0.18784$** | $3.6\times 10^{-16}$ | $+2.4\times 10^{-6}$ |
| $q = 3$ `BAB [rank <= 2]` | $0.22158$ ($0.1382$) | $0.27091$ | $0.20446$ | $4.5\times 10^{-16}$ | $+3.3\times 10^{-6}$ |
| $q = 3$ $C_{u3}^{\Phi^+}$ (analytic ref.) | $0.37500$ ($0.1264$) | $0.37496$ | $0.24202$ | $0.0$ | $0.0$ |

### 5.4 Universal No-Go for Local / Covariant Casimir QFI Separations

**Proposition 5.3 (No-Go for Local QFI Separations of the Quantum Switch).**
*For every $d \ge 2$ and every pair of smooth ($C^1$, constant-rank) 1-parameter CPTP families $\mathcal A_\theta, \mathcal B_\theta$ on $\mathbb C^d$, let $F_Q^{(1)}(\mathcal E_\theta) := \max_{\rho_{XR}} F_Q((\mathcal E_\theta \otimes \mathrm{id}_R)(\rho_{XR}))$. Then*

$$F_Q^{(1)}\!\big(\mathcal S_d[\mathcal A_\theta, \mathcal B_\theta]\big) \;\le\; \left(\sqrt{F_Q^{(1)}(\mathcal A_\theta)} + \sqrt{F_Q^{(1)}(\mathcal B_\theta)}\right)^2.$$

*In particular, $F_Q^{(1)}(\mathcal S_d[\mathcal E_\theta, \mathcal E_\theta]) \le 4\,F_Q^{(1)}(\mathcal E_\theta)$ (saturated by $\mathcal E_\theta = \mathrm{Ad}_{e^{i\theta Z/2}}$).*

*Proof.* By Fujiwara–Imai (2008, Thm. 4), $F_Q^{(1)}(\mathcal A_\theta) = 4\inf_{h_A = h_A^\dagger}\|\sum_j \dot{\tilde A}_j^\dagger \dot{\tilde A}_j\|_{\mathrm{op}}$ with $\dot{\tilde A}_j := \dot A_j - i\sum_m (h_A)_{jm} A_m$. For any Hermitian gauges $h_A, h_B$ achieving values $\alpha_A, \alpha_B$, applying the product unitary gauge $u_A(\theta) \otimes u_B(\theta)$ to $W_{jk} = |0\rangle\langle 0|_C \otimes B_k A_j + |1\rangle\langle 1|_C \otimes A_j B_k$ gives $\dot{\tilde W}_{jk} = |0\rangle\langle 0|_C \otimes (\dot{\tilde B}_k A_j + B_k \dot{\tilde A}_j) + |1\rangle\langle 1|_C \otimes (\dot{\tilde A}_j B_k + A_j \dot{\tilde B}_k)$. By orthogonality $|0\rangle\langle 0|_C \perp |1\rangle\langle 1|_C$, $\|\sum_{j,k}\dot{\tilde W}_{jk}^\dagger \dot{\tilde W}_{jk}\|_{\mathrm{op}} = \max(\|X_0 + Y_0\|_{\mathrm{op}}^2, \|X_1 + Y_1\|_{\mathrm{op}}^2)$, where $X_1 := \sum_{j,k}|j,k\rangle\otimes \dot{\tilde A}_j B_k$ obeys $\|X_1\|_{\mathrm{op}}^2 = \|\mathcal B^\dagger(\sum_j \dot{\tilde A}_j^\dagger \dot{\tilde A}_j)\|_{\mathrm{op}} \le \alpha_A$ ($\mathcal B^\dagger$ unital CP) and $Y_1 := \sum_{j,k}|j,k\rangle\otimes A_j \dot{\tilde B}_k$ obeys $\|Y_1\|_{\mathrm{op}}^2 = \alpha_B$. Triangle inequality gives $\|X_1 + Y_1\|_{\mathrm{op}} \le \sqrt{\alpha_A} + \sqrt{\alpha_B}$ (symmetrically for $X_0 + Y_0$). Taking the infimum over $(h_A, h_B)$ and multiplying by $4$ completes the proof. $\square$

**Consequences:**
1. **Repaired Casimir-summed local QFI bound ($\le 4\times$):** For any $\mathrm{U}(d)$-covariant family $\mathcal E_U$ and orthonormal basis $\{H_a\}$ of $\mathfrak{su}(d)$, note that $|\Phi_d^+\rangle$ does **not** attain $\sum_a F_Q^{(1)}(\mathcal E_U, H_a)$ individually (on $\mathrm{Ad}_U$, $\sum_a F_Q^{(1)} / \sum_a F_Q(|\Phi_d^+\rangle)$ grows as $\approx d/2$, reaching `3.86` at $d = 8$!). Nevertheless, the $4\times$ cap on the *simultaneous* Casimir sum **does** hold: **fix** any probe $\rho_{CXR}$ first (reduced target marginal $\sigma_X$), pick the $|\Phi_d^+\rangle$-optimal Hermitian gauges $h_a^*$ (giving operators $\alpha_a := \sum_j \dot{\tilde K}_{a,j}^\dagger \dot{\tilde K}_{a,j}$), use $(X_a + Y_a)^\dagger(X_a + Y_a) \preceq 2(X_a^\dagger X_a + Y_a^\dagger Y_a)$, and sum over $a$ **inside** $\operatorname{Tr}(\sigma_X \cdot)$. By $\mathrm{U}(d)$-covariance, $\sum_a \alpha_a = c\, I_d$ is scalar and $\mathcal E^\dagger(I_d) = I_d$, yielding
   $$\max_{\rho_{CXR}} \sum_a F_Q\!\big(\mathcal S_d[\mathcal E_U, \mathcal E_U](\rho_{CXR}),\, H_a\big) \;\le\; 4\sum_a F_Q\!\big(\mathcal E_U(|\Phi_d^+\rangle),\, H_a\big).$$
2. **Nuisance marginalization is mandatory:** Only *marginalized* (blind) families $\mathbb E_U[\mathcal C[\mathcal E_{\theta, U}]]$ can yield a $d$-growing QFI gap. On continuous-angle Goldin channels $V_\theta|x, \phi_{x,b}\rangle = e^{ib\theta}|s\rangle|x, b\oplus 1\rangle|s\rangle$, the known-basis single-call QFI satisfies $F_Q^{(1)} \ge 4(3 - 2\sqrt{2}) \approx 0.6863$ (via $\sqrt{1-t}|s\rangle|0\rangle + \sqrt{t/L}\sum_x|x,\phi_{x,1}\rangle|x\rangle$ at $t = \sqrt{2}-1$) vs. switch QFI $1.0$, whereas the marginalized switch keeps QFI $1.0$ while marginalized 1-call has QFI $0$.
3. **Small-parameter cancellation:** Interpolating $\theta = \pi/2$ vs $\pi/2 + 4\varepsilon$ (or $\theta = 0$ vs $\delta$, or $p = 2\sqrt{\varepsilon}$) cancels the small parameter identically between switch advantage and ordinary distinguishability, yielding no $\varepsilon \to 0$ blowup.

### 5.5 Hidden-Basis Dephasing vs. Matched Depolarizing (Li Theorem 3)

**Proposition 5.4 (Hidden-Basis Dephasing $\mathcal D_{p, U}$ vs. $\mathcal M_{q_0 p}$).**
Consider distinguishing partial dephasing $\mathcal D_{p, U}(\rho) = (1-p)\rho + p\mathcal D_U(\rho)$ ($U \sim \mathrm{Haar}(\mathrm{U}(d))$) from its exact Haar average $\mathcal M_{q_0 p}$, where $q_0 := \frac{d}{d+1}$ (Li [arXiv:2611.16229](https://arxiv.org/abs/2611.16229) Thm. 3 proves ordinary lower bound $\Omega(d^{1/16}/p)$). A single self-switch at $p = 1$ achieves $P(- \mid \mathcal D_U) = 0$ vs. $P(- \mid \mathcal M_{q_0}) = \frac{d-1}{2(d+1)} \to \frac{1}{2}$ (and powering $\mathcal E^{\lceil 1/p\rceil}$ uses $O(1/p)$ queries).

1. **Rigorous $O(d/p)$ ordinary upper bounds (ruling out $\Omega(d^2/p)$):**
   - *Parallel empirical purity (all $p \in (0, 1]$, rigorous **$O(d/p)$**):* Apply $\mathcal E^{\otimes k}$ to $|\Phi_d^+\rangle^{\otimes k}$ and project each copy onto $\{|\Phi_d^+\rangle, P_\perp\}$ (identical hit probability $p' = p\frac{d-1}{d}$ under both hypotheses). On $m$ surviving $P_\perp$ clicks ($\rho_U^\perp$ of rank $d-1$ vs. $P_\perp/(d^2-1)$ of rank $d^2-1$), measure $T = \binom{m}{2}^{-1}\sum_{i<j}\mathrm{SWAP}_{ij}$. Both hypotheses are uniform on a subspace, so overlapping pairs $(i,j), (i,k)$ have **zero covariance**; $\mathrm{Var}(T) = \binom{m}{2}^{-1}(1 - \operatorname{Tr}(\rho^2)^2) \approx 2/m^2$ vs. mean gap $\frac{1}{d-1} - \frac{1}{d^2-1} = \frac{d}{d^2-1} \approx 1/d$, giving constant advantage at $m = \Theta(d)$, i.e. $k = \Theta(d/p)$. *(Note: naive antisymmetric projection $\Pi_{\mathrm{asym}}^m$ fails because $\operatorname{Tr}(\Pi_{\mathrm{asym}}^m (I/D)^m) = \frac{1}{m!}\prod_{j=0}^{m-1}(1-j/D)$ incurs a $1/m!$ acceptance penalty.)*
   - *Sequential $\mathcal E^2$ ($q = 2d$ at $p = 1$; general-$p$ caveat):* At $p = 1$, $F_{\mathrm{ent}}(\mathcal D_U^2) = \frac{1}{d}$ vs. $F_{\mathrm{ent}}(\mathcal M_{q_0}^2) = \frac{2}{d(d+1)}$, so $d$ independent pairs use $q = 2d$. **Lifting caveat:** naive block powering $\mathcal E^{\lceil 1/p\rceil}$ leaves an identity background $(1-p)^{2m} \approx e^{-2} = \Theta(1)$ with $\Theta(1)$ variance against a $\Theta(1/d)$ mean gap, costing **$O(d^2/p)$** (or **$O(\frac{d\log d}{p})$** with $m = \lceil\ln d / p\rceil$)! Achieving true **$O(d/p)$** sequentially requires **heralded $P_\perp$ clicks** (below).
   - *Sequential Zeno-recycle ($q = d + 1$ at $p = 1$, true **$O(d/p)$** via heralding):* Apply $\mathcal E$ to half of $|\Phi_d^+\rangle$, then for $t = 2, \dots, d+1$ apply $\mathcal E$ and measure $\{|\Phi_d^+\rangle, P_\perp\}$, stopping on $|\Phi_d^+\rangle$. At $p = 1$, $\Pr[\mathrm{hit}\mid\mathcal D_U] \approx 1 - e^{-1}$ (`0.684, 0.656, 0.644` at $d=4,8,16$). Under $\mathcal M_{q_0}$, round 2 sees $\mathcal M_{q_0}^2(|\Phi_d^+\rangle)$ (hit prob $\frac{2}{d(d+1)}$!), giving the exact **unconditional** hit probability
     $$\Pr[\mathrm{hit}\mid\mathcal M_{q_0}] \;=\; 1 - \left(1 - \frac{2}{d(d+1)}\right)\!\left(1 - \frac{1}{d(d+1)}\right)^{d-1} \;\le\; \frac{1}{d}$$
     (`0.2284, 0.1185, 0.0607` at $d=4,8,16$; **not** $\le \frac{1}{d+1}$!). *(If instead one measures $\{|\Phi_d^+\rangle, P_\perp\}$ after round 1 and conditions on $P_\perp$, then $\Pr[\mathrm{hit}\mid P_\perp, \mathcal M_{q_0}] = 1 - (1 - \frac{1}{d(d+1)})^d \le \frac{1}{d+1}$ [`0.186, 0.106, 0.057`], while $\mathcal D_U$'s unconditional hit probability picks up a factor $1 - 1/d$. For general $p$, herald one $P_\perp$ click in $O(1/p)$ calls, then run $\lceil d/p\rceil$ direct $\mathcal E$ Zeno rounds hitting w.p. $p/d$ vs. $p/(d(d+1))$ per round, total **$O(d/p)$**!)*
2. **Parallel $\chi^2$ identity & Monte Carlo evidence (*not* an analytic lower bound; adaptive LB open):** Conditioning on $m \sim \mathrm{Bin}(k, p')$ surviving $P_\perp$ clicks yields the **exact algebraic identity**
   $$\chi^2\!\left(\mathbb E_U[(\rho_U^\perp)^{\otimes m}] \;\Big\|\; \Big(\frac{P_\perp}{d^2-1}\Big)^{\otimes m}\right) \;=\; \mathbb E_{U\sim\mathrm{Haar}}\!\big[(1 + \Delta(U))^m\big] - 1, \qquad \Delta(U) := \frac{d+1}{d-1}\!\left(\sum_{j,k=1}^d |U_{jk}|^4 - \frac{2d}{d+1}\right),$$
   with $\mathbb E[\Delta(U)] = 0$. Monte Carlo checks suggest $d^2\mathrm{Var}(\Delta) \to 4$ (`3.04, 3.19, 3.64, 3.88` at $d=4,8,16,32$) and $\chi^2 \approx e^{2m(m-1)/d^2} - 1$ at $m = d/2$ (`0.360, 0.465, 0.480, 0.601` at $d=8,12,16,24$), consistent with $k = \Omega(d/p)$ for parallel Choi probes — however, bounding $\mathbb E_U[(1+\Delta(U))^m] = O(1)$ analytically for $m = cd$ and proving an **adaptive** $\Omega(d)$ lower bound both remain **open**. *(Note: over real $O(d)$, $|u_j^*\rangle = |u_j\rangle$ allows distinguishing in $q = 2$ queries via SWAP test; over $\mathrm{U}(d)$, Holevo mutual information fails because $|u_1\rangle^{\otimes 2}$ carries only $2\log d$ bits yet distinguishes with $\mathrm{TD} \approx 1/2$.)*

---

<a id="6-rotated-werner-holevo-families"></a>
## 6. High-Rank Rotated Werner–Holevo Switch Families (`ASB-26`)

Independent Haar mixed-unitary channels lose switch coherence above Kraus rank $r = O(d)$ ($\|(\rho_{\mathrm{sw}})_{01}\|_1 = O(d/r)$). Rotated symmetric **Werner–Holevo (WH)** channels break that ceiling with Kraus rank $\frac{d(d+1)}{2} = \Theta(d^2)$ while preserving **exact maximal switch coherence**:

$$A_U^+(\rho) \;:=\; \frac{I_d\operatorname{Tr}\rho + S_U \rho^\top S_U^\dagger}{d + 1}, \qquad A_U^-(\rho) \;:=\; \frac{I_d\operatorname{Tr}\rho - S_U \rho^\top S_U^\dagger}{d - 1}, \qquad S_U := U U^\top \in \mathrm{COE}(d),$$

with Choi states $J(A_U^+) = \frac{I + S_U^{\mathrm{SWAP}}}{d(d+1)} = \frac{2}{d(d+1)}\Pi_{\mathrm{sym}}^U$ and $J(A_U^-) = \frac{2}{d(d-1)}\Pi_{\mathrm{asym}}^U$, where $S_U^{\mathrm{SWAP}} := (I_R \otimes S_U)\mathrm{SWAP}(I_R \otimes S_U^\dagger) = (U^* \otimes U)\mathrm{SWAP}(U^\top \otimes U^\dagger)$. Note $A_U^+ = \mathbb E_{S\sim\mathrm{COE}(d)}[\mathrm{Ad}_{U S U^\dagger}]$ is a continuous mixed-unitary channel (and for $d = 2^n$, the rotated uniform mixture of all $\frac{d(d+1)}{2}$ real symmetric Paulis!).

### 6.1 Exact Switch Identities, Adaptive SQL QFI, $q=1$ SDP, and Pair-Commutator Map

**Proposition 6.1 ($\mathrm{COE}(d)$ Werner–Holevo Switch Identities and Limits).**
1. **Exact unit switch coherence & heralded $A_U^-$:** In $U$'s basis, $A^+$ has real symmetric Kraus operators $K_i^\top = +K_i$. The self-switch $\mathcal S_d[A_U^+, A_U^+]$ has full Kraus operators
   $$W_{ij} \;=\; \frac{1}{2}\big(|+\rangle\langle +| + |-\rangle\langle -|\big)\otimes \{K_i, K_j\} \;+\; \frac{1}{2}\big(|+\rangle\langle -| + |-\rangle\langle +|\big)\otimes [K_j, K_i].$$
   Since $\{K_i, K_j\}^\top = +\{K_i, K_j\}$ and $[K_j, K_i]^\top = -[K_j, K_i]$ (using $O(d)$-irreducibility of $\Lambda^2(\mathbb C^d)$ for all $d \ge 2$), on $|+\rangle_C$ we obtain exact block-diagonality:
   $$\mathcal S_d[A_U^+, A_U^+]\big(|+\rangle\langle +|_C \otimes \rho\big) \;=\; p_+\,|+\rangle\langle +|_C \otimes \mathcal C_U^+(\rho) \;+\; p_-\,|-\rangle\langle -|_C \otimes A_U^-(\rho), \qquad p_- = \frac{(d-1)(d+2)}{2(d+1)^2} \to \frac{1}{2},$$
   with **exact unit coherence** $\|2\Gamma_{++}\|_1 = \operatorname{Tr}(2\Gamma_{++} S_U^{\mathrm{SWAP}}) = 1$ (and identically $\|2\Gamma_{--}\|_1 = \|2\Gamma_{+-}\|_1 = 1$) for all $d \ge 2$! Any $\varepsilon$-simulator ($\varepsilon < p_-$) conditioned on $C = |-\rangle$ approximates $A_U^-$ in half-diamond distance within $\frac{2\varepsilon}{p_- - \varepsilon}$ ($O(\varepsilon/p_-)$ for $\varepsilon \le p_-/2$).
2. **Exact adaptive SQL QFI ($\Omega(d^2)$ learning bound):** For orthonormal traceless real symmetric generators $\{H_a\}_{a=1}^m$ ($\operatorname{Tr} H_a^2 = 1$, $m = \frac{(d-1)(d+2)}{2}$), the explicit Hermitian gauge $h_{kj} := -\frac{d(d+1)}{2(d+2)}\operatorname{Tr}(H_a\{K_k, K_j\})$ gives $\beta(h) = 0$ identically and $\sum_{a=1}^m \alpha_{H_a} = 2(d-1) I_d$. Because the basepoint reduced state $\rho_t$ entering slot $t$ of any purified adaptive $q$-query comb is **independent of $a$**, cross terms vanish via $\beta(h) = 0$ and summing over $a$ *inside* $\operatorname{Tr}(\rho_t \sum_a \alpha_{H_a})$ yields
   $$\sum_{a=1}^m F_Q\!\big(\mathcal C[A_U^+],\, H_a\big) \;\le\; 4\sum_{t=1}^q \operatorname{Tr}\!\big(\rho_t \cdot 2(d-1)I_d\big) \;=\; 8 q (d - 1)$$
   (by Bayesian/van Trees Cramér–Rao, explicitly *learning* $S_U$ requires $q = \Omega(d^2)$ adaptive queries). Also exact $\mathbb E_U[A_U^+] = \mathcal M_{1 - (d+1)^{-2}}$.
3. **$q = 1$ covariant parallel SDP value:** Setting $v_q^{\mathrm{par}}(d) := \max_{\mathcal R\text{ CPTP}}\mathbb E_U[\operatorname{Tr}((-S_U^{\mathrm{SWAP}})\mathcal R(J(A_U^+)^{\otimes q}))]$, at $q = 1$ we have $v_1^{\mathrm{par}}(d) = -\frac{2}{d(d+1)^2}$ (equivalently $\mathbb E_U[\operatorname{Tr}(\Pi_{\mathrm{asym}}^U \mathcal R(J(A_U^+)))] = \frac{1}{2} - \frac{1}{d(d+1)^2}$), attained by the commutator channel mapping $|X\rangle\langle X| \mapsto \frac{1}{2d}\sum_k |[T_k, X]\rangle\langle [T_k, X]|$ on $P_\perp$ **and $|\Phi_d^+\rangle\langle\Phi_d^+| \mapsto \frac{P_\perp}{d^2 - 1}$** (mapping $|\Phi_d^+\rangle$ to $I/d^2$ would give $-\frac{2}{d^2(d+1)}$). For $d = 2$ on $P_\perp \cong \mathbb R^3$, exact $\mathrm{SO}(3)$ SDP values are $k = 0 \mapsto 1/3$, $k = 1 \mapsto 1/2$, $k = 2 \mapsto 23/36$.
4. **Exact $q = 2$ Lie-bracket map & state-vs-channel caveat:** Since $[\mathrm{Sym}_U, \mathrm{Sym}_U] \subseteq \mathrm{Asym}_U$, the $U$-independent partial isometry $K(|X\rangle|Y\rangle) := \frac{1}{\sqrt{2d}}|[X, Y]\rangle$ ($K K^\dagger = P_\perp$; note $\|K|_{\mathrm{Sym}\otimes\mathrm{Sym}}\|_{\mathrm{op}} = \sqrt{d+2}$ holds only for *fixed* $U$, while $\operatorname{span}_U(\mathrm{Sym}_U^{\otimes 2}) = \mathbb C^{d^4}$ forces $\|K\|_{\mathrm{op}} = \sqrt{2d}$!) maps $J(A_U^+)^{\otimes 2}$ strictly into $\mathrm{Asym}_U$ with exact success probability $p_2 = \frac{(d-1)(d+2)}{d^2(d+1)^2} = \frac{2p_-}{d^2}$. Sequential pairwise testing across $\binom{q}{2}$ copies gives:
   - **Raw $J(A_U^+)^{\otimes q}$:** at $d = 3$, $p_2 = 10/144 = 0.0694$; $(d=3, q=3)$: $p_{\mathrm{acc}} = 0.1882$, $\Pr[\mathrm{Asym}_U\mid\mathrm{acc}] = 0.9748$; $(d=2, q=4)$: $p_{\mathrm{acc}} = 0.3960$, $\Pr[\mathrm{Asym}_U\mid\mathrm{acc}] = 1.0000$.
   - **$P_\perp$-projected copies $\rho_U^\perp$** (each pre-projection succeeds w.p. $1 - \frac{2}{d(d+1)}$): at $d = 3$, $p_2^\perp = 0.10$; $(d=3, q=3)$: $p_{\mathrm{acc}} = 0.2652$, $\Pr[\mathrm{Asym}_U\mid\mathrm{acc}] = 0.9690$; $(d=3, q=4)$: $p_{\mathrm{acc}} = 0.4492$, $\Pr[\mathrm{Sym}_U\mid\mathrm{acc}] = 0.0531$; $(d=2, q=4)$: $p_{\mathrm{acc}} = 0.6609$, $\Pr[\mathrm{Asym}_U\mid\mathrm{acc}] = 1.0000$.
   - *Two essential caveats:* (i) bounding multi-pair leakage into $\mathrm{Sym}_U$ by $O(q^2/d^2)$ for general $d$ is **empirically supported, not formally proved** (naive gentle measurement loses $O(q^2/d)$); (ii) this protocol solves only the **state-generation task** $A_U^{+\otimes q} \mapsto J(A_U^-)$ (simulator owns both $X$ and $R$), **not** the **channel-simulation task** where the verifier holds $R$ untouched!

### 6.2 Weighted-Commutator Known-Input Avoidance

For every $\mathcal N_U \in \mathrm{CPTP}_d$, the exact **Horodecki–Nielsen identity** reads (putting $|v_\psi\rangle := S_U|\psi^*\rangle$):

$$\mathbb E_{\psi\sim\mathrm{Haar}(\mathbb C^d)}\!\big[\langle v_\psi|\mathcal N_U(|\psi\rangle\langle\psi|)|v_\psi\rangle\big] \;=\; \frac{2}{d + 1}\operatorname{Tr}\!\big(\Pi_{\mathrm{sym}}^U J(\mathcal N_U)\big).$$

While unentangled $|0\rangle$ probes give $\rho_{v_0}^{\otimes q}$ requiring $q = \Omega(d^2)$ to avoid $|v_0\rangle$, weighted entangled probes succeed on a **single pair** with probability $\sim \frac{1}{4d^2}$:

**Proposition 6.2 (Exact Single-Pair Weighted-Commutator Avoidance).**
*Prepare $|\psi\rangle_{RX} := (D\otimes I)|\Phi_d^+\rangle$ with $D_0 = \sqrt{d/2}$ and $D_j = \sqrt{\frac{d}{2(d-1)}}$ ($j \ge 1$), set $\tau_U := (D\otimes I)J(A_U^+)(D\otimes I)$, define $K_0 : (\mathbb C^{d^2})^{\otimes 2} \to \mathbb C^d$ by*

$$K_0\big(|r_1, f_1\rangle |r_2, f_2\rangle\big) \;:=\; \frac{\delta_{r_2, 0}\,\delta_{r_1, f_2}}{D_{f_2} D_0}\,|f_1\rangle \;-\; \frac{\delta_{r_1, 0}\,\delta_{r_2, f_1}}{D_0 D_{f_1}}\,|f_2\rangle,$$

*and set $\tilde K_0 := K_0 / \|K_0\|_{\mathrm{op}}$. Then for every $d \ge 2$ and every $U \in \mathrm{U}(d)$: $\|K_0\|_{\mathrm{op}} = \frac{\sqrt{8(d^2 - 2d + 2)}}{d}$, and*

$$\tilde K_0(\tau_U \otimes \tau_U)\tilde K_0^\dagger \;=\; p_{\mathrm{succ}}(d)\, A_U^-(|0\rangle\langle 0|), \qquad p_{\mathrm{succ}}(d) \;=\; \frac{(d - 1)(d + 2)}{4(d + 1)^2(d^2 - 2d + 2)} \;\sim\; \frac{1}{4 d^2}.$$

*Proof.* On $\tau_U^{\otimes 2}$, $D_{r_1}^{-1} D_{r_2}^{-1}$ cancels $D \otimes D$, reducing $K_0(\tau_U^{\otimes 2})K_0^\dagger$ to $K_{\mathrm{raw}}(J(A_U^+)^{\otimes 2})K_{\mathrm{raw}}^\dagger$ with $K_{\mathrm{raw}}(|M_1\rangle|M_2\rangle) = d^{-1}([M_1, M_2]|0\rangle)$. For $M_1, M_2 \in \mathrm{Sym}_U$, $[M_1, M_2] = U C U^\dagger$ ($C^\top = -C$), so $\langle v_0|[M_1, M_2]|0\rangle = \langle u|C|u^*\rangle = 0$ ($|u\rangle := U^\top|0\rangle$). Slicing $R$ onto $|0\rangle_R$ divides the full commutator trace $\frac{2(d-1)(d+2)}{d(d+1)^2}$ by $d$, giving $\frac{2(d-1)(d+2)}{d^2(d+1)^2} A_U^-(|0\rangle\langle 0|)$. Computing $K_0 K_0^\dagger$: diagonal with entry $8(d-1)^2/d^2$ at $f = 0$ and $2/D_0^4 + 2(d-1)/(D_j^2 D_0^2) = 8(d^2 - 2d + 2)/d^2$ at $f \ge 1$. Dividing yields $p_{\mathrm{succ}}(d)$. $\square$

*Status of multi-pair $O(d)$ avoidance (empirical, unproved for general $d$):* Applying $\{\tilde K_0^\dagger\tilde K_0, I - \tilde K_0^\dagger\tilde K_0\}$ sequentially over all $\binom{q}{2}$ pairs of $\tau_U^{\otimes q}$ does **not** yet have a formal general-$d$ proof (naive gentle measurement loses $O(q^2/d)$, and worst-case $\|\sum_{a<b} E_{ab}\|_{\mathrm{op}} = \Omega(q^2/d)$). However, exact rank-$d$ single-failure disturbance checks strongly support $O(d)$ empirically (while note this still clones known $|0\rangle$, inapplicable to unknown-input channel conversion with verifier-held $R$!):

| $d$ | $d^2\cdot\mathrm{TD}(\tau_{\mathrm{fail}}, \tau_U)$ | $d^3\cdot\langle v_0|\sigma_2|v_0\rangle$ | $p_2 / p_1$ | Mean-field ($k = 3d$): $p / p_1$ | Mean-field ($k = 3d$): $d\langle v_0|\sigma|v_0\rangle$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| 2 | `0.134` | `0.144` | `0.9556` | `0.6472` | `0.1466` |
| 4 | `0.108` | `0.129` | `0.9953` | `0.8920` | `0.1870` |
| 6 | `0.097` | `0.134` | `0.9983` | `0.9465` | `0.1289` |
| 8 | `0.091` | `0.132` | `0.9992` | `0.9642` | `0.1023` |

### 6.3 Pointwise No-Go for Memoryless 1-Slot Wrappers

**Proposition 6.3 (Memoryless 1-Slot Wrapper No-Go).**
*For every $d \ge 2$, every fixed $U \in \mathrm{U}(d)$, and every pair $\mathcal P, \mathcal E \in \mathrm{CPTP}_d$ (even $U$-dependent!),*

$$\operatorname{Tr}\!\big(\Pi_{\mathrm{asym}}^U\, J(\mathcal E \circ A_U^+ \circ \mathcal P)\big) \;\le\; \frac{d}{2(d + 1)} \;<\; \frac{1}{2},$$

*attained by $\mathcal P = \mathrm{id}_d$ and $\mathcal E(\rho) = \frac{d I_d - \rho}{d^2 - 1}$ (or $\mathcal E = A_U^-$).*

*Proof.* Write $\mathcal P(\rho) = \sum_\alpha P_\alpha \rho P_\alpha^\dagger$, $\mathcal E(\sigma) = \sum_\beta E_\beta \sigma E_\beta^\dagger$, $S := S_U = U U^\top$ ($S^\top = S$), and $M_{\alpha\beta} := E_\beta S P_\alpha^*$. Then $(\mathcal E\circ A_U^+\circ\mathcal P)(\rho) = \frac{1}{d+1}(\mathcal E(I)\operatorname{Tr}\rho + \sum_{\alpha,\beta} M_{\alpha\beta}\rho^\top M_{\alpha\beta}^\dagger)$. Using $(S_U^{\mathrm{SWAP}})_{(r',f'),(r,f)} = S_{f' r} S_{f r'}^*$:
- First term: $\frac{1}{d(d+1)}\sum_{r,f,f'}\mathcal E(I)_{ff'} S_{f' r} S_{f r}^* = \frac{\operatorname{Tr}(\mathcal E(I))}{d(d+1)} = \frac{1}{d+1}$ (using $S S^\dagger = I_d$ and $\operatorname{Tr}\mathcal E(I) = d$).
- Second term: each normalized Choi matrix $\frac{1}{d}[(I\otimes M)\mathrm{SWAP}(I\otimes M^\dagger)]_{(r,f),(r',f')} = \frac{1}{d} M_{f r'} M_{f' r}^*$ contributes $\frac{1}{d}\sum_{r,f,r',f'} S_{f' r} M_{f' r}^*\, S_{f r'}^* M_{f r'} = \frac{1}{d}\operatorname{Tr}(S^\top M^*)\operatorname{Tr}(S^\dagger M) = \frac{1}{d}\operatorname{Tr}(M^\dagger S)\operatorname{Tr}(S^\dagger M) = \frac{1}{d}|\operatorname{Tr}(S^\dagger M)|^2 \ge 0$.

Hence $\operatorname{Tr}(S_U^{\mathrm{SWAP}} J(\mathcal E\circ A_U^+\circ\mathcal P)) \ge \frac{1}{d+1}$, and $\Pi_{\mathrm{asym}}^U = \frac{1}{2}(I - S_U^{\mathrm{SWAP}})$ yields the bound. $\square$

### 6.4 Adaptive Measure-and-Operate $\Omega(\delta^2 d^2)$ Lower Bound

**Theorem 6.4 (Adaptive Measure-and-Operate Conversion Needs $\Omega(\delta^2 d^2)$ Queries).**
*Let $d \ge 2$ and $\delta \in (0, 1/2]$. Any algorithm making $q$ arbitrary adaptive queries to $A_U^+$ ($U \sim \mathrm{Haar}(\mathrm{SU}(d))$), measuring to obtain classical outcome $w$, and then applying a $w$-dependent CPTP channel $\mathcal R_w$ ($k = 0$) satisfying $\mathbb E_{U,w}[\operatorname{Tr}(\Pi_{\mathrm{asym}}^U J(\mathcal R_w))] \ge \frac{1}{2} + \delta$ requires*

$$q \;\ge\; \frac{\delta^2\, d^2}{16\ln\!\big(\frac{2d}{d+1}\big)} \;>\; \frac{\delta^2\, d^2}{16\ln 2} \;>\; 0.090\,\delta^2\, d^2.$$

*If the second stage instead runs a $w$-dependent $k = 1$ online comb $\mathcal C_w[A_U^+]$ with blind mean $\mathbb E_U[\operatorname{Tr}(\Pi_{\mathrm{asym}}^U J(\mathcal C_w[A_U^+]))] \le \frac{1}{2}$ (automatic for memoryless $(\mathcal P_w, \mathcal E_w)$ by Prop. 6.3, and whenever $v_1^{\mathrm{ch}}(d) \le 0$), then $q \ge \frac{\delta^2 d^2}{64\ln 2} > 0.022\,\delta^2 d^2$.*

*Proof.*
1. *$< 1$ bit per adaptive query:* Since $J(A_U^+) = \frac{2}{d(d+1)}\Pi_{\mathrm{sym}}^U \preceq \frac{2d}{d+1} J(\Omega)$, we have $A_U^+ \le_{\mathrm{CP}} \frac{2d}{d+1}\Omega$. Comparing the pre-measurement state $\omega_M(U)$ against the fixed state $\sigma_M$ obtained by substituting $\Omega$ in all $q$ slots gives $0 \preceq \omega_M(U) \preceq (\frac{2d}{d+1})^q \sigma_M$, so $I(U : w) \le \mathbb E_U D(\omega_M(U)\|\sigma_M) \le q\ln\frac{2d}{d+1} < q\ln 2$.
2. *Exact $2/\sqrt{d}$-Lipschitz bound on $\mathrm{SU}(d)$:* For fixed $\mathcal R(\tau) = \sum_\alpha K_\alpha \tau K_\alpha^\dagger$ ($\sum_\alpha K_\alpha^\dagger K_\alpha = I_d$, $\rho := J(\mathcal R)$), put $f_{\mathcal R}(U) := \operatorname{Tr}((\Pi_{\mathrm{asym}}^U - \frac{1}{2}I)\rho) = -\frac{1}{2}\operatorname{Tr}(S_U^{\mathrm{SWAP}}\rho)$. Its mean satisfies $\mathbb E_U[f_{\mathcal R}(U)] \le -\frac{1}{2(d+1)} < 0$ (as $\mathbb E_U[S_U^{\mathrm{SWAP}}] = \Pi_{\Phi^+} + \frac{1}{d+1}(I - \Pi_{\Phi^+})$). For $U, U' \in \mathrm{SU}(d)$, put $\Delta := S - S'$ ($\|\Delta\|_F \le 2\|U - U'\|_F$) and $X := \operatorname{Tr}_R[\mathrm{SWAP}(I_R \otimes S^\dagger)\rho] = \frac{1}{d}\sum_\alpha K_\alpha^\top S^\dagger K_\alpha^\dagger$ (using $S^\top = S$). For any matrix $A$ with $\|A\|_F = 1$, transposing inside the trace gives $\operatorname{Tr}(AX) = \frac{1}{d}\sum_\alpha \operatorname{Tr}((K_\alpha^* S^*)(K_\alpha A^\top))$, so Cauchy–Schwarz yields (using only TP $\sum_\alpha K_\alpha^\dagger K_\alpha = I_d$, valid for non-unital $\mathcal R$!):
   $$|\operatorname{Tr}(AX)| \;\le\; \frac{1}{d}\sqrt{\sum_\alpha \|K_\alpha A^\top\|_F^2}\,\sqrt{\sum_\alpha \|K_\alpha^* S^*\|_F^2} \;=\; \frac{1}{d}\sqrt{\operatorname{Tr}(A^* A^\top)}\,\sqrt{\operatorname{Tr}(I_d)} \;=\; \frac{1}{\sqrt{d}},$$
   so $\|X\|_F \le d^{-1/2}$ and $|f_{\mathcal R}(U) - f_{\mathcal R}(U')| \le \frac{\|\Delta\|_F}{\sqrt{d}} \le \frac{2}{\sqrt{d}}\|U - U'\|_F$. For a $k$-slot comb, on any pure $|\psi\rangle_{RX} = \sum_{r,x}\Psi_{rx}|r,x\rangle$ ($\|\Psi\|_F = 1$, $\|\Psi\|_1 \le \sqrt{d}$), the partial transpose is **$|\psi\rangle\langle\psi|^{T_X} = (\Psi \otimes \Psi^\dagger)\mathrm{SWAP}$**, so $\|(I\otimes\Delta)(\Psi\otimes\Psi^\dagger)\mathrm{SWAP}\|_1 = \|\Psi\|_1\|\Delta\Psi^\dagger\|_1 \le \sqrt{d}\|\Delta\|_F$ and $\frac{1}{2}\|A_U^+ - A_{U'}^+\|_\diamond \le \frac{\sqrt{d}}{d+1}\|\Delta\|_F \le \frac{2}{\sqrt{d}}\|U - U'\|_F$, making $f_{\mathcal C_k}$ $\frac{2(k+1)}{\sqrt{d}}$-Lipschitz.
3. *Meckes MGF + Donsker–Varadhan:* By Bakry–Émery/Herbst on $\mathrm{SU}(d)$ ($\mathrm{Ric} = \frac{d}{2} g_{\mathrm{HS}}$, Meckes 2019 Thm. 5.16), $\mathbb E_U[e^{\lambda f_w(U)}] \le e^{\lambda^2 L^2 / d}$ for $\lambda > 0$, so $I(U : w) \ge \lambda\delta - \lambda^2 L^2 / d$. Optimizing $\lambda = \frac{\delta d}{2 L^2}$ gives $q\ln\frac{2d}{d+1} \ge \frac{\delta^2 d}{4 L^2}$; plugging $L = 2/\sqrt{d}$ ($k=0$) and $L = 4/\sqrt{d}$ ($k=1$) completes the proof. $\square$

*(Obstruction to coherent retrieval: For coherent quantum memory $\mathcal R : XM \to F$, the operator $B(U)$ stays $\frac{2}{\sqrt{d}}$-operator-Lipschitz independently of $\dim M$, yet its pointwise matrix carré du champ satisfies $\|\Gamma(B)(I)\|_{\mathrm{op}} = 1.949, 1.905, 1.709, 1.572$ at $d = 2, 3, 4, 5$ — failing to decay as $O(1/d)$ due to off-diagonal coherent transitions, blocking naive Huang–Tropp matrix concentration.)*

### 6.5 Certified Exact Primal–Dual SDP Hierarchy at $d = 2, q = 2$ (Corrected `74/135`!)

Using the exact degree-6 $\mathrm{SO}(3)$ moment tensor on $S^2$ ($\Pi_{\mathrm{asym}}^U = |n\cdot\sigma\rangle\langle n\cdot\sigma|$ at $d = 2$), certified primal–dual ADMM yields the exact maxima of $\mathbb E_U[\operatorname{Tr}(\Pi_{\mathrm{asym}}^U J)]$:

| Model ($d = 2$, $A_U^+ \mapsto A_U^-$) | Certified Primal LB | Certified Dual UB | Duality Gap | Excess over $1/2$ |
| :--- | :---: | :---: | :---: | :---: |
| $q = 0$ depolarizing ($\Omega$) | $0.250000$ ($1/4$) | $0.250000$ | exact | $-0.25000$ |
| $q = 0$ optimal traceless ($P_\perp/3$) | $0.333333$ ($1/3$) | $0.333333$ | exact | $-0.16667$ |
| $q = 1$ memoryless $\mathcal E\circ A_U^+\circ\mathcal P$ (Prop. 6.3) | $0.333333$ ($1/3$) | $0.333333$ | exact | $-0.16667$ |
| $q = 1$ comb with memory (untouched $R$, & state) | $0.444444$ ($4/9$) | $0.444444$ | exact | $-0.05556$ |
| $q = 2$ **`CHANNEL par` (untouched $R$)** | **$0.5015072$** | **$0.5015072$** | `1.9e-13` | **`+0.001507`** |
| $q = 2$ **`CHANNEL seq` (untouched $R$)** | **$0.5230036$** | **$0.5230036$** | `1.9e-13` | **`+0.023004`** |
| $q = 2$ `STATE par` product Bell $J(A_U^+)^{\otimes 2}$ | **$0.5481481$ (`74/135`)** | **$0.5481481$ (`74/135`)** | `< 1e-15` | **`+0.048148`** |
| $q = 2$ `STATE par` (entangled probe, touched $R$) | $0.5487317$ | $0.5487317$ | `2.0e-15` | `+0.048732` |
| $q = 2$ `STATE seq` (adaptive, touched $R$) | $0.5493121$ | $0.5493121$ | `3.0e-15` | `+0.049312` |
| Indefinite causal order ($\mathcal S_2[A_U^+, A_U^+]$ on $\|-\rangle$) | $1.000000$ (w.p. $2/9$) | $1.000000$ | exact | `+0.50000` |

> **Audit correction on `STATE par` product-Bell (`74/135`, not `44/81`):** Decomposing $(\mathbb C^4)^{\otimes 2} = (\mathbf 1_{\Phi^+} \oplus \mathbf 3)^{\otimes 2}$, $(\Phi^+,\Phi^+)$ gives $\frac{1}{27}$, $(\Phi^+,\mathbf 3)\oplus(\mathbf 3,\Phi^+)$ gives $\frac{2}{9}$, and $\Lambda^2\mathbf 3 \cong \mathbf 3$ gives $\frac{1}{9}$ (sum $\frac{10}{27}$). On $\operatorname{Sym}^2(\mathbf 3) = \mathbf 1 \oplus \mathbf 5$, **dephasing** $\mathbf 1$ vs. $\mathbf 5$ gives $\frac{2}{81} + 5\cdot\frac{4}{135} = \frac{14}{81}$, total `44/81 = 0.543210`. Allowing **coherent $\mathbf 1 \leftrightarrow \mathbf 5$ mixing** in the multiplicity-2 $J = 1$ block couples eigenvalues $(\frac{2}{81}, \frac{2}{405}) \mapsto (0, \frac{4}{135})$, lifting $\mathbf 1 \oplus \mathbf 5$ to $6\cdot\frac{4}{135} = \frac{8}{45}$ and the true exact CPTP optimum to **$\frac{10}{27} + \frac{8}{45} = \frac{74}{135} = 0.548148148\ldots$** (`+2/405 = +0.004938` higher!). Entangled input `st_par` (`0.548732`) still strictly beats `prod_bell` (`0.548148`), by `+0.000584`.

### 6.6 Full-$\mathrm{U}(d)$ Two-Channel Werner–Holevo Switch

**Proposition 6.5 (Full-$\mathrm{U}(d)$ Two-Channel WH Switch).**
*For every $d \ge 2$, every unitary $W \in \mathrm{U}(d)$ (not restricted to symmetric $W = U U^\top$), and all sign pairs $s_1, s_2 \in \{+, -\}$ (at $d = 2$, $\Psi_{W,-} = \mathrm{Ad}_{WY}$ is unitary), define $\Psi_{W,\pm}(\rho) := \frac{I_d\operatorname{Tr}\rho \pm W\rho^\top W^\dagger}{d \pm 1}$. Then $\mathcal S_d[\Psi_{W, s_1}, \Psi_{W^\top, s_2}]$ on $|+\rangle_C|\Phi_d^+\rangle_{RT}$ has exact maximal coherence $\|2 S_{01}\|_1 = \operatorname{Tr}(2 S_{01} U_W) = 1$, witnessed by the unitary $U_W := s_1 s_2 (W^* \otimes W)\mathrm{SWAP}$.*

*Proof.* Write Kraus operators $K_i = W A_i$ ($A_i^\top = s_1 A_i$) and $L_j = W^\top B_j$ ($B_j^\top = s_2 B_j$). Then $W^\top(K_i L_j)^\top W^* = s_1 s_2 W^\top B_j W A_i W^\top W^* = s_1 s_2 L_j K_i$. Vectorizing ($|XMY\rangle = (Y^\top\otimes X)|M\rangle$, $|M^\top\rangle = \mathrm{SWAP}|M\rangle$) yields $|L_j K_i\rangle = s_1 s_2 (W^\dagger\otimes W^\top)\mathrm{SWAP}|K_i L_j\rangle$, so $2 S_{01} = s_1 s_2 (W^\dagger\otimes W^\top)\mathrm{SWAP}\cdot J(\Psi_{W,s_1}\circ\Psi_{W^\top,s_2})$, whose trace norm equals $\operatorname{Tr}(2 S_{01} U_W) = \operatorname{Tr}(J) = 1$. $\square$

*(Covariance law: since $(R^\dagger\rho R)^\top = R^\top\rho^\top R^*$, $\Psi_{W,+}$ satisfies the exact independent left–right $\mathrm{U}(d)\times\mathrm{U}(d)$ covariance **$L\,\Psi_{W,+}(R^\dagger\rho R)\,L^\dagger = \Psi_{L W R^\top, +}(\rho)$**. Note also on $d = 2^n$ symmetric Paulis: if the Pauli index is revealed post-call, $\mathcal S_d[A_U^+, A_U^+]$ is exact in $q = 2$ queries via the known commutation sign $\chi(i_1, i_2) \in \{\pm 1\}$!)*

### 6.7 Exact $B_{3,3}(d)$ Walled-Brauer `COE(d)` SDP Scaling ($d = 2..10$) & Unbalanced PBT Mechanism

**Proposition 6.6 (`COE(d)` $B_{3,3}(d)$ Certified SDP Table and `ch_seq > st_par` Crossover).**
Under $U \mapsto VU$ ($S_U \mapsto V S_U V^\top$), any $q = 2$ comb $C \succeq 0$ has $(F, A_1, A_2) \sim V$ and $(R, B_1, B_2) \sim V^*$, so the optimal twirled comb lies in the **walled Brauer algebra $B_{3,3}(d)$** ($\dim = 6! = 720$, 15 irreps, max block size $18\times 18$ for all $d \ge 2$). Using exact $\mathrm{COE}(d)$ Weingarten calculus ($m = 1, 2, 3$):

| $d$ | $q = 1$ `ch` ($\frac{1}{2}-\frac{1}{d(d+1)^2}$) | `ch_par` ($q=2$) | $d^2(\text{ch\_par}-\frac{1}{2})$ | `ch_seq` ($q=2$) | $d(\text{ch\_seq}-\frac{1}{2})$ | `st_par` ($q=2$) | $d^2(\text{st\_par}-\frac{1}{2})$ | `st_seq` ($q=2$) | $d(\text{st\_seq}-\frac{1}{2})$ | Max Duality Gap |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **2** | `0.4444444` ($4/9$) | `0.5015072` | `0.0060` | **`0.5230036`** | `0.0460` | `0.5487317` | `0.1949` | `0.5493121` | `0.0986` | `1.9e-13` |
| **3** | `0.4791667` ($23/48$) | `0.5119497` | `0.1075` | **`0.5332102`** | `0.0996` | `0.5496368` | `0.4467` | `0.5594582` | `0.1784` | `9.4e-13` |
| **4** | `0.4900000` ($49/100$) | `0.5098681` | `0.1579` | **`0.5304271`** | `0.1217` | `0.5374921` | `0.5999` | `0.5529628` | `0.2119` | `5.9e-07` |
| **5** | `0.4944444` ($89/180$) | `0.5074590` | `0.1865` | **`0.5271061`** | `0.1355` | `0.5281453` | `0.7036` | `0.5472762` | `0.2364` | `3.0e-06` |
| **6** | `0.4965986` ($73/147$) | `0.5056730` | `0.2042` | **`0.5243275`** | `0.1460` | `0.5216331` | `0.7788` | `0.5429667` | `0.2578` | `1.1e-05` |
| **8** | `0.4984568` ($323/648$) | `0.5035001` | `0.2240` | **`0.5201735`** | `0.1614` | `0.5137585` | `0.8805` | `0.5359208` | `0.2874` | `9.2e-04` |
| **10**$^\dagger$ | `0.4991736` ($302/605$) | `0.5023387` | `0.2339` | **`0.5171686`** | `0.1717` | `0.5094627` | `0.9463` | `0.5304866` | `0.3049` | `1.4e-02` |

*$^\dagger$At $d = 10$, primal entries remain strictly valid lower bounds, while the duality gap `1.4e-2` makes dual upper bounds loose relative to `ch_par - 0.5` and `st_par - 0.5`. For `st_par` alone, primal LBs reach `0.504622` ($d = 15$, $d^2\text{ex} = 1.040$) and `0.502722` ($d = 20$, $d^2\text{ex} = 1.089$).*

- **Certified `ch_seq > st_par` crossover at $d = 6$:** `ch_seq` (untouched $R$, bracket `[0.5243275, 0.5243275]`, gap `1.98e-11`) strictly beats `st_par` (touched $R$, bracket `[0.5216331, 0.5216442]`, gap `1.10e-5`) by certified lower-minus-upper separation **`+0.0026833 > 0`** (`244×` gap).
- **Why `ch_seq - 1/2 = \Theta(1/d)` still needs $q = \Theta(d^2)$ (unbalanced PBT switch):** Putting $N = q - 1$ calls to $A_U^+$ before final call $A_q$, branch $|0\rangle_C$ runs $X \to A_a \to A_q \to F$ with **no teleportation** (amplitude $1$), while branch $|1\rangle_C$ runs $X \to A_q$ and teleports into port $a$ via coherent $N$-port pPBT with **amplitude $\sqrt{p(N)/N}$** (optimal entangled-resource pPBT [arXiv:1612.09260](https://arxiv.org/abs/1612.09260) has $p(N) = \frac{N}{N + d^2 - 1}$ aligning $|0\rangle_C$ via $\Theta_{\bar a}^{1/2}$; plain Bell pairs with the Bell-monogamy instrument give $p(N) = \frac{N}{d^2 + d(N-1)}$, still $\approx N/d^2$ for $N \ll d$). Measuring $C$ in $\{|m\rangle = \cos\phi|0\rangle - \sin\phi|1\rangle, |m_\perp\rangle\}$ yields an interference cross term $+2\cos\theta\sin\theta\cos\phi\sin\phi\, p_-\sqrt{p(N)} = \mathbf{\Theta(\sqrt{q}/d)}$! *(Fallback caveat: plugging the heuristic $q = 1$ fallback $a_1 = \frac{1}{2} - \frac{1}{d(d+1)^2}$ at $N = 1$ recovers 89–93% of the SDP excess [`+0.0272` vs `+0.0304` at $d=4$]; using an **honest** $q = 0$ fallback $a_0 = \frac{d}{2(d+1)}$ is negative at $N = 1$ and turns strictly positive $+\Theta(\sqrt{q}/d)$ for all $N \ge 5$ [`+0.0091` at $d=6, N=5$; `+0.0685` at $d=6, N=20$].)* Meanwhile, in `ch_par`, *both* branches must teleport, giving cross term $\Theta(q/d^2)$ ($\approx \frac{1}{4d^2}$ at $q = 2$). Both parallel and sequential mechanisms still require **$q = \Theta(d^2)$** for $\Omega(1)$ excess!

### 6.8 Corrected Single-Channel Full-`CUE` $q = 2$ SDP Table & Two-Channel Baselines

**Proposition 6.7 (Single-Channel Full-`CUE` $\Psi_{W,+} \mapsto \Psi_{W,-}$ & Two-Channel Baselines).**
For single-channel $\Psi_{W,+} \mapsto \Psi_{W,-}$ ($W \sim \mathrm{Haar}(\mathrm{U}(d))$), independent left–right $\mathrm{U}(d)\times\mathrm{U}(d)$ covariance places $F \sim L$, $(B_1, B_2) \sim L^*$ and $R \sim R^*$, $(A_1, A_2) \sim R$. Crucially, swapping fundamental $\leftrightarrow$ dual transposes every diagram matrix on the $R$-wires: **$D_R(\pi) = D_L(\pi)^\top = D_L(\pi^{-1})$** (the opposite algebra $B_{1,2}(d)_L \otimes B_{1,2}(d)_R^{\mathrm{op}}$, differing from $D_L(\pi)$ on the two 3-cycles of $S_3$ at $q = 2$!). Solving the corrected $36$-parameter SDP yields:

| $d$ | $v_1 = \frac{d}{2(d+1)}$ | **Exact `v_2` (`ch_par = ch_seq = st_par = st_seq`)** | Dual Gap (`ch_par` / `st_seq`) | $d(v_2 - v_1)$ | $d(\frac{1}{2} - v_2)$ |
| :---: | :---: | :---: | :---: | :---: | :---: |
| **2** | `0.3333333` | **`0.3994030`** *(Kraus circuit: `0.3994030438`)* | `2.8e-16` / `1.1e-15` | `0.13214` | `0.20119` |
| **3** | `0.3750000` | **`0.4332565`** | `1.1e-15` / `5.6e-16` | `0.17477` | `0.20023` |
| **4** | `0.4000000` | **`0.4478983`** | `2.8e-15` / `4.7e-14` | `0.19159` | `0.20841` |
| **5** | `0.4166667` | **`0.4571370`** | `2.8e-14` / `4.9e-14` | `0.20235` | `0.21432` |
| **6** | `0.4285714` | **`0.4635394`** | `2.0e-11` / `9.9e-07` | `0.20981` | `0.21876` |
| **10**$^*$ | `0.4545455` | **`0.4770701`** *(primal LB)* | `2.0e-02` / `1.5e-02` | `0.22525` | `0.22930` |
| **20**$^*$ | `0.4761905` | **`0.4880393`** *(primal LB)* | `2.0e-02` / `1.7e-02` | `0.23698` | `0.23921` |

*$^*$At $d = 10$ and $d = 20$, values are strictly feasible **primal lower bounds** (loose dual gaps `1.5e-2`–`2.0e-2`). At $d = 2$, an explicit Kraus-by-Kraus quantum circuit ($\dim M = 4$, TP error `2.45e-15`) independently verifies `0.3994030438` pointwise for all $W \in \mathrm{U}(2)$.*

- **Exact scaling & collapse:** All four modes collapse identically (`ch_par = ch_seq = st_par = st_seq < 1/2`), with $M_{\mathrm{swap}} \succeq 0$ ($\lambda_{\min} = 0$ verified for $d = 2, 3, 4, 6$), and the query-2 gain scales as **$v_2 - v_1 \approx \frac{1}{4d}$** (halving the $\frac{1}{2d}$ deficit from $\frac{1}{2}$ down to $\frac{1}{4d}$ — *not* $O(1/d^2)$!).
- **Two-channel $(\Psi_{W,+}, \Psi_{W^\top,+})$ baselines at $(q_A, q_B) = (1, 1)$:** Since $W^\top W^* = I_d$, $B\circ A = A\circ B = \frac{d(d+2)}{(d+1)^2}\Omega + \frac{1}{(d+1)^2}\mathrm{id}_d$. Measuring the Proposition 6.5 witness $U_W = (W^*\otimes W)\mathrm{SWAP}$ gives:
  - Direct $B\circ A$: $\mathbb E_W[\operatorname{Tr}(J(B\circ A) U_W)] = \frac{2}{d(d+1)}$ (`1/3, 1/6, 1/10, 1/15, 1/21` for $d = 2..6$);
  - Parallel 1-port teleportation ($A \otimes B$): exact $\frac{1}{d^2}$ pointwise for all $W \in \mathrm{U}(d)$;
  - Sequential unbalanced 1-port teleportation ($A \to B$): exact $\frac{1}{d}$ pointwise (and $\sqrt{p(N)} \sim \frac{\sqrt{N}}{d}$ for $A^{\otimes N} \to B$).

### 6.9 Exact Dimension-Free `CUE` Second-Moment Operator Inequality

**Theorem 6.8 (Sharp Dimension-Free Second-Moment Bound for Coherent WH Retrieval).**
*Let $d \ge 2$, let $\mathcal H_M$ be **any** finite-dimensional Hilbert space, and let $\mathcal R : \mathcal L(X M) \to \mathcal L(F)$ be **any** CPTP map ($\dim X = \dim F = d$). For $W \in \mathrm{U}(d)$, put $W^{\mathrm{SWAP}} := (I_R \otimes W)\mathrm{SWAP}(I_R \otimes W^\dagger)$ and define the Hermitian operator $H_{\mathcal R}(W) \in \mathcal L(M)$ by*

$$\langle\psi|H_{\mathcal R}(W)|\phi\rangle \;:=\; \operatorname{Tr}_{RF}\!\Big[W^{\mathrm{SWAP}}\,(\mathrm{id}_R \otimes \mathcal R)\big(\Pi_{\Phi^+}_{RX} \otimes |\phi\rangle\langle\psi|_M\big)\Big].$$

*Then $\mathbb E_{W\sim\mathrm{Haar}(\mathrm{U}(d))}[H_{\mathcal R}(W)] = \frac{1}{d} I_M$, and setting $\tilde H_{\mathcal R}(W) := H_{\mathcal R}(W) - \frac{1}{d} I_M$:*

$$\mathbb E_{W\sim\mathrm{Haar}(\mathrm{U}(d))}\!\big[\tilde H_{\mathcal R}(W)^2\big] \;\preceq\; \frac{1}{d^2}\, I_M \qquad \Big(\text{for } \tilde B_{\mathcal R} := -\tfrac{1}{2}\tilde H_{\mathcal R},\;\; \big\|\mathbb E_W[\tilde B_{\mathcal R}(W)^2]\big\|_{\mathrm{op}} \le \frac{1}{4 d^2}\Big), \tag{3}$$

*with **exact equality** attained by $\mathcal R(\rho_X \otimes \sigma_M) = \rho_X\operatorname{Tr}(\sigma_M)$ ($\mathcal R = \mathrm{id}_X$).*

*Proof.* Let $V : XM \to FA$ be a Stinespring isometry of $\mathcal R$ ($V^\dagger V = I_{XM}$), with row-vector blocks **$K_{e; f, r} := \langle f, e|_{FA} V |r\rangle_X \in \mathcal L(M, \mathbb C) = \mathcal H_M^*$**. Put $E_{f' r', f r} := \sum_e K_{e; f', r'}^\dagger K_{e; f, r} \in \mathcal L(M)$, so $E_{f' r', f r}^\dagger = E_{f r, f' r'}$ and trace preservation gives $\sum_{f=1}^d E_{f r', f r} = \delta_{r', r} I_M$. Since $(W^{\mathrm{SWAP}})_{r' f', r f} = W_{f' r} W_{f r'}^*$,

$$H_{\mathcal R}(W) \;=\; \frac{1}{d}\sum_{r, r', f, f' = 1}^d W_{f' r} W_{f r'}^*\, E_{f' r', f r}.$$

The first moment uses $\mathbb E_W[W_{f' r} W_{f r'}^*] = \frac{1}{d}\delta_{f' f}\delta_{r r'}$ to give $\frac{1}{d^2}\sum_{r,f} E_{fr, fr} = \frac{1}{d} I_M$. For the second moment, expand using exact degree-$(2, 2)$ Weingarten weights $\mathrm{Wg}_2(\mathrm{id}) = \frac{1}{d^2-1}$ and $\mathrm{Wg}_2(\mathrm{swap}) = -\frac{1}{d(d^2-1)}$ over $(\alpha, \beta) \in S_2^2$ ($f'_k = f_{\alpha(k)}, r_k = r'_{\beta(k)}$):
- $(\mathrm{id}, \mathrm{id})$: $\frac{1}{d^2 - 1} I_M$;
- $(\mathrm{swap}, \mathrm{swap})$: $\frac{1}{d^2(d^2-1)} Z$, where $Z := \sum_{f_1, f_2, r_1, r_2} E_{f_1 r_1, f_2 r_2}^\dagger E_{f_1 r_1, f_2 r_2}$;
- $(\mathrm{id}, \mathrm{swap})$: $-\frac{1}{d^2(d^2-1)} I_M$;
- $(\mathrm{swap}, \mathrm{id})$: $-\frac{1}{d^3(d^2-1)}\sum_{f_1, f_2} C_{f_1 f_2}^\dagger C_{f_1 f_2}$, where $C_{f_1 f_2} := \sum_{r=1}^d E_{f_1 r, f_2 r}$.

Subtracting $\frac{1}{d^2} I_M$, the scalar terms cancel identically ($\frac{1}{d^2-1} - \frac{1}{d^2} - \frac{1}{d^2(d^2-1)} = 0$), leaving $\mathbb E_W[\tilde H_{\mathcal R}(W)^2] = \frac{Z - d^{-1}\sum_{f_1, f_2} C_{f_1 f_2}^\dagger C_{f_1 f_2}}{d^2(d^2 - 1)}$. For any $|\phi\rangle \in \mathcal H_M$, set $|w_{r_2, f_2}\rangle_A := \langle f_2|_F V(|r_2\rangle_X |\phi\rangle_M)$. Since $E_{f_1 r_1, f_2 r_2}|\phi\rangle = \langle r_1|_X V^\dagger(|f_1\rangle_F \otimes |w_{r_2, f_2}\rangle_A)$ and $\|V^\dagger\|_{\mathrm{op}} \le 1$,

$$\langle\phi|Z|\phi\rangle \;=\; \sum_{f_2, r_2, f_1}\sum_{r_1=1}^d \big\|\langle r_1|_X V^\dagger(|f_1\rangle_F \otimes |w_{r_2, f_2}\rangle_A)\big\|_2^2 \;\le\; \sum_{f_2, r_2, f_1}\|w_{r_2, f_2}\|_2^2 \;=\; d\sum_{r_2=1}^d \|V(|r_2\rangle|\phi\rangle)\|_2^2 \;=\; d^2\|\phi\|_2^2,$$

so $Z \preceq d^2 I_M$. Meanwhile, each $C_{ff}$ is Hermitian with $\sum_{f=1}^d C_{ff} = d I_M$, so $\sum_{f_1, f_2} C_{f_1 f_2}^\dagger C_{f_1 f_2} \succeq \sum_{f=1}^d C_{ff}^2 = d I_M + \sum_{f=1}^d (C_{ff} - I_M)^2 \succeq d I_M$. Combining both yields $\mathbb E_W[\tilde H_{\mathcal R}(W)^2] \preceq \frac{d^2 - 1}{d^2(d^2-1)} I_M = \frac{1}{d^2} I_M$. For $\mathcal R = \mathrm{id}_X$, $E_{f'r', fr} = \delta_{f'r'}\delta_{fr}$ gives $Z = d^2$ and $\sum C^\dagger C = d$, attaining exact equality. $\square$

*(Exact $\mathrm{COE}(d)$ comparison & higher-moment open problem: under exact degree-2 $\mathrm{COE}(d)$ Weingarten, `ctrl-X` yields $d(d+1)\|\mathbb E_S[\tilde H(S)^2]\|_{\mathrm{op}} = \frac{32}{15} \approx 2.1333$ at $d = 2$ [$\|\mathbb E\tilde H^2\| = \frac{16}{45} = 4\mathrm{Var}_{S^2}(n_x^2)$], **$\frac{5}{4} = 1.2500$ at $d = 3$** [since the shift $X$ is non-symmetric at odd $d$; the real reflection $\mathrm{diag}(1, -1, -1)$ attains $\frac{16}{9} \approx 1.7778$ at $d = 3$], and $\frac{72}{35} \approx 2.0571$ at $d = 4$. Proving higher matrix moments $\|\mathbb E_W[\tilde H_{\mathcal R}(W)^{2k}]\|_{\mathrm{op}} \le (C k^\gamma / d^2)^k$ with any $\gamma < 2$ — empirically supported at $\gamma = 1$, with $d^4\|\mathbb E\tilde H^4\|_{\mathrm{op}} \le 3.76$ [`CUE`] and $\le 8.77$ [`COE`] — would lift Theorem 6.4 to fully coherent quantum retrieval via Golden–Thompson and quantum Donsker–Varadhan.)*
