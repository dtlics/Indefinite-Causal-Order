# Deterministic PBT / Unitary dSAR Tightness, Bounded-Depth and Bounded-Alternation Lower Bounds, Universal Single-Switch Estimator, and `SYMPLECTIC-GOLDIN`

> **Status & Disclaimer:** Exploratory analytical research note covering **ASB-19**, **ASB-20**, **ASB-21**, and **ASB-22** (see [`RESULTS.md`](../RESULTS.md)). **Not Lean-checked or externally peer-reviewed; separate from `arXiv:2611.16229` and `proofs/lean/`.** All proofs are complete and self-contained (with explicit notices wherever results invoke Bisio et al., *Phys. Rev. A* 81, 032324 (2010), [`arXiv:0903.0543`](https://arxiv.org/abs/0903.0543), or cross-reference the shared mixed-unitary lemmas proved in [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md)), and incorporate all corrections from internal adversarial review.

---

## Contents

1. [Overview, Conventions, and Hierarchy Summary](#1-overview-conventions-and-hierarchy-summary)
2. [Non-Asymptotic Converses for Unitary dSAR and dPBT, and Offline $B^{q_1}\to A$ Tightness (**ASB-19**)](#2-non-asymptotic-converses-for-unitary-dsar-and-dpbt)
3. [Exact $\Theta(d^2/\sqrt{\varepsilon})$ for $B^{q_B}\to A^\infty$, Depth-1 Parallel, and Adaptive 1-Switch `QC-CC` (**ASB-20**)](#3-exact-theta-d2-sqrt-eps-for-1-switch-and-depth-1)
4. [Log-Free $\Omega(d^{3/2})$ for Fixed 2-Switch, Depth-2 Parallel, and Adaptive 2-Switch `QC-CC` (**ASB-21**)](#4-log-free-omega-d32-for-2-switch-and-depth-2)
5. [Goldin `SAME`/`DIFF` Tightness and the Universal $O(D/\delta^2)$ Single-Switch Estimator & Barrier (**ASB-22**)](#5-goldin-tightness-and-universal-single-switch-estimator)
6. [The `SYMPLECTIC-GOLDIN` Family and $\Omega(D)$ Parallel, Offline-Parallel, and Incoherent Bounds (**ASB-22**)](#6-symplectic-goldin-and-omega-d-bounds)

---

<a id="1-overview-conventions-and-hierarchy-summary"></a>
## 1. Overview, Conventions, and Hierarchy Summary

We use the same `QC-CC` query-complexity model and control convention as [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md): $|W\rangle_{RF} := d^{-1/2}\sum_{a,b=1}^d W_{ba}|a\rangle_R |b\rangle_F$, $|\Phi_d^+\rangle := |I_d\rangle$, $\Pi^{\Phi^+} := |\Phi_d^+\rangle\langle\Phi_d^+|$, $\mathrm{Ad}_U(\rho) := U\rho U^\dagger$, $\Omega(\rho) := \operatorname{Tr}(\rho)\,I_d/d$, $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$, $d_{(k)} := d(d-1)\cdots(d-k+1)$, and control convention $|0\rangle_C \mapsto B \circ A$ ($|VU\rangle$), $|1\rangle_C \mapsto A \circ B$ ($|UV\rangle$). Normalized Choi states are denoted $J(\Lambda) := (\mathrm{id}_R \otimes \Lambda)(\Pi^{\Phi^+})$.

**Fidelity conventions (explicit throughout):**
- In [§2](#2-non-asymptotic-converses-for-unitary-dsar-and-dpbt)–[§4](#4-log-free-omega-d32-for-2-switch-and-depth-2), $F(\rho, \sigma) := \|\sqrt{\rho}\sqrt{\sigma}\|_1^2$ denotes **squared** Uhlmann fidelity, and $F_e(\mathcal{E}, \mathrm{Ad}_V) := \langle V | J(\mathcal{E}) | V \rangle$ denotes squared entanglement fidelity (matching Christandl et al. [`arXiv:1809.10751`](https://arxiv.org/abs/1809.10751), Yang–Renner–Chiribella [`arXiv:2007.10363`](https://arxiv.org/abs/2007.10363), and Yoshida et al. [`arXiv:2408.11902`](https://arxiv.org/abs/2408.11902)).
- Whenever **root** Uhlmann fidelity is used in [§6](#6-symplectic-goldin-and-omega-d-bounds), it is written explicitly as $F_{\mathrm{root}}(\rho, \sigma) := \|\sqrt{\rho}\sqrt{\sigma}\|_1 = \sqrt{F(\rho, \sigma)}$.

### Query-Complexity Hierarchy for Approximate Simulation of $\mathcal{S}_d[A, B]$

Here $\varepsilon \in [0, \frac{1}{2})$, $\delta := \frac{1}{2} - \varepsilon$, and $\delta' := \frac{1}{4} - \varepsilon$.

| ID | Simulator Architecture / Task | Lower Bound | Upper Bound | Gap | Section |
| --- | --- | --- | --- | --- | --- |
| **ASB-19** | Optimal $N$-port dPBT / $(N-1)\!\to\!1$ unitary dSAR | $F_d^*(N) \le \min(1, N/d^2)$; $1 - F_d^*(N) \ge \frac{1}{6e^3}\big(\frac{d^2-1}{N+d^2-2}\big)^2$ and $\ge \min(\frac{1}{2}, \frac{1.2\times 10^{-4} d^4}{N^2})$ | $1 - F_d^*(N) = O(d^4/N^2)$ | **Closed** ($\Theta$) | [§2](#2-non-asymptotic-converses-for-unitary-dsar-and-dpbt) |
| **ASB-19** | Offline single-slot $B^{q_1} \to A$ ($q_A = 1$, $q_2 = 0$) | $q_1 \ge d^2(1 - \frac{d+1}{d}\varepsilon) - 1$; $q_1 \ge 0.009\,d^2/\sqrt{\varepsilon}$ ($\varepsilon \le 1/3$) | $O(d^2/\sqrt{\varepsilon})$ ([`02`](02-optimized-pbt-upper-bound.md)) | **Closed** ($\Theta$) | [§2.3](#theorem-2-4) |
| **ASB-20** | Fixed 1-switch $B^{q_B} \to A^{q_A}$ (even $q_A = \infty$) | $q_B \ge d^2(1-\varepsilon)-1$; $q_B \ge 0.0111\,d^2/\sqrt{\varepsilon}$ ($\varepsilon \le 1/2$) | $O(d^2/\sqrt{\varepsilon})$ | **Closed** ($\Theta$) | [§3.2](#theorem-3-2) |
| **ASB-20** | Depth-1 parallel $A^{\otimes q_A} \otimes B^{\otimes q_B}$ | $\min(q_A, q_B) \ge \max\{d^2(1-\varepsilon)-1,\; 0.0111\,d^2/\sqrt{\varepsilon}\}$ ($\varepsilon \le 1/2$) | $O(d^2/\sqrt{\varepsilon})$ | **Closed** ($\Theta$) | [§3.2](#theorem-3-2) |
| **ASB-20** | Adaptive 1-switch `QC-CC` ($L \le 1$) | $\max(q_A, q_B) \ge \max\{d^2(1-2\varepsilon)-1,\; 0.0077\,d^2/\sqrt{\varepsilon}\}$ ($\varepsilon \le 1/4$) | $O(d^2/\sqrt{\varepsilon})$ | **Closed** ($\Theta$) | [§3.4](#theorem-3-4) |
| **ASB-21** | Fixed 2-switch $B^{q_1} \to A^{q_A} \to B^{q_2}$ ($q_2 \le d$) | $q_1 + q_2 + \delta^2 q_A \ge \frac{c_*}{2}\delta^4 d^2$ (log-free) | $O(d^2/\sqrt{\varepsilon})$ | $1/\sqrt{\varepsilon}$ | [§4.2](#theorem-4-2) |
| **ASB-21** | Fixed 2-switch / Depth-2 parallel (arbitrary $q_2$) | $q_{\mathrm{tot}} = \Omega(\min\{\delta^4 d^2,\; \delta^2 d^{3/2}\})$ (log-free) | $O(d^2/\sqrt{\varepsilon})$ | $d^{1/2}/\sqrt{\varepsilon}$ | [§4.2–4.3](#theorem-4-2) |
| **ASB-21** | Adaptive 2-switch `QC-CC` ($L \le 2$, $\varepsilon < 1/4$) | $q_A + q_B = \Omega(\min\{\delta'^4 d^2,\; \delta'^2 d^{3/2}\})$ (log-free) | $O(d^2/\sqrt{\varepsilon})$ | $d^{1/2}/\sqrt{\varepsilon}$ | [§4.3](#corollary-4-4) |
| **ASB-22** | Single-switch observable $\operatorname{Tr}(O\mathcal{S}_D[\Phi_1,\Phi_2](\rho))$ | $\Omega((1-2\varepsilon)D)$ parallel on `SYMPLECTIC-GOLDIN` | **$O(D/\delta^2)$ depth-1 parallel** ($O(D\log\frac{1}{\varepsilon})$ at $\delta = 1$) | **Closed** in $D$ ($\Theta(D)$) | [§5](#5-goldin-tightness-and-universal-single-switch-estimator)–[§6](#6-symplectic-goldin-and-omega-d-bounds) |
| **ASB-22** | Goldin `SAME`/`DIFF` ($d_{\mathrm{blk}} = 2$, $D = 2L + 1$) | $\Omega((1-2\varepsilon)\sqrt{D})$ ([`01`](01-sqrt-d-lower-bound.md)) | **$O(\sqrt{D\log(1/\delta)} + \log(1/\delta))$ parallel** | **Closed** ($\Theta(\sqrt{D})$) | [§5.1](#proposition-5-1) |

---

<a id="2-non-asymptotic-converses-for-unitary-dsar-and-dpbt"></a>
## 2. Non-Asymptotic Converses for Unitary dSAR and dPBT, and Offline $B^{q_1}\to A$ Tightness (**ASB-19**)

Let $F_{\mathrm{dSAR}}(n)$ denote the maximum average entanglement fidelity
$$
F_{\mathrm{dSAR}}(n) \;:=\; \sup_{\mathcal{P}} \int_{SU(d)} dV\, \big\langle V \,\big|\, (\mathrm{id}_R \otimes \mathcal{P}_V)(\Pi^{\Phi^+}_{RX}) \,\big|\, V \big\rangle
$$
over all deterministic adaptive (sequential) quantum combs $\mathcal{P}$ that make $n$ forward queries to an unknown $V \in SU(d)$ during an offline storing phase (leaving an untouched input $X$, recording any classical feed-forward in memory $M$) and then execute a $V$-independent CPTP retrieving channel $\mathcal{R} : X M \to F$.

**Self-contained adaptive-to-parallel reduction ($SU(d) \times SU(d)$ twirl).** Let $C \succeq 0$ be the Choi matrix on $I^n O^n X F$ of any deterministic $n \to 1$ unitary storing-then-retrieving comb (even allowing indefinite causal order during storage): causality gives $\operatorname{Tr}_F C = T \otimes I_X$ for some $T \succeq 0$ on $I^n O^n$ satisfying $\operatorname{Tr}\!\big[T\,(|V^*\rangle\rangle\langle\langle V^*|)^{\otimes n}\big] = 1$ for all $V \in SU(d)$ (where $|W\rangle\rangle := \sqrt{d}\,|W\rangle$). Define the twirled Choi operator
$$
C' \;:=\; \int_{SU(d)} dU \int_{SU(d)} dW\, \big(U_{I^n}^{\otimes n} \otimes W_{O^n}^{*\otimes n} \otimes U_X^* \otimes W_F\big)\, C\, \big(U_{I^n}^{\otimes n} \otimes W_{O^n}^{*\otimes n} \otimes U_X^* \otimes W_F\big)^\dagger \;\succeq\; 0.
$$
By bi-invariance of Haar measure, $C'$ achieves the exact same average entanglement fidelity as $C$, satisfies $\operatorname{Tr}_F C' = T' \otimes I_X$ with $[T', I_{I^n} \otimes W_{O^n}^{*\otimes n}] = 0$ for all $W \in SU(d)$, and obeys $\langle\langle I|^{\otimes n} T' |I\rangle\rangle^{\otimes n} = 1$. Hence $|\psi_0\rangle := (T'^{1/2})^* |I\rangle\rangle^{\otimes n}$ is a normalized pure **parallel** probe state (since $T'^{1/2}$ commutes with $I_{I^n} \otimes V^{*\otimes n}$), and $M := (T'^{-1/2} \otimes I_{XF}) C' (T'^{-1/2} \otimes I_{XF}) + (I - \Pi_{\mathrm{supp}(T')}) \otimes I_X \otimes \frac{I_F}{d}$ (with $T'^{-1/2}$ the Moore–Penrose pseudoinverse) is the Choi matrix of a valid CPTP retrieving channel acting on $(I_{I^n} \otimes V^{\otimes n})|\psi_0\rangle$ with identical average entanglement fidelity.

By Bisio–Chiribella–D'Ariano–Facchini–Perinotti (*Phys. Rev. A* 81, 032324 (2010), [`arXiv:0903.0543`](https://arxiv.org/abs/0903.0543), Sec. III / Thms. 1–2), optimal parallel $n \to 1$ unitary dSAR is further achieved by measure-and-operate retrieval ($F_{\mathrm{dSAR}}(n) = F_{\mathrm{est, par}}^*(n)$). By Yang–Renner–Chiribella ([`arXiv:2007.10363`](https://arxiv.org/abs/2007.10363), Appendix B, **Eqs. (B5)–(B14)**), for every $d \ge 2$ and $n \ge 0$ (and trivially for $d = 1$),
$$
F_{\mathrm{dSAR}}(n) \;=\; F_{\mathrm{est, par}}^*(n) \;=\; \frac{1}{d^2} \max_{\substack{q_\lambda \ge 0 \\ \sum_{\lambda \vdash_d n} q_\lambda = 1}} \sum_{\mu \vdash_d n + 1} \left(\sum_{\lambda = \mu - \square} \sqrt{q_\lambda}\right)^2.
\tag{2.1}
$$
**Two-line equivalence $F_d^*(n + 1) = F_{\mathrm{est, par}}^*(n)$.** Let $F_d^*(N)$ denote the optimal entanglement fidelity of $N$-port deterministic port-based teleportation (dPBT) in dimension $d$ (Yoshida et al. [`arXiv:2408.11902`](https://arxiv.org/abs/2408.11902)). Let $A_{n, n+1}^{(d)}$ be the $0$–$1$ bipartite adjacency matrix between Young diagrams $\alpha \vdash_d n$ and $\mu \vdash_d n + 1$ ($\mu = \alpha + \square$). In Christandl et al. ([`arXiv:1809.10751`](https://arxiv.org/abs/1809.10751), Eq. (3.8), following Mozrzymas et al. 2018), setting $w_\mu := \sqrt{c_\mu d_\mu m_{d, \mu} / d^{n+1}}$ ($\|w\|_2 = 1, w \ge 0$) gives
$$
F_d^*(n + 1) \;=\; \frac{1}{d^2}\max_{\|w\|_2 = 1,\, w \ge 0}\sum_{\alpha \vdash_d n}\left(\sum_{\mu = \alpha + \square} w_\mu\right)^2 \;=\; \frac{1}{d^2}\big\|A_{n, n+1}^{(d)}\big\|_\infty^2,
$$
whereas (2.1) (YRC Eq. (B14)) reads $F_{\mathrm{est, par}}^*(n) = \frac{1}{d^2}\max_{\|v\|_2 = 1,\, v \ge 0}\|(A_{n, n+1}^{(d)})^T v\|_2^2 = \frac{1}{d^2}\|A_{n, n+1}^{(d)}\|_\infty^2$, because entrywise nonnegativity of $A$ guarantees $\|Au\|_2 \le \|A|u|\|_2$ (so operator norms are attained at nonnegative unit vectors). Thus $F_d^*(n + 1) = F_{\mathrm{est, par}}^*(n) = F_{\mathrm{dSAR}}(n)$ for all $d \ge 1, n \ge 0$.

Furthermore, by Schur–Weyl duality and the Cauchy identity for $\operatorname{Sym}^n(\mathbb{C}^d \otimes \mathbb{C}^d) \cong \bigoplus_{\lambda \vdash_d n} V_\lambda^d \otimes V_\lambda^d$ (cf. [`arXiv:1809.04552`](https://arxiv.org/abs/1809.04552), p. 5; [`arXiv:2007.10363`](https://arxiv.org/abs/2007.10363), Eq. (A22)), the optimal storing state $|\psi_V\rangle$ lies in $\mathcal{H}_P := \bigoplus_{\lambda \vdash_d n} V_\lambda^d \otimes (V_\lambda^d)^*$, of dimension
$$
d_P(n) \;:=\; \sum_{\lambda \vdash_d n} (\dim V_\lambda^d)^2 \;=\; \binom{n + d^2 - 1}{d^2 - 1}.
\tag{2.2}
$$

**Remark (Subnormalized adaptive combs via 1-bit $|\mathrm{ok}\rangle/|\mathrm{abort}\rangle$ completion).** Suppose $\mathcal{P}_V$ is a *trace-non-increasing* adaptive $n \to 1$ unitary SAR comb (built from trace-non-increasing CP maps $\mathcal{M}_k$ between oracle queries and during retrieval). Attach an orthogonal 1-bit memory flag $\{|\mathrm{ok}\rangle, |\mathrm{abort}\rangle\}$ initialized to $|\mathrm{ok}\rangle$: complete each step $\mathcal{M}_k$ on $|\mathrm{ok}\rangle$ to a CPTP map by routing its trace defect $\operatorname{Tr}[\sigma - \mathcal{M}_k(\sigma)]\,|0\rangle\langle 0| \otimes |\mathrm{abort}\rangle\langle\mathrm{abort}|$; on $|\mathrm{abort}\rangle$, feed dummy $|0\rangle$ to all remaining oracle calls (discarding outputs) and output $I_F/d$ during retrieval. Every step is strictly CPTP and causal, and on $\Pi^{\Phi^+}_{RX}$ the completed deterministic comb $\tilde{\mathcal{P}}_V$ satisfies $J(\tilde{\mathcal{P}}_V) = J(\mathcal{P}_V) + \tau_R^{\mathrm{abort}}(V) \otimes \frac{I_F}{d} \succeq J(\mathcal{P}_V)$ (where $\tau_R^{\mathrm{abort}}(V) \succeq 0$ need not be proportional to $I_R$ if aborting during retrieval depends on $X$). Thus $\mathbb{E}_V \langle V | J(\mathcal{P}_V) | V \rangle \le \mathbb{E}_V \langle V | J(\tilde{\mathcal{P}}_V) | V \rangle \le F_{\mathrm{dSAR}}(n)$ holds for all subnormalized adaptive combs.

---

<a id="lemma-2-1"></a>
### 2.1 Lemma 2.1 (Linear Young-Lattice Bound)

**Lemma 2.1.** *For every integer $d \ge 1$ and $n \ge 0$,*
$$
F_{\mathrm{dSAR}}(n) \;=\; F_d^*(n + 1) \;\le\; \min\!\left(1,\; \frac{n + 1}{d^2}\right),
$$
*with equality whenever $n + 1 \le d$ (the equality $F_d^*(N) = N/d^2$ for $N \le d$ was established in Yoshida et al. [`arXiv:2408.11902`](https://arxiv.org/abs/2408.11902)).*

*Proof.* Let $\mathcal{P}_k$ denote the set of all integer partitions of $k$ (unrestricted row count), and let $U_k : \mathbb{C}[\mathcal{P}_k] \to \mathbb{C}[\mathcal{P}_{k+1}]$ be the Young-lattice up-operator $U_k|\lambda\rangle := \sum_{\mu = \lambda + \square}|\mu\rangle$, with adjoint (down-operator) $D_{k+1} := U_k^\dagger$. Stanley's differential-poset commutation relation reads
$$
D_{k+1} U_k - U_{k-1} D_k \;=\; I_{\mathcal{P}_k} \qquad (k \ge 0,\quad U_{-1} D_0 := 0).
$$
Indeed, for $\alpha \ne \beta \in \mathcal{P}_k$, both $(D_{k+1} U_k)_{\alpha\beta}$ and $(U_{k-1} D_k)_{\alpha\beta}$ equal $1$ if $\alpha, \beta$ differ by moving a single box (via the unique Young diagrams $\alpha \cup \beta \in \mathcal{P}_{k+1}$ and $\alpha \cap \beta \in \mathcal{P}_{k-1}$) and $0$ otherwise; for $\alpha = \beta$, if $\alpha$ has $s$ distinct positive row lengths, it has $s$ removable inner corners and $s + 1$ addable outer corners, giving difference $1$.

Since $U_{k-1} D_k \succeq 0$ and $D_k U_{k-1} \succeq 0$ share the same nonzero eigenvalues,
$$
\|U_k\|_\infty^2 \;=\; \|D_{k+1} U_k\|_\infty \;=\; \|U_{k-1} D_k + I\|_\infty \;=\; \|U_{k-1} D_k\|_\infty + 1 \;=\; \|U_{k-1}\|_\infty^2 + 1.
$$
Since $\|U_0\|_\infty^2 = 1$, induction gives $\|U_n\|_\infty^2 = n + 1$. Letting $P_{\le d}^{(k)}$ denote the orthogonal projection on $\mathbb{C}[\mathcal{P}_k]$ onto partitions with at most $d$ rows, (2.1) yields
$$
F_{\mathrm{dSAR}}(n) \;=\; \frac{1}{d^2}\big\|P_{\le d}^{(n+1)} U_n P_{\le d}^{(n)}\big\|_\infty^2 \;\le\; \frac{1}{d^2}\|U_n\|_\infty^2 \;=\; \frac{n + 1}{d^2}
$$
(and trivially $F_{\mathrm{dSAR}}(n) \le 1$). When $n + 1 \le d$, $P_{\le d}^{(n)} = I$ and $P_{\le d}^{(n+1)} = I$, giving exact equality. $\square$

*(Comparison: This quadratically sharpens Christandl et al. [`arXiv:1809.10751`](https://arxiv.org/abs/1809.10751), Corollary 7.4's bound $F_d^*(N) \le \sqrt{N}/d$, which holds for all $N, d$, to $F_d^*(N) \le \min(1, N/d^2)$ for all $N, d$.)*

---

<a id="lemma-2-2"></a>
### 2.2 Lemma 2.2 and Proposition 2.3 (Non-Asymptotic Small-Error Converses)

**Lemma 2.2 (Non-Asymptotic Joint $(d, n)$ Unitary dSAR / dPBT Converse).** *For every integer $d \ge 2$ and $n \ge 0$, write $\eta := 1 - F_{\mathrm{dSAR}}(n) = 1 - F_d^*(n + 1) \in (0, 1]$. Then:*
1. $$n + d^2 - 1 \;\ge\; \frac{d^2 - 1}{\sqrt{6}\, e^{3/2}\,\sqrt{\eta}} \;>\; \frac{0.091\,(d^2 - 1)}{\sqrt{\eta}},$$
   *equivalently, for all $d \ge 2$ and $N := n + 1 \ge 1$,*
   $$1 - F_d^*(N) \;\ge\; \frac{1}{6 e^3}\!\left(\frac{d^2 - 1}{N + d^2 - 2}\right)^2 \;>\; \frac{1}{121}\!\left(\frac{d^2 - 1}{N + d^2 - 2}\right)^2.$$
2. *Whenever $\eta \in (0, \frac{1}{2}]$,*
   $$n \;\ge\; \frac{\sqrt{0.002}}{4}\,\frac{d^2}{\sqrt{\eta}} \;>\; 0.0111\,\frac{d^2}{\sqrt{\eta}}.$$
   *Equivalently, for **all** $d \ge 2$ and **all** $N \ge 1$,*
   $$1 - F_d^*(N) \;\ge\; \min\!\left(\frac{1}{2},\; \frac{1.2 \times 10^{-4}\, d^4}{N^2}\right).$$

*(Note on the $\min(\frac{1}{2}, \cdot)$ guard: omitting it would be false when $N < \sqrt{2.4\times 10^{-4}}\,d^2 \approx 0.01549\,d^2$, e.g. at $d = 10, N = 1$ where $1 - F_{10}^*(1) = 0.99 < 1.20$. Part (1) gives a smooth unguarded lower bound for all $(d, N)$.)*

*Proof.* Set $D := d^2 - 1 \ge 3$ and $k := D/2 \ge 3/2$.

**Step 1 (Haar measure of projective Frobenius balls in $SU(d)$).** Equip $U(d)$ and $SU(d)$ with the bi-invariant Riemannian metric induced by $\langle X, Y\rangle_{\mathrm{HS}} := \operatorname{Tr}(X^\dagger Y)$. For each $m \in \{1, \dots, d\}$, the Riemannian submersion $U(m) \to U(m)/U(m - 1) \cong S^{2m - 1}$ maps the $2(m - 1)$ real off-diagonal directions of $iH \in \mathfrak{u}(m)$ with stretch factor $\sqrt{2}$ (since $\operatorname{Tr}(H^2) = \sum_j H_{jj}^2 + 2\sum_{j<l}|H_{jl}|^2$) and the diagonal direction $H_{11}$ isometrically, giving
$$
\operatorname{Vol}_{\mathrm{HS}}(U(d)) \;=\; \prod_{m=1}^d 2^{m - 1}\operatorname{Vol}(S^{2m - 1}) \;=\; \prod_{m=1}^d \frac{(2\pi)^m}{(m - 1)!} \;=\; \frac{(2\pi)^{d(d+1)/2}}{\prod_{m=1}^{d-1} m!}.
$$
Since $U(d) \cong (S^1 \times SU(d))/\mathbb{Z}_d$ and $\{e^{i\theta} I_d : \theta \in [0, 2\pi)\}$ has Hilbert–Schmidt length $2\pi\sqrt{d}$,
$$
\operatorname{Vol}_{\mathrm{HS}}(SU(d)) \;=\; \frac{d}{2\pi\sqrt{d}}\operatorname{Vol}_{\mathrm{HS}}(U(d)) \;=\; \frac{\sqrt{d}\,(2\pi)^{(d-1)(d+2)/2}}{\prod_{m=1}^{d-1} m!}.
$$
Suppose $W \in SU(d)$ satisfies $d_{\mathrm{HS}}(W, I) := \min_{\theta \in [-\pi, \pi)} \|W - e^{i\theta} I\|_F \le r$, attained at $\theta_*$. Write the eigenvalues of $W' := e^{-i\theta_*} W \in U(d)$ as $e^{i\phi_1}, \dots, e^{i\phi_d}$ with $\phi_j \in [-\pi, \pi]$. Since $|e^{i\phi} - 1| = 2|\sin(\phi/2)| \ge \frac{2}{\pi}|\phi|$, $\sum_{j=1}^d \phi_j^2 \le \frac{\pi^2}{4}\|W' - I\|_F^2 \le \frac{\pi^2}{4} r^2$. From $\det W = 1$, $e^{i d\theta_*} = e^{-i\sum_j \phi_j}$, so $\theta_* = \frac{2\pi m}{d} - \bar\phi$ for some $m \in \{0, \dots, d - 1\}$, where $\bar\phi := \frac{1}{d}\sum_j \phi_j$. Thus $e^{-2\pi i m/d} W = \exp(iH)$ with $H \in \mathfrak{su}(d)$ having eigenvalues $\lambda_j = \phi_j - \bar\phi$ ($\sum_j \lambda_j = 0$) and
$$
\|H\|_F^2 \;=\; \sum_{j=1}^d (\phi_j - \bar\phi)^2 \;=\; \sum_{j=1}^d \phi_j^2 - d\bar\phi^2 \;\le\; \frac{\pi^2}{4} r^2.
$$
With respect to the Hilbert–Schmidt metric, $d\exp_H(X) e^{-iH} = i\int_0^1 e^{isH} X e^{-isH}\,ds$ has exact real Jacobian determinant
$$
|\det(d\exp_H)| \;=\; \prod_{1 \le j < l \le d} \left|\frac{\sin((\lambda_j - \lambda_l)/2)}{(\lambda_j - \lambda_l)/2}\right|^2 \;\le\; 1
$$
everywhere on $\mathfrak{su}(d)$. Summing over the $d$ center cosets $e^{2\pi i m/d}$ gives, for every $r > 0$,
$$
\mu_{SU(d)}\!\big(\{W : d_{\mathrm{HS}}(W, I) \le r\}\big)
\;\le\; \frac{d\,\operatorname{Vol}(B^D_{\pi r/2})}{\operatorname{Vol}_{\mathrm{HS}}(SU(d))}
\;=\; \frac{d\,\pi^k}{\Gamma(k + 1)\,\operatorname{Vol}_{\mathrm{HS}}(SU(d))}\left(\frac{\pi r}{2}\right)^D.
$$
Note that $m! \le e\sqrt{m}(m/e)^m$ holds for all integers $m \ge 1$: for $m = 1$ with equality ($1! = 1 = e\cdot 1 \cdot e^{-1}$), and for $m \ge 2$ (as well as $\Gamma(k+1) \le e\sqrt{k}(k/e)^k$ for all real $k \ge 3/2$) by Robbins' bound $\sqrt{2\pi}\,e^{1/(12x)} < e$ ($x \ge 3/2$). Comparing sums with integrals:
$$
\sum_{m=1}^{d-1}\ln(m!) \;\le\; (d - 1) + \frac{1}{2}(d\ln d - d + 1) + \left(\frac{d^2}{2}\ln d - \frac{d^2}{4} + \frac{1}{4}\right) - \frac{d(d - 1)}{2}
\;=\; \frac{d^2}{2}\ln d + \frac{d}{2}\ln d - \frac{3}{4}d^2 + d - \frac{1}{4}.
$$
Using $\Gamma(k + 1) \ge \sqrt{2\pi k}(k/e)^k = \sqrt{\pi D}(D/(2e))^{D/2}$ yields $\mu_{SU(d)}(\{d_{\mathrm{HS}}(W, I) \le r\}) \le (C_S(d)\, r / \sqrt{d})^D$ where
$$
D\ln\!\left(\frac{C_S(d)}{\pi/(2 e^{1/4})}\right)
\;\le\; \frac{D}{2}\ln\!\left(\frac{d^2}{D}\right) + \frac{d}{2}\ln d + \ln d - \frac{1}{2}\ln(\pi D) + \Big(1 - \tfrac{1}{2}\ln(2\pi)\Big)(d - 1).
$$
Since $\frac{D}{2}\ln(1 + D^{-1}) \le \frac{1}{2}$, $\ln d - \frac{1}{2}\ln(\pi D) \le \frac{1}{2}\ln\frac{4}{3\pi} < -0.42$, and $1 - \frac{1}{2}\ln(2\pi) < 0.082$, the RHS is $< \frac{1}{2}d\ln d + 0.1 d + 0.1 \le 0.34\, D$ for all $d \ge 2$ (directly $0.993 < 1.02$ at $d = 2$; for $d \ge 3$, $\ln d \le d/e$ gives $(\frac{1}{2e} + \frac{0.1}{3} + \frac{0.1}{9})d^2 < 0.23\,d^2 < 0.34\cdot\frac{8}{9}d^2 \le 0.34\,D$). Hence $C_S(d) \le \frac{\pi}{2 e^{1/4}} e^{0.34} < 1.719 < \sqrt{3}$ for all $d \ge 2$.

**Step 2 (Donsker–Varadhan + Holevo).** Set $X(W) := 1 - \frac{|\operatorname{Tr} W|^2}{d^2} \in [0, 1]$. Since $d_{\mathrm{HS}}(W, I)^2 = 2d - 2|\operatorname{Tr} W| = \frac{2d\, X(W)}{1 + |\operatorname{Tr} W|/d} \le 2d\, X(W)$, Step 1 gives $\Pr[X \le t] \le (2 C_S^2 t)^k \le (6t)^k$ for all $t \ge 0$. Integrating by parts for $\lambda > 0$:
$$
Z(\lambda) \;:=\; \mathbb{E}_W[e^{-\lambda X}] \;=\; e^{-\lambda} + \int_0^1 \lambda e^{-\lambda t}\Pr[X \le t]\,dt \;\le\; e^{-\lambda} + \left(\frac{6}{\lambda}\right)^k \Gamma(k + 1).
$$
Put $\lambda := k/\eta$. From $xe^{-x} \le e^{-1}$ we get $e^{-1/\eta} \le \eta/e < 6\eta/e$, and $\Gamma(k+1) \le e\sqrt{k}(k/e)^k$ ($k \ge 3/2$) gives $Z(k/\eta) \le (e\sqrt{k} + 1)(6\eta/e)^k$.

By Bisio et al. (2010), an optimal $n \to 1$ unitary dSAR protocol measures a state $|\psi_V\rangle \in \mathcal{H}_P$ (dimension $d_P(n) = \binom{n + D}{D}$ by (2.2)) to output $\hat{V} \in SU(d)$ with $\mathbb{E}[X(V^\dagger \hat{V})] = \eta$. By left-translation invariance and convexity of KL divergence, the twirled density $p(\hat{V} | V) = f(V^\dagger \hat{V})$ preserves $\eta$ and satisfies (Holevo's theorem, in nats)
$$
D_{\mathrm{KL}}(f\,d\mu \| d\mu) \;\le\; I(V : \hat{V}) \;\le\; S\!\big(\mathbb{E}_V |\psi_V\rangle\langle\psi_V|\big) \;\le\; \ln\binom{n + D}{D} \;\le\; D\ln\!\left(\frac{e(n + D)}{D}\right).
$$
By the Donsker–Varadhan variational inequality at $\lambda = k/\eta$,
$$
D_{\mathrm{KL}}(f\,d\mu \| d\mu) \;\ge\; -\lambda\eta - \ln Z(\lambda) \;\ge\; \frac{D}{2}\ln\!\left(\frac{1}{6\eta}\right) - \ln(e\sqrt{k} + 1).
$$
For $k \ge 3/2$, $e^k > e\sqrt{k} + 1$ (at $k = 3/2$: $4.481 > 4.329$, and $\frac{d}{dk}(e^k - e\sqrt{k} - 1) = e^k - \frac{e}{2\sqrt{k}} > 0$), so $\ln(e\sqrt{k} + 1) < k = D/2$. Dividing by $D$ gives
$$
\ln\!\left(\frac{e(n + D)}{D}\right) \;\ge\; \frac{1}{2}\ln\!\left(\frac{1}{6\eta}\right) - \frac{1}{2}
\;\implies\;
n + D \;\ge\; \frac{D}{\sqrt{6}\,e^{3/2}\,\sqrt{\eta}} \;>\; \frac{0.091\, D}{\sqrt{\eta}},
$$
using $\frac{1}{\sqrt{6}\,e^{3/2}} \approx 0.09109 > 0.091$ and $6 e^3 \approx 120.513 < 121$. This proves **(1)**.

For **(2)**, assume $\eta \in (0, \frac{1}{2}]$.
- If $\eta \le 0.002$, then $\frac{0.091}{\sqrt{\eta}} > 2.034 > 2$, so $n \ge \frac{0.0455\, D}{\sqrt{\eta}} \ge \frac{0.0341\, d^2}{\sqrt{\eta}} > \frac{\sqrt{0.002}}{4}\frac{d^2}{\sqrt{\eta}}$ (since $D \ge \frac{3}{4} d^2$).
- If $\eta \in (0.002, \frac{1}{2}]$, Lemma 2.1 gives $n \ge d^2(1 - \eta) - 1 \ge \frac{d^2}{2} - 1 \ge \frac{d^2}{4}$ (for all $d \ge 2$), so $n \ge \frac{\sqrt{0.002}}{4}\frac{d^2}{\sqrt{\eta}} \approx 0.0111803\,\frac{d^2}{\sqrt{\eta}} > 0.0111\,\frac{d^2}{\sqrt{\eta}}$.

For the $N = n + 1 \ge 1$ form: if $\eta = 1 - F_d^*(N) > \frac{1}{2}$, the bound holds automatically; if $\eta \le \frac{1}{2}$, then $N > n \ge 0.0111\,d^2/\sqrt{\eta}$, so $\eta \ge 0.0111^2 d^4 / N^2 > 1.2 \times 10^{-4}\,d^4/N^2$. $\square$

*(Bonus remark on large $\eta$: By Rains' moment inequality $\mathbb{E}_{W \in U(d)}[|\operatorname{Tr} W|^{2m}] = \sum_{\mu \vdash_d m} (f^\mu)^2 \le m!$, Donsker–Varadhan at $\lambda = (1 - \frac{1}{d^2 F})d^2$ yields $D_{\mathrm{KL}}(f \| d\mu) \ge d^2 F - 1 - \ln(d^2 F)$ for $F \ge d^{-2}$, giving $n = \Omega(F d^2/\log(1/F))$; Lemma 2.1 sharpens this by removing $\log(1/F)$.)*

<a id="proposition-2-3"></a>
**Proposition 2.3 (Alternative $U(d)$ Fubini Phase-Quotient Converse & Asymptotic Constant).** *For all $d \ge 2$ and $N = n + 1 \ge 1$,*
$$
1 - F_d^*(N) \;\ge\; \frac{1}{154}\!\left(\frac{d^2 - 1}{N + d^2 - 2}\right)^2,
$$
*which follows immediately from Lemma 2.2(1) (since $\frac{1}{6 e^3} > \frac{1}{121} > \frac{1}{154}$). Moreover, performing the phase quotient directly on $U(d)$ via Fubini's theorem (thickening $\phi_0 = \arg\operatorname{Tr}(g)$ by $|e^{i\phi} - e^{i\phi_0}| \le \frac{\sqrt{2}}{d^2-1} r$ to map $\delta(g) \le r$ into the $U(d)$ Frobenius ball of radius $(\sqrt{2} + \frac{\sqrt{2}}{d^2-1})\sqrt{d}\frac{\pi r}{2}$ and bounding $\sum_{k=1}^{d-1}\ln(k!) = \sum_{j=1}^{d-1}(d-j)\ln j \le \int_1^d (d-x)\ln x\,dx = \frac{d^2}{2}\ln d - \frac{3}{4}d^2 + d - \frac{1}{4}$ by concavity) improves the large-$d$ asymptotic prefactor to $\frac{2}{\pi^2 e^{3/2}} \approx 0.0452$ (compare the continuum Faber–Krahn lower bound $\frac{\lambda_1(\mathrm{OS}_{d-1})}{d N^2} \ge \frac{\pi}{2 e^3}\frac{d^4}{N^2} \approx 0.0782\frac{d^4}{N^2}$ from $\operatorname{vol}(\mathrm{OS}_{d-1}) = \frac{1}{\sqrt{d}((d-1)!)^2}$).*

*(Combined with the upper bound in [`02-optimized-pbt-upper-bound.md`](02-optimized-pbt-upper-bound.md), this establishes the uniform joint scaling $1 - F_d^*(N) = \Theta\!\big(\min(1, d^4/N^2)\big)$ across all $d \ge 2$ and $N \ge 1$.)*

---

<a id="theorem-2-4"></a>
### 2.3 Theorem 2.4 (Tight Offline Asymmetric $B^{q_1} \to A$ Lower Bound)

**Theorem 2.4 (Offline $B^{q_1} \to A$; ASB-19).** *Let $Q \in \mathrm{QC\text{-}CC}$ be any adaptive circuit making at most $q_1$ calls to $B$ followed by at most $q_A = 1$ call to $A$ ($q_2 = 0$ calls to $B$ after $A$), satisfying $\frac{1}{2}\|Q[A, B] - \mathcal{S}_d[A, B]\|_\diamond \le \varepsilon$ (in fact, requiring only control input $|0\rangle_C$, unitary $B = \mathrm{Ad}_V$, and pure-state replacement channels $A_\xi(\sigma) = \operatorname{Tr}(\sigma)|\xi\rangle\langle\xi|$). Then (using Bisio et al. 2010 via Lemmas 2.1–2.2):*
1. *For every $d \ge 2$ and every $0 \le \varepsilon < \frac{d - 1}{d}$,*
   $$q_1 \;\ge\; d^2\!\left(1 - \frac{d + 1}{d}\varepsilon\right) - 1.$$
2. *For every $d \ge 2$ and every $0 < \varepsilon \le \frac{1}{3}$,*
   $$q_1 \;\ge\; 0.009\,\frac{d^2}{\sqrt{\varepsilon}},$$
   *matching the optimal single-slot dPBT upper bound $q_1 = O(d^2/\sqrt{\varepsilon})$ ([`02-optimized-pbt-upper-bound.md`](02-optimized-pbt-upper-bound.md)) up to an absolute constant.*

*Proof.* Pad every run of $Q$ to execute exactly $q_1$ calls to $B$ before $A$ (inserting dummy $|0\rangle$ calls to $B$ immediately before $A$; if a run skips $A$, pad $B$ to $q_1$ calls and append a discarded dummy call to $A$). Fix the input to $|0\rangle\langle 0|_C \otimes |0\rangle\langle 0|_T$.

For $B = \mathrm{Ad}_V$ ($V \in SU(d)$), the pre-$A$ stage makes $q_1$ adaptive calls to $V$ and produces a normalized state $\omega_{A_I M}(V)$ (independent of $A$, storing classical outcomes in $M$). The post-$A$ stage makes zero calls to $B$ and implements a fixed CPTP map $\mathcal{D} : A_O M \to CF$. Define the $q_1 \to 1$ adaptive deterministic unitary SAR protocol
$$
\mathcal{E}_V(\rho) \;:=\; \operatorname{Tr}_C\!\big[\mathcal{D}\big(\rho_{A_O} \otimes \omega_M(V)\big)\big],
\qquad \omega_M(V) := \operatorname{Tr}_{A_I}\omega_{A_I M}(V).
$$
Inserting $A_\xi(\sigma) = \operatorname{Tr}(\sigma)|\xi\rangle\langle\xi|$ gives $\operatorname{Tr}_C Q[A_\xi, \mathrm{Ad}_V](|0\rangle\langle 0| \otimes |0\rangle\langle 0|) = \mathcal{E}_V(|\xi\rangle\langle\xi|)$, whereas $\mathcal{S}_d[A_\xi, \mathrm{Ad}_V](|0\rangle\langle 0| \otimes |0\rangle\langle 0|) = |0\rangle\langle 0| \otimes V|\xi\rangle\langle\xi|V^\dagger$. By data processing of $\mathrm{TD}$ and Helstrom's inequality, $1 - \langle\xi|V^\dagger\mathcal{E}_V(|\xi\rangle\langle\xi|)V|\xi\rangle \le \mathrm{TD}(\mathcal{E}_V(|\xi\rangle\langle\xi|), V|\xi\rangle\langle\xi|V^\dagger) \le \varepsilon$ for all pure $|\xi\rangle$ and all $V \in SU(d)$. Averaging over Haar $|\xi\rangle$ via the Horodecki–Nielsen identity $F_{\mathrm{avg}}(\mathcal{E}_V, \mathrm{Ad}_V) = \frac{d F_e(\mathcal{E}_V, \mathrm{Ad}_V) + 1}{d + 1}$ yields
$$
1 - F_e(\mathcal{E}_V, \mathrm{Ad}_V) \;\le\; \frac{d + 1}{d}\varepsilon \qquad \forall\, V \in SU(d).
$$
Thus $\eta := 1 - F_{\mathrm{dSAR}}(q_1) \le \frac{d + 1}{d}\varepsilon$. Lemma 2.1 gives **(1)**. For $\varepsilon \le \frac{1}{3}$ and $d \ge 2$, $\eta \le \frac{3}{2}\varepsilon \le \frac{1}{2}$, so Lemma 2.2(2) (with constant $0.0111$, from unrounded $\frac{\sqrt{0.002}}{4} \approx 0.0111803$) gives
$$
q_1 \;\ge\; \frac{0.0111}{\sqrt{3/2}}\,\frac{d^2}{\sqrt{\varepsilon}} \;>\; 0.00906\,\frac{d^2}{\sqrt{\varepsilon}} \;>\; 0.009\,\frac{d^2}{\sqrt{\varepsilon}}. \qquad \square
$$

*Remark (control fixed to $|+\rangle_C$):* If $Q$ is only guaranteed error $\le \varepsilon$ on control $|+\rangle_C$, let $\mathcal{E}_V(\xi) := \langle 0|_C \rho_{CF}(\xi) |0\rangle_C$ and complete it to a CPTP map $\tilde{\mathcal{E}}_V(\xi) := \mathcal{E}_V(\xi) + (1 - \operatorname{Tr}\mathcal{E}_V(\xi))\frac{I_d}{d}$. Using both $\frac{1}{2} - \langle\xi|V^\dagger\mathcal{E}_V(\xi)V|\xi\rangle \le \varepsilon$ (test effect $|0\rangle\langle 0|\otimes V\xi V^\dagger$) and $\operatorname{Tr}\mathcal{E}_V(\xi) - \langle\xi|V^\dagger\mathcal{E}_V(\xi)V|\xi\rangle \le \varepsilon$ (test effect $|0\rangle\langle 0|\otimes (I - V\xi V^\dagger)$):
$$
\langle\xi|V^\dagger\tilde{\mathcal{E}}_V(\xi)V|\xi\rangle
\;=\; \left(1 - \frac{1}{d}\right)\langle\xi|V^\dagger\mathcal{E}_V(\xi)V|\xi\rangle + \frac{1}{d} - \frac{1}{d}\big(\operatorname{Tr}\mathcal{E}_V(\xi) - \langle\xi|V^\dagger\mathcal{E}_V(\xi)V|\xi\rangle\big)
\;\ge\; \frac{d + 1}{2 d} - \varepsilon.
$$
By Horodecki–Nielsen, $F_e(\tilde{\mathcal{E}}_V, \mathrm{Ad}_V) \ge \frac{1}{2} + \frac{1}{2d^2} - \frac{d+1}{d}\varepsilon > \frac{1}{2} - \frac{d+1}{d}\varepsilon$, so Lemma 2.1 gives $q_1 \ge d^2(\frac{1}{2} - \frac{d+1}{d}\varepsilon) - 1 = \Omega((\frac{1}{2} - \varepsilon)d^2)$.

*(Note: Theorem 3.2(1) below strictly improves Theorem 2.4 in four ways simultaneously: $q_A = 1 \to q_A = \infty$, replacement channels $\to d^2$ discrete Weyl–Heisenberg unitaries, removes the $\frac{d+1}{d}$ factor ($0.009 \to 0.0111$), and widens $\varepsilon \le \frac{1}{3} \to \varepsilon \le \frac{1}{2}$.)*

---

<a id="3-exact-theta-d2-sqrt-eps-for-1-switch-and-depth-1"></a>
## 3. Exact $\Theta(d^2/\sqrt{\varepsilon})$ for $B^{q_B}\to A^\infty$, Depth-1 Parallel, and Adaptive 1-Switch `QC-CC` (**ASB-20**)

Recall the discrete **Weyl–Heisenberg** unitary operator basis on $\mathbb{C}^d$: with $X|k\rangle = |k + 1 \bmod d\rangle$ and $Z|k\rangle = e^{2\pi i k/d}|k\rangle$, set $P_{a, b} := X^a Z^b$ ($a, b \in \mathbb{Z}_d$) and fix phases $\theta_{a, b} \in \mathbb{R}$ such that $\tilde{P}_{a, b} := e^{i\theta_{a, b}} P_{a, b} \in SU(d)$ (so $\tilde{P}_{a, b}^T \in SU(d)$ as well). Since $\langle \tilde{P}_{a, b} | \tilde{P}_{a', b'} \rangle = \delta_{aa'}\delta_{bb'}$, the states $\{|\tilde{P}_{a, b}\rangle\}_{a, b \in \mathbb{Z}_d}$ form an orthonormal generalized Bell basis of $\mathbb{C}^d \otimes \mathbb{C}^d$.

<a id="lemma-3-1"></a>
### 3.1 Lemma 3.1 (Weyl–Heisenberg Pauli Teleportation Reduction)

**Lemma 3.1.** *Let $d \ge 2$ and $q_B \ge 0$. Let $\tau_{R' T M_0}$ be **any** normalized density matrix ($\dim R' = \dim T = d$, arbitrary finite $\dim M_0$; **not** required to satisfy $\tau_{R'} = I_{R'}/d$), let $\mathcal{P}_V : \mathcal{L}(T M_0) \to \mathcal{L}(M)$ be any adaptive $q_B$-query CPTP comb invoking $V \in SU(d)$ (storing classical outcomes in $M$, leaving $R'$ untouched), and put $\sigma_{R' M}(V) := (\mathrm{id}_{R'} \otimes \mathcal{P}_V)(\tau_{R' T M_0})$ (written $\sigma_{RM}(V)$ when identifying $R' \cong R$). Let $\{\mathcal{D}_U : \mathcal{L}(M) \to \mathcal{L}(F)\}_{U \in SU(d)}$ be **any** family of $V$-independent trace-non-increasing CP maps (depending arbitrarily on a **classical description** of $U$, i.e. $q_A = \infty$). Then for every fixed $U_0 \in SU(d)$, there exists a strictly CPTP adaptive $q_B \to 1$ unitary dSAR protocol $\mathcal{E}_V^{(U_0)} : \mathcal{L}(X) \to \mathcal{L}(F)$ such that for **every** $V \in SU(d)$,*
$$
\frac{1}{d^2}\sum_{a, b \in \mathbb{Z}_d} \big\langle V U_0 \tilde{P}_{a, b}^T \,\big|\, (\mathrm{id}_R \otimes \mathcal{D}_{U_0 \tilde{P}_{a, b}^T})\big(\sigma_{RM}(V)\big) \,\big|\, V U_0 \tilde{P}_{a, b}^T \big\rangle_{RF}
\;\le\; \big\langle V \,\big|\, J\big(\mathcal{E}_V^{(U_0)}\big) \,\big|\, V \big\rangle_{RF},
\tag{3.1}
$$
*with equality whenever every $\mathcal{D}_U$ is trace-preserving. Consequently, for every fixed $U_0 \in SU(d)$,*
$$
\mathbb{E}_{V \sim \mathrm{Haar}(SU(d))}\,\frac{1}{d^2}\sum_{a, b \in \mathbb{Z}_d} \big\langle V U_0 \tilde{P}_{a, b}^T \,\big|\, (\mathrm{id}_R \otimes \mathcal{D}_{U_0 \tilde{P}_{a, b}^T})\big(\sigma_{RM}(V)\big) \,\big|\, V U_0 \tilde{P}_{a, b}^T \big\rangle
\;\le\; F_{\mathrm{dSAR}}(q_B),
\tag{3.2}
$$
*and averaging over $U_0 \sim \mathrm{Haar}(SU(d))$ yields*
$$
\mathbb{E}_{U, V \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))}\,\big\langle V U \,\big|\, (\mathrm{id}_R \otimes \mathcal{D}_U)\big(\sigma_{RM}(V)\big) \,\big|\, V U \big\rangle
\;\le\; F_{\mathrm{dSAR}}(q_B).
\tag{3.3}
$$
*Both (3.2) and (3.3) are **tight with exact equality** for all $d \ge 2$ and $q_B \ge 0$ (attained by running optimal $q_B \to 1$ dSAR with $A = \mathrm{Ad}_U$ applied to $T$ immediately before retrieval; at $q_B = 1$, (3.2) is also explicitly attained for any fixed $U_0 \in SU(d)$ by preparing $\sigma_{RM}(V) = |V U_0\rangle\langle V U_0|$ via prepending $U_0$ before $V$, with $\mathcal{D}_{U_0} = \mathrm{id}$ and $\mathcal{D}_{U_0 \tilde{P}_{a, b}^T} = \mathrm{Ad}_X$ for $(a, b) \ne (0, 0)$, giving $\frac{1}{d^2}\big(1 + \frac{d^2 - 1}{d^2 - 1}\big) = \frac{2}{d^2} = F_{\mathrm{dSAR}}(1)$).*

*Proof.* Fix $U_0 \in SU(d)$. For each $(a, b) \in \mathbb{Z}_d^2$, complete $\mathcal{D}_{a, b} := \mathcal{D}_{U_0 \tilde{P}_{a, b}^T}$ to the CPTP map $\tilde{\mathcal{D}}_{a, b}(\omega) := \mathcal{D}_{a, b}(\omega) + \operatorname{Tr}\!\big((I_M - \mathcal{D}_{a, b}^\dagger(I_F))\omega\big)\frac{I_F}{d} \ge_{\mathrm{CP}} \mathcal{D}_{a, b}$. Define $\mathcal{E}_V^{(U_0)} : \mathcal{L}(X) \to \mathcal{L}(F)$:
1. **Offline storing ($q_B$ adaptive calls to $V$, independent of $X$):** Locally prepare $\tau_{R' T M_0}$ and apply $\mathrm{id}_{R'} \otimes \mathcal{P}_V$ to store $\sigma_{R' M}(V)$ in joint memory $R' M$.
2. **Online retrieving (given input $\rho_X$, zero calls to $V$):** Apply $U_0^\dagger$ to $X$, measure $(X, R')$ in the orthonormal generalized Bell basis $\{|\tilde{P}_{a, b}\rangle\langle\tilde{P}_{a, b}|_{X R'}\}_{a, b \in \mathbb{Z}_d}$, and upon outcome $(a, b)$ apply $\tilde{\mathcal{D}}_{a, b}$ to $M$ to output $F$.

Being a composition of CPTP maps, $\mathcal{E}_V^{(U_0)}$ is strictly CPTP. On $|\Phi_d^+\rangle_{RX}$ (verifier holds $R$ untouched), $(I_R \otimes U_0^\dagger)|\Phi_d^+\rangle_{RX} = (U_0^* \otimes I_X)|\Phi_d^+\rangle_{RX}$, and for every basis vector $|r'\rangle_{R'}$,
$$
\langle\tilde{P}_{a, b}|_{X R'}\big(|\Phi_d^+\rangle_{RX} \otimes |r'\rangle_{R'}\big)
\;=\; \frac{1}{d}\sum_{r=1}^d (\tilde{P}_{a, b})^*_{r' r}\,|r\rangle_R
\;=\; \frac{1}{d}\,(\tilde{P}_{a, b}^\dagger)_{R \leftarrow R'}\,|r'\rangle_{R'}.
$$
Setting $W_{a, b} := U_0^* \tilde{P}_{a, b}^\dagger \in SU(d)$ (so $W_{a, b}^\dagger = \tilde{P}_{a, b} U_0^T$), relabeling $R' \to R$ gives
$$
J\big(\mathcal{E}_V^{(U_0)}\big)_{RF}
\;=\; \frac{1}{d^2}\sum_{a, b \in \mathbb{Z}_d} (W_{a, b} \otimes I_F)\,\Big[(\mathrm{id}_R \otimes \tilde{\mathcal{D}}_{a, b})\big(\sigma_{RM}(V)\big)\Big]\,(W_{a, b}^\dagger \otimes I_F)
$$
*(marginal check for arbitrary skewed $\tau_{R'}$: $\operatorname{Tr}_F J(\mathcal{E}_V^{(U_0)}) = \frac{1}{d^2}\sum_{a,b} U_0^*\tilde{P}_{a,b}^\dagger \tau_R \tilde{P}_{a,b} U_0^T = I_d/d$ by the Weyl–Heisenberg 1-design identity)*. Finally, $(W_{a, b}^\dagger \otimes I_F)|V\rangle_{RF} = (\tilde{P}_{a, b} U_0^T \otimes I_F)|V\rangle_{RF} = |V U_0 \tilde{P}_{a, b}^T\rangle_{RF}$. Dropping $\tilde{\mathcal{D}}_{a, b} - \mathcal{D}_{a, b} \ge_{\mathrm{CP}} 0$ yields (3.1). Taking $\mathbb{E}_V$ yields (3.2), and averaging over $U_0 \sim \mathrm{Haar}(SU(d))$ (using right-invariance $U_0 \tilde{P}_{a, b}^T \sim \mathrm{Haar}(SU(d))$) yields (3.3). $\square$

---

<a id="theorem-3-2"></a>
### 3.2 Theorem 3.2 (Strictly Ordered $B^{q_B} \to A^\infty$ and Depth-1 Parallel Simulators)

**Theorem 3.2 (ASB-20).** *Let $d \ge 2$ and $\varepsilon \in [0, 1)$. (Using Bisio et al. 2010 via Lemmas 2.1–2.2.)*
1. *(Theorem 1a — Strictly ordered $B^{q_B} \to A^{q_A}$, even $q_A = \infty$):* *Let $Q \in \mathrm{QC\text{-}CC}$ be any adaptive circuit in which all calls to $B$ (at most $q_B$ per run) precede all calls to $A$ (with arbitrary $q_A \in \mathbb{N} \cup \{\infty\}$, even receiving a classical description of $A$ after completing all calls to $B$). If on control $|0\rangle_C$ and probe $|\Phi_d^+\rangle_{RT}$,*
   $$
   \mathbb{E}_{V \sim \mathrm{Haar}(SU(d))}\,\frac{1}{d^2}\sum_{a, b \in \mathbb{Z}_d} \mathrm{TD}\!\Big(\operatorname{Tr}_C Q[\mathrm{Ad}_{\tilde{P}_{a, b}^T}, \mathrm{Ad}_V](|0\rangle\langle 0|_C \otimes \Pi^{\Phi^+}_{RT}),\; |V\tilde{P}_{a, b}^T\rangle\langle V\tilde{P}_{a, b}^T|_{RF}\Big) \;\le\; \varepsilon,
   $$
   *then $q_B \ge d^2(1 - \varepsilon) - 1$ for all $\varepsilon \in [0, 1)$, and $q_B \ge 0.0111\,d^2/\sqrt{\varepsilon}$ for all $\varepsilon \in (0, \frac{1}{2}]$.*
2. *(Theorem 1b — Depth-1 parallel $A^{\otimes q_A} \otimes B^{\otimes q_B}$):* *Let $Q$ be any non-adaptive depth-1 parallel simulator $\mathcal{D} \circ (A^{\otimes q_A} \otimes B^{\otimes q_B} \otimes \mathrm{id}_M) \circ \mathcal{P}_0$ (arbitrary entangled preparation $\mathcal{P}_0$ and post-processing $\mathcal{D}$) satisfying $\frac{1}{2}\|Q[A, B] - \mathcal{S}_d[A, B]\|_\diamond \le \varepsilon$ on pure $SU(d)$ unitaries. Then*
   $$
   \min(q_A, q_B) \;\ge\; d^2(1 - \varepsilon) - 1 \quad (\forall\,\varepsilon \in [0, 1)),
   \qquad
   \min(q_A, q_B) \;\ge\; 0.0111\,\frac{d^2}{\sqrt{\varepsilon}} \quad (\forall\,\varepsilon \in (0, \tfrac{1}{2}]),
   $$
   *matching parallel two-box optimal dPBT ($q_A = q_B = O(d^2/\sqrt{\varepsilon})$) up to an absolute constant in both $d$ and $\varepsilon$.*

*Proof.* For **(1)**, causally pad every run to make exactly $q_B$ adaptive calls to $B$ right before switching to the post-$B$ stage (or halting), storing classical records in $M$. By Helstrom's inequality ($1 - \langle\psi|\rho|\psi\rangle \le \mathrm{TD}(\rho, |\psi\rangle\langle\psi|)$ for pure $|\psi\rangle$) and Lemma 3.1 Eq. (3.2) ($U_0 = I_d$, $\tau_{R' T} = \Pi^{\Phi^+}_{R' T}$), $F_{\mathrm{dSAR}}(q_B) \ge 1 - \varepsilon$. Applying Lemmas 2.1 and 2.2(2) yields both inequalities.

For **(2)**, disjoint-wire commutativity $(A^{\otimes q_A} \otimes B^{\otimes q_B} \otimes \mathrm{id}_M) = (A^{\otimes q_A} \otimes \mathrm{id}_{BM})(\mathrm{id}_{AM} \otimes B^{\otimes q_B}) = (\mathrm{id}_{AM} \otimes B^{\otimes q_B})(A^{\otimes q_A} \otimes \mathrm{id}_{BM})$ makes $Q$ simultaneously a strictly ordered $B^{q_B} \to A^{q_A}$ comb (bounding $q_B$ on $|0\rangle_C$) and a strictly ordered $A^{q_A} \to B^{q_B}$ comb (bounding $q_A$ on $|1\rangle_C$). For the matching upper bound, prepare optimal $N$-port dPBT program states $\sigma_A, \sigma_B$ in parallel ($q_A = q_B = N = O(d^2/\sqrt{\varepsilon})$) and run controlled unitary dilations of $\tilde{A} = A \circ T_N, \tilde{B} = B \circ T_N$ ([`02-optimized-pbt-upper-bound.md`](02-optimized-pbt-upper-bound.md)); by slot-wise diamond contractivity of $\mathcal{S}_d$ and the triangle inequality, $\frac{1}{2}\|\mathcal{S}_d[\tilde{A}, \tilde{B}] - \mathcal{S}_d[A, B]\|_\diamond \le \frac{1}{2}\|\tilde{A} - A\|_\diamond + \frac{1}{2}\|\tilde{B} - B\|_\diamond = O(d^4/N^2) \le \varepsilon$. $\square$

---

<a id="proposition-3-3"></a>
### 3.3 Proposition 3.3 (Fixed-Input Classical-$|\xi\rangle$ Dichotomy)

The untouched reference register $R$ in Theorem 3.2 is essential when $q_A = \infty$: on a fixed input $|0\rangle_T$ with a classically revealed pure replacement channel $A_\xi(\sigma) = \operatorname{Tr}(\sigma)|\xi\rangle\langle\xi|$, the query cost drops quadratically from $\Theta(d^2/\sqrt{\varepsilon})$ to $O(d\log(1/\varepsilon))$.

**Proposition 3.3.** *Given $q_B \ge 0$ parallel offline calls to $B = \mathrm{Ad}_V$ followed by a **classical description** of an arbitrary pure state $|\xi\rangle \in \mathbb{C}^d$, preparing $|V\rangle^{\otimes q_B}$ and measuring the first leg of each copy in an orthonormal basis containing $|\xi^*\rangle$ outputs exact $V|\xi\rangle$ upon any hit (and $I_d/d$ if all $q_B$ copies miss), achieving exact trace distance*
$$
\mathrm{TD}\!\big(\mathcal{R}_\xi(|V\rangle\langle V|^{\otimes q_B}),\; V|\xi\rangle\langle\xi|V^\dagger\big)
\;=\; \left(1 - \frac{1}{d}\right)^{q_B + 1} \;\le\; e^{-(q_B + 1)/d}
\qquad (\forall\, V \in U(d),\ \forall\, |\xi\rangle \in \mathbb{C}^d).
$$
*Hence $q_B = \lceil d\ln(1/\varepsilon)\rceil$ suffices.*

*Proof.* On a single copy $|V\rangle_{M_1 M_2} = d^{-1/2}\sum_{a,b} V_{ba}|a\rangle|b\rangle$, $\langle\xi^*|_{M_1}|V\rangle_{M_1 M_2} = d^{-1/2}\sum_{a,b}\xi_a V_{ba}|b\rangle = d^{-1/2} V|\xi\rangle$, succeeding with probability $1/d$. Across $q_B$ copies, $p_{\mathrm{fail}} = (1 - 1/d)^{q_B}$, producing $(1 - p_{\mathrm{fail}})V|\xi\rangle\langle\xi|V^\dagger + p_{\mathrm{fail}} I_d/d$, at trace distance $p_{\mathrm{fail}}(1 - 1/d) = (1 - 1/d)^{q_B + 1}$ from $V|\xi\rangle\langle\xi|V^\dagger$. $\square$

---

<a id="theorem-3-4"></a>
### 3.4 Theorem 3.4 (Adaptive 1-Switch `QC-CC`, $L \le 1$)

For any run of a `QC-CC` circuit $Q[A, B]$ executing oracle-type sequence $(t_1, \dots, t_k) \in \{A, B\}^k$, define its **alternation (switch) count** $L_{\mathrm{run}} := \#\{m \in [k - 1] : t_m \ne t_{m+1}\}$ ($0$ if $k \le 1$). Say $Q$ is an **adaptive $L$-switch `QC-CC` circuit** if $L_{\mathrm{run}} \le L$ on every run. Note that an adaptive $1$-switch circuit can measure $C \in \{|0\rangle, |1\rangle\}$ to simulate $\mathcal{S}_d$ *exactly* on classical controls in $q_A = q_B = 1$ query (losing coherence on $|+\rangle_C$ with exact $\mathrm{TD} = \frac{1}{2}$).

**Theorem 3.4 (Adaptive 1-Switch `QC-CC`; ASB-20).** *Let $d \ge 2$, and let $Q$ be any adaptive $1$-switch `QC-CC` circuit making at most $q_A$ calls to $A$ and at most $q_B$ calls to $B$ on every run. (Using Bisio et al. 2010 via Lemmas 2.1–2.2.)*
1. *Let $|\Psi_{UV}\rangle := \frac{1}{\sqrt{2}}\big(|00\rangle_{R_C C}|VU\rangle_{RF} + |11\rangle_{R_C C}|UV\rangle_{RF}\big)$. If*
   $$
   \mathbb{E}_{U, V \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))}\,\mathrm{TD}\!\big((\mathrm{id}_{R_C R} \otimes Q[\mathrm{Ad}_U, \mathrm{Ad}_V])(\Pi^{\Phi^+}_{R_C C} \otimes \Pi^{\Phi^+}_{RT}),\; |\Psi_{UV}\rangle\langle\Psi_{UV}|\big) \;\le\; \varepsilon,
   $$
   *(in particular whenever $\frac{1}{2}\|Q[\mathrm{Ad}_U, \mathrm{Ad}_V] - \mathcal{S}_d[\mathrm{Ad}_U, \mathrm{Ad}_V]\|_\diamond \le \varepsilon$), then*
   $$
   1 - \varepsilon \;\le\; \frac{1 + \max\!\big(F_{\mathrm{dSAR}}(q_A),\, F_{\mathrm{dSAR}}(q_B)\big)}{2}.
   \tag{3.4}
   $$
   *Hence $\max(q_A, q_B) \ge d^2(1 - 2\varepsilon) - 1$ for all $\varepsilon \in [0, \frac{1}{2})$, and $\max(q_A, q_B) \ge 0.0077\,d^2/\sqrt{\varepsilon}$ for all $\varepsilon \in (0, \frac{1}{4}]$, matching single-box optimal dPBT up to an absolute constant in both $d$ and $\varepsilon$.*
2. *(Fixed probe $|+\rangle_C |\Phi_d^+\rangle_{RT}$, no control reference $R_C$):* *Put $|s_{UV}\rangle := \frac{1}{\sqrt{2}}\big(|0\rangle_C|VU\rangle_{RF} + |1\rangle_C|UV\rangle_{RF}\big)$. If $\mathbb{E}_{U, V}\mathrm{TD}\!\big((\mathrm{id}_R \otimes Q[\mathrm{Ad}_U, \mathrm{Ad}_V])(|+\rangle\langle +|_C \otimes \Pi^{\Phi^+}_{RT}),\, |s_{UV}\rangle\langle s_{UV}|\big) \le \varepsilon < \frac{1}{2}$, then*
   $$
   \max(q_A, q_B) \;\ge\; d^2\!\left(\tfrac{1}{2} - \sqrt{\varepsilon(1 - \varepsilon)}\right) - 1 \;\ge\; \left(\tfrac{1}{2} - \varepsilon\right)^2 d^2 - 1.
   \tag{3.5}
   $$

*Proof.* Before any oracle call, an initial quantum instrument $\{\mathcal{I}_B, \mathcal{I}_A\}$ chooses the first oracle queried (merging $0$-call halting runs into $\mathcal{I}_B$). Because $L_{\mathrm{run}} \le 1$, $\mathcal{I}_B$ is followed by a causally padded CPTP $B^{q_B} \to A^{q_A}$ comb $\mathcal{M}^{(B\to A)}$, and $\mathcal{I}_A$ by a CPTP $A^{q_A} \to B^{q_B}$ comb $\mathcal{M}^{(A\to B)}$. Thus $Q = Q^{(B\to A)} + Q^{(A\to B)}$ and $\rho = \rho^{(B\to A)} + \rho^{(A\to B)}$.

**Part (1).** Put $p_c := \operatorname{Tr}\!\big[(\mathrm{id}_R \otimes \mathcal{I}_B)(|c\rangle\langle c|_C \otimes \Pi^{\Phi^+}_{RT})\big] \in [0, 1]$ ($c \in \{0, 1\}$), which is independent of $(A, B)$ by trace preservation of $\mathcal{M}^{(B\to A)}$. Whenever $p_0 > 0$, $\tau^{(B)}_{R M_0} := p_0^{-1}(\mathrm{id}_R \otimes \mathcal{I}_B)(|0\rangle\langle 0|_C \otimes \Pi^{\Phi^+}_{RT})$ is a normalized state (possibly with $\tau^{(B)}_R \ne I_R/d$; attach dummy $|0\rangle_T$). Applying Lemma 3.1 Eq. (3.3) to $\mathcal{M}^{(B\to A)}$ on the subnormalized block $\langle 0|_C(\cdot)|0\rangle_C$ (and noting the $1/2$ weight from $\Pi^{\Phi^+}_{R_C C}$) gives, with $F_A := F_{\mathrm{dSAR}}(q_A), F_B := F_{\mathrm{dSAR}}(q_B)$:
$$
\mathbb{E}\langle 00, VU|\rho^{(B\to A)}|00, VU\rangle \;\le\; \frac{p_0}{2} F_B,
\qquad
\mathbb{E}\langle 11, UV|\rho^{(B\to A)}|11, UV\rangle \;\le\; \frac{p_1}{2},
$$
and symmetrically on $Q^{(A\to B)}$ (trace $1 - p_c$ on $|c\rangle_C$):
$$
\mathbb{E}\langle 00, VU|\rho^{(A\to B)}|00, VU\rangle \;\le\; \frac{1 - p_0}{2},
\qquad
\mathbb{E}\langle 11, UV|\rho^{(A\to B)}|11, UV\rangle \;\le\; \frac{1 - p_1}{2} F_A.
$$
By block-PSD Cauchy–Schwarz on each branch separately and $(\sqrt{p_0 F_B} + \sqrt{p_1})^2 \le (p_0 + p_1)(1 + F_B)$ (tight at $p_0 = \frac{F}{1+F}, p_1 = \frac{1}{1+F}$ when $F_A = F_B = F$):
$$
1 - \varepsilon \;\le\; \mathbb{E}\langle\Psi_{UV}|\rho|\Psi_{UV}\rangle
\;\le\; \frac{1}{4}\!\left(\sqrt{p_0 F_B} + \sqrt{p_1}\right)^2 + \frac{1}{4}\!\left(\sqrt{1 - p_0} + \sqrt{(1 - p_1) F_A}\right)^2
\;\le\; \frac{1 + \max(F_A, F_B)}{2}.
$$
Hence $\max(F_A, F_B) \ge 1 - 2\varepsilon$. Lemma 2.1 gives $\max(q_A, q_B) \ge d^2(1 - 2\varepsilon) - 1$; for $\varepsilon \in (0, \frac{1}{4}]$, $\eta \le 2\varepsilon \le \frac{1}{2}$, so Lemma 2.2(2) gives $\max(q_A, q_B) \ge \frac{0.0111}{\sqrt{2}}\,d^2/\sqrt{\varepsilon} > 0.00784\,d^2/\sqrt{\varepsilon} > 0.0077\,d^2/\sqrt{\varepsilon}$.

**Part (2).** On $|+\rangle_C|\Phi_d^+\rangle_{RT}$, let $p := \operatorname{Tr}\!\big[(\mathrm{id}_R \otimes \mathcal{I}_B)(|+\rangle\langle +|_C \otimes \Pi^{\Phi^+}_{RT})\big] \in [0, 1]$. On the normalized $B$-first branch ($p > 0$), Lemma 3.1 Eq. (3.3) gives $\tilde{x}_B := \mathbb{E}\langle 0, VU|\tilde\rho^{(B\to A)}|0, VU\rangle \le F_B$ with $\tilde{x}_B + \tilde{y}_B \le 1$, so $\mathbb{E}\langle s_{UV}|\tilde\rho^{(B\to A)}|s_{UV}\rangle \le \frac{1}{2}(\sqrt{\tilde{x}_B} + \sqrt{\tilde{y}_B})^2 \le \frac{1}{2} + \sqrt{F_B(1 - F_B)}$ whenever $F_B \le \frac{1}{2}$ (and $\le 1$ if $F_B > \frac{1}{2}$). Writing $F := \max(F_A, F_B)$ and $\delta := \frac{1}{2} - \varepsilon > 0$, averaging with weights $(p, 1 - p)$ implies either $F > \frac{1}{2}$ or $\sqrt{F(1 - F)} \ge \delta \iff F \ge \frac{1 - \sqrt{1 - 4\delta^2}}{2} = \frac{1}{2} - \sqrt{\varepsilon(1 - \varepsilon)} \ge \delta^2$ (using $1 - 4\delta^2 = 4\varepsilon(1 - \varepsilon)$ and $\frac{1 - \sqrt{1-u}}{2} = \frac{u}{2(1+\sqrt{1-u})} \ge \frac{u}{4}$). Lemma 2.1 gives (3.5). $\square$

---

<a id="4-log-free-omega-d32-for-2-switch-and-depth-2"></a>
## 4. Log-Free $\Omega(d^{3/2})$ for Fixed 2-Switch, Depth-2 Parallel, and Adaptive 2-Switch `QC-CC` (**ASB-21**)

We now break past the unrestricted $\Omega(d)$ bound of [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md) to **log-free $\Omega(d^{3/2})$** (and **$\Omega(d^2)$** whenever the trailing block has at most $d$ calls) for fixed 2-switch $B^{q_1} \to A^{q_A} \to B^{q_2}$ combs, depth-2 parallel simulators, and adaptive 2-switch `QC-CC` circuits ($L \le 2$).

<a id="lemma-4-1"></a>
### 4.1 Lemma 4.1 (Reversible Coherent Shelving Monogamy for Adaptive dSAR)

**Lemma 4.1.** *Let $d \ge 2$, $q_A \ge 0$, and $s \ge 1$. Consider an adaptive quantum circuit (finite-dimensional memories, finite-outcome instruments) starting from any normalized state on $R \otimes T_{\mathrm{init}}$ ($\dim R = d$, untouched) that:*
1. *first runs an adaptive $q_A$-query subcircuit invoking $U \in SU(d)$ (plus fixed gates and instruments), producing a state before the first of $s$ distinguished slots $b_1 < \dots < b_s$;*
2. *then executes slots $b_1, \dots, b_s$ sequentially, answering slot $b_t$ with an independent Haar unitary $V_t \sim \mathrm{Haar}(SU(d))$ (with arbitrary **$(U, V_1, \dots, V_s)$-independent** adaptive CPTP operations and instruments interleaved between slots), ending with a $(U, V)$-independent trace-non-increasing CP map $\mathcal{F}_s$ outputting $F \cong \mathbb{C}^d$.*

*Purify the circuit into a $q_A$-query-prepared unit vector $|\Psi_0(U)\rangle_{R B_I(b_1) M_0}$, $(U, V)$-independent Stinespring isometries $G_t : B_O(b_t) M_{t-1} \to B_I(b_{t+1}) M_t$ ($1 \le t \le s - 1$, retaining past Stinespring environments inside $M_t$), and final trace-non-increasing CP map $\mathcal{F}_s : B_O(b_s) M_{s-1} \to F$. Let $\omega^{(t)}_{R B_I(b_t) M_{t-1}}(U, V_{<t})$ be the state entering slot $b_t$, $\nu_t(U, V_{<t}) := \operatorname{Tr}_{R B_I(b_t)}\!\big[(\Pi^{\Phi^+}_{R B_I(b_t)} \otimes I_{M_{t-1}})\omega^{(t)}\big]$, and $\mathcal{E}_t(V_{>t}) : B_O(b_t) M_{t-1} \to F$ the trace-non-increasing CP map after $V_t$. Then:*
$$
\sum_{t=1}^s \mathbb{E}_{U \sim \mathrm{Haar}(SU(d))}\,\mathbb{E}_{V_1, \dots, V_s \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))}\,
\Big\langle U \,\Big|\, \big(\mathrm{id}_{A'_O} \otimes \mathcal{E}_t(V_{>t})\big)\!\big(\Pi^{\Phi^+}_{A'_O B_O(b_t)} \otimes \nu_t(U, V_{<t})\big) \,\Big|\, U \Big\rangle_{A'_O F}
\;\le\; \left(1 + \frac{s - 1}{d}\right) F_{\mathrm{dSAR}}(q_A).
\tag{4.1}
$$

*Proof.* Because $V_{<t}$ and $V_{>t}$ are independent for each $t \in [s]$, writing $\bar\nu_t(U) := \mathbb{E}_{V_{<t}}[\nu_t(U, V_{<t})]$ and $\overline{\mathcal{E}}_t := \mathbb{E}_{V_{>t}}[\mathcal{E}_t(V_{>t})]$ (replacing every $V_{t'}$ with $t' > t$ by $\Omega$), the $t$-th summand equals $\mathbb{E}_U \langle U | (\mathrm{id}_{A'_O} \otimes \overline{\mathcal{E}}_t)(\Pi^{\Phi^+}_{A'_O B_O(b_t)} \otimes \bar\nu_t(U)) | U \rangle$. Construct a **single** CPTP adaptive $q_A \to 1$ unitary dSAR protocol $\mathcal{P}_U : \mathcal{L}(X) \to \mathcal{L}(F)$ (verifier holds $A'_O$ entangled with online input $X$ in $|\Phi_d^+\rangle_{A'_O X}$, while $R$ below is a *local* register owned by $\mathcal{P}_U$):

1. **Offline $q_A$-query prep & coherent shelving (zero calls to $V_1, \dots, V_s$):** Prepare $|\Psi_0(U)\rangle_{R S_1 M_0}$ (relabeling $S_1 := B_I(b_1)$) using $q_A$ adaptive forward calls to $U$. For $t = 1, \dots, s - 1$, define the $(U, V)$-independent **coherent shelving isometry** $W_{t \to t+1} : M_{t-1} \to E_t S_{t+1} M_t$ ($S_{t+1} := B_I(b_{t+1})$) by
   $$
   W_{t \to t+1}|\phi\rangle_{M_{t-1}} \;:=\; (I_{E_t} \otimes G_t)\big(|\Phi_d^+\rangle_{E_t B_O(b_t)} \otimes |\phi\rangle_{M_{t-1}}\big)
   \qquad \big(W_{t\to t+1}^\dagger W_{t\to t+1} = I_{M_{t-1}}\big).
   $$
   Apply $W_{1\to 2}, \dots, W_{s-1\to s}$ sequentially (leaving $R, S_{\le t}, E_{<t}$ untouched) to obtain the pure state $|\Upsilon(U)\rangle_{R S_1 E_1 \cdots E_{s-1} S_s M_{s-1}}$. Let $V_{s \leftarrow t} : M_{t-1} \to E_t S_{t+1}\cdots E_{s-1} S_s M_{s-1}$ be the composite isometry of steps $t, \dots, s - 1$ ($V_{s\leftarrow s} := I_{M_{s-1}}$), so $|\Upsilon(U)\rangle = (I_{R S_{\le t} E_{<t}} \otimes V_{s \leftarrow t})|\Upsilon^{(t-1)}(U)\rangle$. Tracing out $(S_{t'}, E_{t'})$ replaces slot $b_{t'}$ with $\Omega = \mathbb{E}_{V_{t'}}[\mathrm{Ad}_{V_{t'}}]$ (as $\operatorname{Tr}_{E_{t'}}\Pi^{\Phi^+}_{E_{t'} B_O} = I_d/d$), so $\operatorname{Tr}_{S_{<t} E_{<t}}(|\Upsilon^{(t-1)}(U)\rangle\langle\Upsilon^{(t-1)}(U)|) = \mathbb{E}_{V_{<t}}[\omega^{(t)}_{R B_I(b_t) M_{t-1}}(U, V_{<t})]$.

2. **Offline Bell-monogamy instrument & zero-defect Stinespring uncomputation:** Set $c_{s, d} := 1 + \frac{s - 1}{d}$. Because the orthogonal projectors $P_t := \Pi^{\Phi^+}_{R S_t} \otimes I_{S_{\setminus t}}$ obey $\|P_t P_{t'}\|_\infty = 1/d$ ($t \ne t'$), the pairwise projector bound ([`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md), Eq. (2.3)) yields $\sum_{t=1}^s P_t \preceq c_{s, d}\, I$. Hence
   $$
   F_t \;:=\; c_{s, d}^{-1/2}\,\Pi^{\Phi^+}_{R S_t} \otimes I_{S_{\setminus t}} \quad (t = 1, \dots, s),
   \qquad F_0 \;:=\; \sqrt{I - \sum_{t=1}^s F_t^\dagger F_t}
   $$
   define a valid $(s + 1)$-outcome quantum instrument. Crucially, for each $t \in [s]$, **$F_t$ acts only on $(R, S_t)$ and therefore commutes identically with $V_{s \leftarrow t}$** (which acts on disjoint registers $E_t S_{t+1} \cdots M_{s-1}$), placing $F_t|\Upsilon(U)\rangle$ strictly inside $\operatorname{im}(V_{s\leftarrow t})$. On outcome $t \in [s]$, apply the $(U, V)$-independent CPTP uncomputation map $\mathcal{U}_t(\tau) := V_{s\leftarrow t}^\dagger \tau V_{s\leftarrow t} + \operatorname{Tr}\!\big((I - V_{s\leftarrow t} V_{s\leftarrow t}^\dagger)\tau\big)\sigma_0$ (the defect term vanishes identically) and trace out $(R, S_{\le t}, E_{<t})$. Embed the resulting memory spaces inside the single finite-dimensional direct sum $\mathcal{M}_{\mathrm{tot}} := \mathbb{C} \oplus \bigoplus_{t=1}^s M_{t-1}$ alongside the classical label $t \in \{0, \dots, s\}$; on $t \in [s]$, this stores the exact subnormalized state
   $$
   \frac{1}{c_{s, d}}\,\operatorname{Tr}_{R S_{\le t} E_{<t}}\!\Big[\Pi^{\Phi^+}_{R S_t}\,|\Upsilon^{(t-1)}(U)\rangle\langle\Upsilon^{(t-1)}(U)|\,\Pi^{\Phi^+}_{R S_t}\Big]
   \;=\; \frac{1}{c_{s, d}}\,\bar\nu_t(U) \qquad \text{on } M_{t-1}.
   $$

3. **Online retrieval (given $\rho_X$, zero calls to $U$):** On label $t \in [s]$, inject $\rho_X$ into $B_O(b_t)$ with $M_{t-1}$ and execute the CPTP completion of $\overline{\mathcal{E}}_t$ (routing any trace defect to $I_F/d$); on $t = 0$, output $I_F/d$.

Evaluating $\mathbb{E}_U\langle U | J(\mathcal{P}_U) | U \rangle_{A'_O F} \le F_{\mathrm{dSAR}}(q_A)$ and multiplying by $c_{s, d}$ proves (4.1). $\square$

---

<a id="theorem-4-2"></a>
### 4.2 Theorem 4.2 (Fixed 2-Switch $B^{q_1} \to A^{q_A} \to B^{q_2}$)

In the proof below we use the self-contained mixed-unitary lemmas from [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md):
- **One-copy Haar twirl** ([Lemma 2.1(2)](04-omega-d-unrestricted-lower-bound.md#lemma-2-1)): $\mathbb{E}_V\langle U V|\sigma(V)|UV\rangle \le \langle U|(\mathrm{id}\otimes\mathcal{E})(\Pi^{\Phi^+}\otimes\nu)|U\rangle + \frac{\operatorname{Tr}\omega}{d^2 - 1}$.
- **Unused-pair cross expectation** ([Lemma 2.2](04-omega-d-unrestricted-lower-bound.md#lemma-2-2)): $|\mathbb{E}_V\langle VU|\rho_{01}|UV\rangle| \le \frac{\operatorname{Tr}\rho}{2d^2}$.
- **Gram matrix concentration** ([Lemma 2.3(1)](04-omega-d-unrestricted-lower-bound.md#lemma-2-3)): for $1 \le r_B \le d^2$, $\mu_V := \mathbb{E}\|G_V - I_{r_B}\|_\infty \le C_{\mathrm{Gram}}(\frac{\sqrt{r_B}}{d} + \frac{r_B}{d^2})$.
- **Simultaneous BBBV multi-call hybrid** ([Lemma 3.2](04-omega-d-unrestricted-lower-bound.md#lemma-3-2)): for $d \ge 4, 2 \le m \le \lfloor d/2\rfloor$, and a singleton target $J = \{U\}$, $\mathbb{E}_V\langle UV|\sigma(V)|UV\rangle \le 2 m \sum_{c=1}^m \mathbb{E}_V[\langle\Phi^+|\omega^{(c)}|\Phi^+\rangle] + 2\frac{m^3 2^m m!}{d^2}$.
- **Singleton-shelving bootstrap** ([Lemma 3.3](04-omega-d-unrestricted-lower-bound.md#lemma-3-3)): for any fixed normalized initial state leaving $R$ untouched (not requiring $\tau_R = I_R/d$) and $q_B - 1 < r_B$, $\mathbb{E}\sum_{b=1}^{q_B}\beta_b \le \frac{1 + (q_B - 1)/d}{1 - (q_B - 1)/r_B}$.

*(Note: none of these lemmas requires $\tau_R = I_R/d$.)*

**Theorem 4.2 (Fixed 2-Switch $B^{q_1} \to A^{q_A} \to B^{q_2}$; ASB-21).** *Let $d \ge 4$, $q_1, q_2, q_A \ge 1$, $q_B := q_1 + q_2 \ge 2$, and $4 q_B \le r_B \le d^2$. Sample $U, V_1, \dots, V_{r_B} \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$ and put $A := \mathrm{Ad}_U$, $B := \frac{1}{r_B}\sum_{j=1}^{r_B}\mathrm{Ad}_{V_j}$. Let $\mu_V := \mathbb{E}\|G_V - I_{r_B}\|_\infty \le C_{\mathrm{Gram}}(\frac{\sqrt{r_B}}{d} + \frac{r_B}{d^2})$, $k_* := \lfloor d/2\rfloor + 1$, and $\eta_{\mathrm{high}} := \mathbf{1}[q_B \ge k_*]\,\frac{r_B(q_B/r_B)^{k_*}}{k_*!}$. For **any** adaptive `QC-CC` circuit $Q$ with fixed block schedule $B^{q_1} \to A^{q_A} \to B^{q_2}$, started from **any** normalized state $\tau_{R C T M_0}$ ($\dim R = d$, untouched; **not** requiring $\tau_R = I_R/d$), put $\rho(U, V) := (\mathrm{id}_R \otimes Q[A, B])(\tau)$ and let $\Theta := S S^\dagger / \max(1, \|S^\dagger S\|_\infty)$ for $|s_j\rangle := \frac{1}{\sqrt{2}}(|0\rangle|V_j U\rangle + |1\rangle|U V_j\rangle)$. Then (using Bisio et al. 2010 via Lemma 2.1):*
$$
\mathbb{E}_{U, V}\operatorname{Tr}\!\big(\Theta\,\rho(U, V)\big)
\;\le\; \frac{1}{2} + \frac{\mu_V}{2} + \frac{r_B}{2 d^2} + \eta_{\mathrm{high}}
+ \sqrt{1 + \mu_V}\!\left(\sqrt{\Sigma_{\mathrm{pre}}} + \sqrt{\Sigma_{\mathrm{post\text{-}sing}}} + \sqrt{\Sigma_{\mathrm{mult}}}\right),
\tag{4.2}
$$
*where*
$$
\Sigma_{\mathrm{pre}} := \frac{2 q_1}{d^2},
\qquad
\Sigma_{\mathrm{post\text{-}sing}} := \frac{q_2}{d^2 - 1} + \frac{q_A + 1}{d^2}\!\left(1 + \frac{q_2 - 1}{d}\right),
$$
$$
\Sigma_{\mathrm{mult}} := \frac{6 q_2}{r_B}\!\left(1 + \frac{q_1 - 1}{d}\right) + \frac{16(q_B - 1)}{3 r_B}\!\left(1 + \frac{q_2 - 1}{d}\right) + \frac{816\,q_B^2}{r_B d^2}.
\tag{4.3}
$$
*Consequently, there exist absolute constants $c_2 \in (0, \frac{1}{32}]$ and $c_* > 0$ such that for **every** $d \ge 2$, **every** $\varepsilon \in [0, \frac{1}{2})$ ($\delta := \frac{1}{2} - \varepsilon$), and **every** $q_1, q_2, q_A \ge 0$, if a $B^{q_1} \to A^{q_A} \to B^{q_2}$ circuit achieves average-case trace distance $\le \varepsilon$ on the fixed probe $|+\rangle_C |\Phi_d^+\rangle_{RT}$ over uniform Haar mixed-unitary pairs $(r_A = 1, r_B)$ for **$r_B \in \{1, \lfloor c_2 \delta^2 d^2 \rfloor\}$** (when $c_2 \delta^2 d^2 < 1$, only $r_B = 1$ is needed; in particular, whenever $\operatorname{err}(Q; d) \le \varepsilon$), then*
$$
\big(q_1 + q_2 + \delta^2 q_A\big)\!\left(1 + \frac{\max(q_2 - 1, 0)}{d}\right) \;\ge\; c_*\,\delta^4 d^2.
\tag{4.4}
$$
*In particular:*
- **(Log-free total query lower bound):** $q_1 + q_2 + q_A \ge \frac{1}{2}\min\!\big\{c_*\,\delta^4 d^2,\; \sqrt{c_*}\,\delta^2 d^{3/2}\big\} = \Omega_\varepsilon(d^{3/2})$.
- **(Whenever $q_2 \le d$):** $q_1 + q_2 + \delta^2 q_A \ge \frac{c_*}{2}\,\delta^4 d^2$ unconditionally; hence **$q_1 + \delta^2 q_A \ge \frac{c_*}{2}\,\delta^4 d^2 - d = \Omega(\delta^4 d^2)$ whenever $\delta^4 d \ge 4/c_*$**.

*Proof.* Pad each of the three blocks causally to execute exactly $q_1, q_A, q_2$ calls on every run, and expand $\rho(U, V) = \mathbb{E}_{\mathbf{s}_B}[\rho^{(\mathbf{s}_B)}(U, V)]$ with $\mathbf{s}_B = (\mathbf{s}_{\mathrm{pre}}, \mathbf{s}_{\mathrm{post}}) \sim \mathrm{Unif}([r_B]^{q_1} \times [r_B]^{q_2})$. Because $r_A = 1$, $S_0^\dagger S_0 = S_1^\dagger S_1 = S^\dagger S = G_V$ identically.

Let $\mathcal{G}_{\mathrm{mult}} := \{\forall j \in [r_B],\; n_j(\mathbf{s}_B) \le \lfloor d/2\rfloor\}$ where $n_j := n_j^{\mathrm{pre}} + n_j^{\mathrm{post}}$. By union bound, $\Pr[\mathcal{G}_{\mathrm{mult}}^c] \le \eta_{\mathrm{high}}$. On $\mathcal{G}_{\mathrm{mult}}^c$, $\operatorname{Tr}(\Theta\rho^{(\mathbf{s}_B)}) \le 1$. On $\mathcal{G}_{\mathrm{mult}}$, use $\Theta \preceq S S^\dagger$:
- **Diagonal part:** $\frac{1}{2}\operatorname{Tr}(S_0 S_0^\dagger \rho_{00}) + \frac{1}{2}\operatorname{Tr}(S_1 S_1^\dagger \rho_{11}) \le \frac{1}{2}\|G_V\|_\infty \le \frac{1}{2} + \frac{1}{2}\|G_V - I\|_\infty$, expectation $\le \frac{1}{2} + \frac{\mu_V}{2}$.
- **Cross part:** $\Re\sum_{j=1}^{r_B}\langle V_j U|\rho_{01}^{(\mathbf{s}_B)}|U V_j\rangle$. Partition $[r_B]$ into four disjoint, exhaustive sets:
  1. **Unused ($\mathcal{J}_1 := \{j : n_j = 0\}$):** By Lemma 2.2 of [`04`](04-omega-d-unrestricted-lower-bound.md#lemma-2-2), total magnitude $\le \frac{r_B}{2 d^2}$.
  2. **Pre-only ($\mathcal{J}_2 := \{j : n_j^{\mathrm{pre}} \ge 1,\; n_j^{\mathrm{post}} = 0\}$):** For fixed $(\mathbf{s}_B, V_{\setminus j})$ and $j \in \mathcal{J}_2$, $V_j$ is called $n_j = n_j^{\mathrm{pre}}$ times strictly before $A^{q_A}$ and never after. Applying **Lemma 3.1 Eq. (3.3)** to $V_j$ (treating $A^{q_A} \to B^{q_2}$ composed with $\langle 0|_C(\cdot)|0\rangle_C$ as $\mathcal{D}_U$) and Lemma 2.1 gives $\mathbb{E}_{U, V_j}\langle V_j U|\rho_{00}^{(\mathbf{s}_B)}|V_j U\rangle \le F_{\mathrm{dSAR}}(n_j) \le \frac{n_j + 1}{d^2} \le \frac{2 n_j}{d^2}$. Summing over $j \in \mathcal{J}_2$ gives $\le \frac{2 q_1}{d^2} = \Sigma_{\mathrm{pre}}$; block-PSD Cauchy–Schwarz yields $\le \sqrt{1 + \mu_V}\sqrt{\Sigma_{\mathrm{pre}}}$.
  3. **Post-only singleton ($\mathcal{J}_3 := \{j : n_j^{\mathrm{pre}} = 0,\; n_j^{\mathrm{post}} = 1\}$):** Fix $\mathbf{s}_B$ and $V_{\mathrm{fix}} := \{V_j : j \notin \mathcal{J}_3\}$. Let $b_1 < \dots < b_s$ ($s := |\mathcal{J}_3| \le q_2$) be the post-block slots calling $\mathcal{J}_3$; their unitaries $V_{\mathrm{sing}}$ are i.i.d. $\mathrm{Haar}(SU(d))$ independent of $(U, V_{\mathrm{fix}})$, each called once strictly after $A^{q_A}$. Applying Lemma 2.1(2) of [`04`](04-omega-d-unrestricted-lower-bound.md#lemma-2-1) to each $V_{j'_{b_t}}$ (with $W = U$) and then **Lemma 4.1 (Reversible Coherent Shelving)** (trivial if $s = 0$) plus Lemma 2.1 gives
     $$
     \mathbb{E}_{U, V_{\mathrm{sing}}}\sum_{j \in \mathcal{J}_3}\langle U V_j|\rho_{11}^{(\mathbf{s}_B)}|U V_j\rangle
     \;\le\; \frac{s}{d^2 - 1} + \left(1 + \frac{\max(s - 1, 0)}{d}\right) F_{\mathrm{dSAR}}(q_A)
     \;\le\; \Sigma_{\mathrm{post\text{-}sing}}.
     $$
     Block-PSD Cauchy–Schwarz yields $\le \sqrt{1 + \mu_V}\sqrt{\Sigma_{\mathrm{post\text{-}sing}}}$.
  4. **Multi-call intersecting post-block ($\mathcal{J}_4 := \{j : 2 \le n_j \le \lfloor d/2\rfloor,\; n_j^{\mathrm{post}} \ge 1\}$):** For fixed $(\mathbf{s}_B, U, V_{\setminus j})$ and $j \in \mathcal{J}_4$, apply Lemma 3.2 of [`04`](04-omega-d-unrestricted-lower-bound.md#lemma-3-2) to $V_j$ on $\rho_{11}^{(\mathbf{s}_B)}$ with the singleton family $J = \{U\}$ ($|J| = 1, \|G_{U, J}\|_\infty = 1$):
     $$
     \mathbb{E}_{V_j}\langle U V_j|\rho_{11}^{(\mathbf{s}_B)}|U V_j\rangle \;\le\; 2 n_j \sum_{b \in B(j)}\mathbb{E}_{V_j}[\beta_b] + 2\,\frac{n_j^3 2^{n_j} n_j!}{d^2}.
     $$
     Sum over $j \in \mathcal{J}_4$, drop $\mathbf{1}_{\mathcal{G}_{\mathrm{mult}}} \le 1$, and take $\mathbb{E}$:
     - *Never-hit sum:* Since $q_B \le r_B / 4$, the exact Poisson–factorial calculation in Theorem 3.4 of [`04`](04-omega-d-unrestricted-lower-bound.md#theorem-3-4) yields $\le \frac{816\,q_B^2}{r_B d^2}$.
     - *Pre-block slots ($b \in [q_1]$):* Here $n_{j_b}^{\mathrm{post}} \ge 1 \implies n_{j_b} \ge 2$. Write $n_{j_b} = 1 + A' + B'$ where $A' := n_{j_b}^{\mathrm{pre},\setminus b}$ and $B' := n_{j_b}^{\mathrm{post}} \sim \mathrm{Bin}(q_2, 1/r_B)$ is independent of $(j_b, \mathbf{s}_{\mathrm{pre}})$. Since $\beta_b$ depends only on $(\mathbf{s}_{\mathrm{pre}, <b}, U, V)$:
       $$
       \mathbb{E}\big[(1 + A' + B')\mathbf{1}[B' \ge 1] \mid \mathbf{s}_{\mathrm{pre}, <b}\big]
       \;=\; \left(1 + \frac{q_1 - 1}{r_B}\right)\Pr[B' \ge 1] + \mathbb{E}[B']
       \;\le\; \frac{q_2}{r_B}\!\left(2 + \frac{q_1 - 1}{r_B}\right) \;\le\; \frac{9 q_2}{4 r_B}.
       $$
       Applying Lemma 3.3 of [`04`](04-omega-d-unrestricted-lower-bound.md#lemma-3-3) to the pre-block alone (formally appending one dummy unused call to $A$ after the pre-block to satisfy its $q_A \ge 1$ hypothesis) gives $X_{B, \mathrm{pre}} := \mathbb{E}\sum_{b=1}^{q_1}\beta_b \le \frac{1 + (q_1 - 1)/d}{1 - (q_1 - 1)/r_B} \le \frac{4}{3}(1 + \frac{q_1 - 1}{d})$, contributing $\le 2\cdot\frac{9 q_2}{4 r_B}\cdot\frac{4}{3}(1 + \frac{q_1 - 1}{d}) = \frac{6 q_2}{r_B}(1 + \frac{q_1 - 1}{d})$.
     - *Post-block slots ($b \in [q_2]$):* Conditioned on $(\mathbf{s}_{\mathrm{pre}}, \mathbf{s}_{\mathrm{post}, <b}, U, V)$, $\mathbb{E}[n_{j'_b} - 1 \mid \mathbf{s}_{<b}] = \frac{q_B - 1}{r_B}$ identically, so $\Pr[n_{j'_b} \ge 2 \mid \mathbf{s}_{<b}] \le \frac{q_B - 1}{r_B}$ and $\mathbb{E}[n_{j'_b}\mathbf{1}[n_{j'_b} \ge 2] \mid \mathbf{s}_{<b}] \le \frac{2(q_B - 1)}{r_B}$. Shelving *only* the global-singleton post-block slots ($\mathrm{Sing}_{\mathrm{post}} := \{b \in [q_2] : n_{j'_b} = 1\}$, conditioned on $V_{\mathrm{fix}}$) yields $\sum_{b \in \mathrm{Sing}_{\mathrm{post}}}\mathbb{E}_{V_{\mathrm{sing}}}[\beta_b] \le 1 + \frac{q_2 - 1}{d}$. Bootstrapping gives $X_{B, \mathrm{post}} \le \frac{1 + (q_2 - 1)/d}{1 - (q_B - 1)/r_B} \le \frac{4}{3}(1 + \frac{q_2 - 1}{d})$, contributing $\le 2\cdot\frac{2(q_B - 1)}{r_B}\cdot\frac{4}{3}(1 + \frac{q_2 - 1}{d}) = \frac{16(q_B - 1)}{3 r_B}(1 + \frac{q_2 - 1}{d})$.

     Block-PSD Cauchy–Schwarz yields $\le \sqrt{1 + \mu_V}\sqrt{\Sigma_{\mathrm{mult}}}$, proving (4.2).

**Deduction of (4.4).** Pick $c_2 \in (0, \frac{1}{32}]$ with $\frac{3}{2} C_{\mathrm{Gram}}(\sqrt{c_2} + c_2) \le \frac{1}{3}$, and set $c_* := \min(c_2/4000, 10^{-5})$. Using $r_B = 1$:
- If $q_A = 0$ or $q_1 + q_2 = 0$: by Lemma 2.2 of [`04`](04-omega-d-unrestricted-lower-bound.md#lemma-2-2), $\mathbb{E}_U\langle s_{UV}|\rho(V)|s_{UV}\rangle \le \frac{1}{d^2}$, so average $\mathrm{TD} \ge 1 - d^{-2} \ge \frac{3}{4} > \frac{1}{2}$ (impossible).
- If $q_2 = 0$: by Theorem 3.4(2), $q_1 + 1 \ge \delta^2 d^2$; if $\delta^2 d^2 \ge 2$ then $q_1 \ge \frac{1}{2}\delta^2 d^2 \ge c_*\delta^4 d^2$, else $c_*\delta^4 d^2 < 2 c_*\delta^2 < 1 \le q_1$.
- If $q_1 = 0$: symmetrically $q_A + 1 \ge \delta^2 d^2$, so $\delta^2 q_A \ge c_*\delta^4 d^2$.
- If $d \in \{2, 3\}$: $c_*\delta^4 d^2 \le 10^{-5}\cdot\frac{9}{16} < 1 \le q_B$.

Now assume $d \ge 4$ and $q_1, q_2, q_A \ge 1$, and suppose for contradiction $(q_B + \delta^2 q_A)(1 + \frac{q_2 - 1}{d}) < c_*\delta^4 d^2$. Since $q_B \ge 2$, $c_*\delta^4 d^2 > 2$, so $c_2\delta^2 d^2 > 2(c_2/c_*)\delta^{-2} \ge 32{,}000$. Set $r_B := \lfloor c_2 \delta^2 d^2\rfloor \ge \frac{1}{2} c_2 \delta^2 d^2$ (note $r_B \le d^2$); then $q_B/r_B \le \frac{2 c_*}{c_2}\delta^2 \le 0.0005\,\delta^2 \le \frac{1}{8000} < \frac{1}{4}$. Since $\mathbb{E}\operatorname{Tr}(\Theta\rho_{\mathrm{sw}}) \ge 1 - \mu_V$, (4.2) gives:
- $\frac{3}{2}\mu_V \le \frac{1}{3}\delta$ ($\sqrt{1 + \mu_V} \le \sqrt{10/9}$), $\frac{r_B}{2d^2} \le \frac{\delta}{128}$, $\eta_{\mathrm{high}} \le \frac{c_2}{2}\delta d^2 \frac{8000^{-k_*}}{k_*!} < 2 \times 10^{-13}\,\delta$ ($\forall d \ge 4$);
- $\Sigma_{\mathrm{pre}} \le 2 c_*\delta^4 \le 0.5 c_*\delta^2$, $\Sigma_{\mathrm{post\text{-}sing}} \le \frac{4}{3} c_*\delta^4 + 2 c_*\delta^2 \le \frac{7}{3} c_*\delta^2$;
- using $q_2(1 + \frac{q_1 - 1}{d}) \le q_B(1 + \frac{q_2}{d}) \le 2 q_B(1 + \frac{q_2 - 1}{d})$, $\Sigma_{\mathrm{mult}} \le \big(\frac{24 c_*}{c_2} + \frac{32 c_*}{3 c_2} + \frac{1632 c_*^2}{c_2}\delta^4\big)\delta^2 < 0.0087\,\delta^2$.

Thus $\mathbb{E}\mathrm{TD}(\rho, \rho_{\mathrm{sw}}) \ge \frac{1}{2} - \big(\frac{1}{3} + \frac{1}{128} + 10^{-12} + \sqrt{\frac{10}{9}}(\sqrt{0.5 c_*} + \sqrt{\frac{7}{3} c_*} + \sqrt{0.0087})\big)\delta > \frac{1}{2} - 0.45\,\delta > \varepsilon$, a contradiction. Finally, $q := q_1 + q_2 + q_A$ obeys $q(1 + q/d) \ge c_*\delta^4 d^2$, giving $q \ge \frac{2 c_*\delta^4 d^2}{1 + \sqrt{1 + 4 c_*\delta^4 d}} \ge \frac{1}{2}\min(c_*\delta^4 d^2, \sqrt{c_*}\,\delta^2 d^{3/2})$ (using $\sqrt{1 + x} \le 1 + \sqrt{x}$). $\square$

---

<a id="corollary-4-4"></a>
### 4.3 Corollaries 4.3 and 4.4: Depth-2 Parallel & Adaptive 2-Switch `QC-CC` ($L \le 2$)

**Corollary 4.3 (Depth-2 Parallel Simulators; ASB-21).** *Let $Q$ be any depth-2 parallel simulator $(A^{\otimes a_1} \otimes B^{\otimes b_1}) \to (A^{\otimes a_2} \otimes B^{\otimes b_2})$ (arbitrary entangled preparation, middle adaptive CPTP gate with unlimited memory, and final post-processing) achieving average-case trace distance $\le \varepsilon < \frac{1}{2}$ on $|+\rangle_C |\Phi_d^+\rangle_{RT}$ over uniform Haar mixed-unitary pairs $(1, r)$ and $(r, 1)$ with $r \in \{1, \lfloor c_2 \delta^2 d^2\rfloor\}$. Putting $q_A := a_1 + a_2$ and $q_B := b_1 + b_2$, **both** $(q_B + \delta^2 q_A)\big(1 + \frac{\max(b_2 - 1, 0)}{d}\big) \ge c_*\delta^4 d^2$ and $(q_A + \delta^2 q_B)\big(1 + \frac{\max(a_2 - 1, 0)}{d}\big) \ge c_*\delta^4 d^2$ hold. Hence $Q_\varepsilon^{\mathrm{depth\text{-}2}}(\mathcal{S}_d) = \Omega(\min\{\delta^4 d^2, \delta^2 d^{3/2}\})$, and whenever $\min(a_2, b_2) \le d$, $q_A + q_B \ge \frac{c_*}{2}\delta^4 d^2$.*

*Proof.* Disjoint-wire commutativity inside each layer writes $Q$ identically as a fixed $B^{b_1} \to A^{a_1 + a_2} \to B^{b_2}$ comb (since $A^{a_1}$ and $A^{a_2}$ are separated only by the oracle-free middle gate) and symmetrically as an $A^{a_1} \to B^{b_1 + b_2} \to A^{a_2}$ comb. Apply Theorem 4.2 to both. $\square$

**Corollary 4.4 (Adaptive 2-Switch `QC-CC`, $L \le 2$; ASB-21).** *Let $d \ge 2$ and $\varepsilon \in [0, \frac{1}{4})$, and set $\delta' := \frac{1}{4} - \varepsilon \in (0, \frac{1}{4}]$. Let $Q$ be **any** adaptive $2$-switch `QC-CC` circuit (every run executes either $B^* A^* B^*$ or $A^* B^* A^*$, with at most $q_A$ calls to $A$ and $q_B$ calls to $B$) achieving average-case trace distance $\le \varepsilon$ on fixed probe $|+\rangle_C|\Phi_d^+\rangle_{RT}$ over both $(r_A, r_B) = (1, r)$ and $(r, 1)$ uniform Haar mixed-unitary pairs for **$r \in \{1, \lfloor c_2 \delta'^2 d^2\rfloor\}$**. Then*
$$
q_A + q_B \;\ge\; \frac{1}{4}\min\!\Big\{c_*\,\delta'^4 d^2,\;\; \sqrt{c_*}\,\delta'^2 d^{3/2}\Big\} \;=\; \Omega_\varepsilon(d^{3/2}) \qquad (\text{log-free}).
$$
*(For $\varepsilon \in [\frac{1}{4}, \frac{1}{2})$, Corollary 3.5 of [`04-omega-d-unrestricted-lower-bound.md`](04-omega-d-unrestricted-lower-bound.md#corollary-3-5) gives $q_A + q_B = \Omega((\frac{1}{2} - \varepsilon)^3 d)$.)*

*Proof.* Split $Q = Q^{(BAB)} + Q^{(ABA)}$ by the initial instrument outcome deciding the first oracle called (merging $0$-call runs into $Q^{(BAB)}$). The branch probability $p := \operatorname{Tr}[(\mathrm{id}_R \otimes Q^{(BAB)}[A, B])(|+\rangle\langle +|_C \otimes \Pi^{\Phi^+}_{RT})] \in [0, 1]$ is independent of $(A, B)$. By $A \leftrightarrow B$ symmetry (which preserves $|+\rangle_C$), assume WLOG $p \ge \frac{1}{2}$. By the $r = 1$ ensemble, $q_A, q_B \ge 1$ (else error $\ge \frac{3}{4}$). For $d \in \{2, 3\}$ the bound is trivial ($< 1$). For $d \ge 4$, test on $(r_A = 1, r_B = \lfloor c_2 \delta'^2 d^2\rfloor)$ and causally pad $Q^{(BAB)}$ to $B^{q_B} \to A^{q_A} \to B^{q_B}$ ($q_1^{\mathrm{pad}} = q_2^{\mathrm{pad}} = q_B \ge 1$). Suppose $(2 q_B + \delta'^2 q_A)(1 + \frac{q_B - 1}{d}) < c_*\delta'^4 d^2$. Since Theorem 4.2 Eq. (4.2) does **not** require $\tau_R = I_R/d$, applying it to $\tilde\rho^{(BAB)} := p^{-1}\rho^{(BAB)}$ (started from $\tau^{(BAB)} := p^{-1}(\mathrm{id}_R \otimes \mathcal{I}_B)(|+\rangle\langle +|\otimes\Pi^{\Phi^+})$) and bounding $\operatorname{Tr}(\Theta\rho^{(ABA)}) \le 1 - p$ gives (with $p \ge \frac{1}{2}$):
$$
\mathbb{E}\mathrm{TD}(\rho, \rho_{\mathrm{sw}})
\;\ge\; (1 - \mu_V) - \Big[p\big(\tfrac{1}{2} + \tfrac{\mu_V}{2} + \mathrm{err}_{\mathrm{cross}}\big) + (1 - p)\Big]
\;\ge\; \frac{1}{4} - \left(\frac{3}{2}\mu_V + \mathrm{err}_{\mathrm{cross}}\right)
\;>\; \frac{1}{4} - 0.45\,\delta' \;>\; \varepsilon,
$$
contradiction (same constant check as Theorem 4.2 with $\delta'$ in place of $\delta$). Hence $q_{\mathrm{pad}} := 2q_B + q_A$ satisfies $q_{\mathrm{pad}}(1 + q_{\mathrm{pad}}/d) \ge c_*\delta'^4 d^2$, giving $q_A + q_B \ge \frac{1}{2}q_{\mathrm{pad}} \ge \frac{1}{4}\min(c_*\delta'^4 d^2, \sqrt{c_*}\,\delta'^2 d^{3/2})$. $\square$

---

<a id="proposition-4-5"></a>
### 4.4 Proposition 4.5 (Tightness of All Three Structural Boundaries at $L = 2$)

**Proposition 4.5 (Refutations & Sharpness at $L = 2$; ASB-21).**
1. *(Refutation of $q_A = \infty$ at $L = 2$):* *If $A \in \mathrm{CPTP}(\mathbb{C}^d)$ is revealed **classically** between $B^{q_1}$ and $B^{q_2}$, then **$(q_1 = 0, q_2 = 1)$** simulates $\mathcal{S}_d[A, B]$ **exactly** ($\varepsilon = 0$) for all $A, B \in \mathrm{CPTP}(\mathbb{C}^d)$.*
2. *(Sharpness of $\varepsilon < \frac{1}{4}$ in Corollary 4.4):* *An unflagged **3-query** adaptive 2-switch circuit (flipping a fair coin between $A \to B \to A$ and $B \to A \to B$ using a dummy Bell pair $|\Phi_d^+\rangle$) achieves exact trace distance $\frac{1}{4}(1 - \operatorname{Tr} J(A)^2) \le \frac{1}{4}(1 - 1/r) < \frac{1}{4}$ pointwise on $|+\rangle_C |\Phi_d^+\rangle_{RT}$ for **every** pair $(A, B)$ with $(r_A, r_B) \in \{(1, r), (r, 1)\}$ (where $J(\cdot)$ denotes the mixed-unitary slot).*
3. *(Sharpness of $L = 2$ vs. $L = 3$ on $\{(1, r), (r, 1)\}$):* *Consider the unflagged adaptive **3-switch** circuit that runs $k$ independent SWAP tests on pairs of Choi states $J(A)$ ($2k$ calls to $A$), executing exact $A \to B \to A$ ($L = 2$) if all $k$ accept and switching to exact $B \to A \to B$ ($L = 3$: $A^{2k} \to B \to A \to B$) if any rejects.*
   - **Orthonormal mixtures ($r \ge 2$, $\langle U_i | U_j \rangle = \delta_{ij}$):** *Taking $k := \lceil \log_{4/3}(1/(2\varepsilon)) \rceil$ (and $\lceil \log_{4/3}(1/(4\varepsilon))\rceil$ at $r = 2$) gives pointwise error $\le \varepsilon$ on $|+\rangle_C|\Phi_d^+\rangle_{RT}$ for all $d \ge 2, r \ge 2, \varepsilon \in (0, \frac{1}{2})$, using $O(\log(1/\varepsilon))$ queries.*
   - **Haar-random mixtures ($r \ge 2$, $U_1, \dots, U_r \stackrel{\mathrm{iid}}{\sim} \mathrm{Haar}(SU(d))$):** *Taking $k := \lceil \log_{8/7}(1/\varepsilon)\rceil = O(\log(1/\varepsilon))$ gives average error $\le \varepsilon$ whenever **$(r - 1)d^2 = \Omega(\log(1/\varepsilon))$** (specifically $r d^2 \ge 1500\ln(2/\varepsilon)$, covering every fixed $\varepsilon > 0$ at sufficiently large $d$, and in particular Corollary 4.4's regime $r = \lfloor c_2 \delta'^2 d^2\rfloor$). By contrast, at **fixed** $(d, r)$ as $\varepsilon \to 0$, near-collisions of i.i.d. Haar unitaries induce a **polynomial tail** — e.g. at $(d = 2, r = 2)$, $\mathbb{E}_{U_1, U_2}[\mathrm{TD}] = \frac{2}{\pi}\int_0^\pi (1 - \frac{\sin^2\theta}{4})^k \frac{\sin^4\theta}{4}\,d\theta \sim \frac{12}{\sqrt{\pi}}\,k^{-5/2}$, requiring $k = \Theta(\varepsilon^{-2/5})$ rather than $O(\log(1/\varepsilon))$ (and generally $k = \Omega(\varepsilon^{-2/((r-1)(d^2-1)+2)})$).*

*Proof.*
1. Extend a Stinespring isometry $W_A : T \to T E_A$ ($W_A|\psi\rangle = \sum_e (K_e|\psi\rangle)|e\rangle$) of the known channel $A$ to a unitary $U_A$ on $T E_A$ (initializing $E_A = |0\rangle$). Apply $U_A$ controlled on $|0\rangle_C$, execute the single call $B$ on $T$, apply $U_A$ controlled on $|1\rangle_C$, and trace out $E_A$. For every Kraus operator $L$ of $B$ and $|e\rangle \in E_A$, the effective operator is $|0\rangle\langle 0|_C \otimes L K_e + |1\rangle\langle 1|_C \otimes K_e L$, implementing $\mathcal{S}_d[A, B]$ identically.
2. In $A \to B \to A$, route a dummy Bell pair $D = |\Phi_d^+\rangle_{D_1 D_2}$ into the second call $A_2$ on $|0\rangle_C$ and into the first call $A_1$ on $|1\rangle_C$. When $A = \mathrm{Ad}_U$ is unitary, $D$ holds $|U\rangle$ on both branches ($\mathrm{TD} = 0$). When $A = \frac{1}{r}\sum_{i=1}^r \mathrm{Ad}_{U_i}$ and $B = \mathrm{Ad}_V$, on input $|+\rangle_C|\Phi_d^+\rangle_{RT}$ the diagonal blocks match $\rho_{\mathrm{sw}}$ identically, while tracing out $D$ on coin draws $(i_1, i_2) \in [r]^2$ gives inner product $\langle U_{i_1}|U_{i_2}\rangle = (G_U)_{i_1, i_2}$, so $\rho_{01} = \frac{1}{2r^2} S_0 G_U S_1^\dagger$ versus $\rho_{\mathrm{sw}, 01} = \frac{1}{2r} S_0 S_1^\dagger$. Writing polar decompositions $S_0 = W_0 G_U^{1/2}$ and $S_1 = W_1 G_U^{1/2}$ ($S_0^\dagger S_0 = S_1^\dagger S_1 = G_U$, eigenvalues $\lambda_k \in [0, r]$ summing to $r$, so $G_U - \frac{1}{r} G_U^2 \succeq 0$):
   $$
   \mathrm{TD}(\rho_{ABA}, \rho_{\mathrm{sw}})
   \;=\; \|\rho_{\mathrm{sw}, 01} - \rho_{01}\|_1
   \;=\; \frac{1}{2r}\sum_{k=1}^r \lambda_k\!\left(1 - \frac{\lambda_k}{r}\right)
   \;=\; \frac{1}{2}\!\left(1 - \frac{\operatorname{Tr}(G_U^2)}{r^2}\right)
   \;=\; \frac{1}{2}\big(1 - \operatorname{Tr} J(A)^2\big)
   \;\le\; \frac{1}{2}\!\left(1 - \frac{1}{r}\right).
   $$
   Mixing $50/50$ with $B \to A \to B$ gives $\mathrm{TD} = \frac{1}{4}(1 - \operatorname{Tr} J(A)^2) \le \frac{1}{4}(1 - 1/r) < \frac{1}{4}$ pointwise.
3. For pure unitary $A$, every SWAP test accepts with probability $1$ and $A \to B \to A$ incurs error $0$. For $A = \frac{1}{r}\sum_{i=1}^r \mathrm{Ad}_{U_i}$ ($r \ge 2$) and $B = \mathrm{Ad}_V$, let $P := \operatorname{Tr} J(A)^2$; each SWAP test accepts with probability $p_{\mathrm{acc}} = \frac{1 + P}{2}$, so by Part (2) the exact error conditioned on $(U_1, \dots, U_r)$ is $p_{\mathrm{acc}}^k \cdot \frac{1 - P}{2}$.
   - For **orthonormal** unitaries, $P = 1/r \le \frac{1}{2}$, so $p_{\mathrm{acc}} \le \frac{3}{4}$ and $\mathrm{TD} \le \frac{1}{2}(3/4)^k \le \varepsilon$ for $k = \lceil\log_{4/3}(1/(2\varepsilon))\rceil$ (at $r = 2$, $\frac{1-P}{2} = \frac{1}{4}$, so $\lceil\log_{4/3}(1/(4\varepsilon))\rceil$ suffices). *(Note: the smaller base-$2$ choice $k = \lceil\log_2(1/\varepsilon)\rceil$ fails, e.g. at $r = 2, \varepsilon = 0.01$ giving $k = 7$ and $\mathrm{TD} = \frac{1}{4}(3/4)^7 \approx 0.0334 > 0.01$.)*
   - For **Haar** unitaries, put $h(U) := \|J(A)\|_F = \sqrt{P}$. Since $\||u\rangle\langle u| - |v\rangle\langle v|\|_F = \sqrt{2(1 - |\langle u|v\rangle|^2)} \le \sqrt{2}\|u - v\|_2$, $h$ is $\sqrt{\frac{2}{rd}}$-Lipschitz on $(SU(d)^r, d_2)$, with $\mathbb{E}h \le \sqrt{\mathbb{E}P} = \sqrt{\frac{1}{d^2} + \frac{1 - d^{-2}}{r}} \le \sqrt{\frac{5}{8}}$ for all $r \ge 2, d \ge 2$. By Meckes concentration ([`04`](04-omega-d-unrestricted-lower-bound.md#lemma-2-3), Eq. (2.2), $c_M = \frac{1}{4}$), setting $t := \sqrt{\frac{3}{4}} - \sqrt{\frac{5}{8}} > 0.0754$ ($t^2/8 > 7.1\times 10^{-4}$), $\Pr[P \ge \frac{3}{4}] \le 2 e^{-7\times 10^{-4}\, r d^2}$. On $P < \frac{3}{4}$, $p_{\mathrm{acc}} < \frac{7}{8}$, so $\mathbb{E}[\mathrm{TD}] \le \frac{1}{2}(7/8)^k + \frac{1}{2}\Pr[P \ge \frac{3}{4}] \le \varepsilon$ when $k = \lceil\log_{8/7}(1/\varepsilon)\rceil$ and $r d^2 \ge 1500\ln(2/\varepsilon)$ (note $r \le 2(r - 1)$ for $r \ge 2$). At fixed $(d = 2, r = 2)$, writing $\frac{1}{2}\operatorname{Tr}(U_1^\dagger U_2) = \cos\theta$ ($\theta$ density $\frac{2}{\pi}\sin^2\theta\,d\theta$ on $[0, \pi]$, $1 - P = \frac{1}{2}\sin^2\theta$) yields $\mathbb{E}[\mathrm{TD}] = \frac{2}{\pi}\int_0^\pi (1 - \frac{\sin^2\theta}{4})^k \frac{\sin^4\theta}{4}\,d\theta$, which by Laplace's method near $\theta \in \{0, \pi\}$ evaluates asymptotically to $2\cdot\frac{2}{\pi}\cdot\frac{1}{4}\int_0^\infty e^{-k\theta^2/4}\theta^4\,d\theta = \frac{12}{\sqrt{\pi}}\,k^{-5/2}$. $\square$

### Asymmetric Exponent Comparison Across Alternation Bounds ($q_A = d^\alpha \implies q_B = \Omega(d^\beta)$)

| Regime | Unrestricted `QC-CC` ([`04`](04-omega-d-unrestricted-lower-bound.md)) | Fixed $L = 2$ & Depth-2 Parallel (Thm 4.2, Cor. 4.3) | Fixed $L = 1$ & Depth-1 Parallel (Thm 3.2) |
| --- | --- | --- | --- |
| $\alpha = 0$ ($q_A = O(1)$) | $2.000$ (log-free) | $2.000$ (log-free) | **$2.000$** ($\Theta(d^2/\sqrt{\varepsilon})$) |
| $\alpha = 0.25$ | $1.625$ ($\tilde\Omega$) | $1.625$ ($\tilde\Omega$) | **$2.000$** ($\Theta(d^2/\sqrt{\varepsilon})$) |
| $\alpha = 1/3$ | $1.500$ ($\tilde\Omega$) | **$1.500$ (log-free)** | **$2.000$** ($\Theta(d^2/\sqrt{\varepsilon})$) |
| $\alpha = 0.50$ | $1.250$ (log-free) | **$1.500$ (log-free)** | **$2.000$** ($\Theta(d^2/\sqrt{\varepsilon})$) |
| $\alpha = 0.75$ | $1.125$ (log-free) | **$1.500$ (log-free)** | **$2.000$** ($\Theta(d^2/\sqrt{\varepsilon})$) |
| $\alpha = 1.00$ | $1.000$ (log-free) | **$1.500$ (log-free)** | **$2.000$** ($\Theta(d^2/\sqrt{\varepsilon})$) |
| **symmetric ($q_A = q_B = d^\alpha$)** | $1.000$ (log-free) | **$1.500$ (log-free)** | **$2.000$** ($\Theta(d^2/\sqrt{\varepsilon})$) |

---

<a id="5-goldin-tightness-and-universal-single-switch-estimator"></a>
## 5. Goldin `SAME`/`DIFF` Tightness and the Universal $O(D/\delta^2)$ Single-Switch Estimator & Barrier (**ASB-22**)

In this section and [§6](#6-symplectic-goldin-and-omega-d-bounds), we write $D$ for the channel input/output dimension (matching [`01-sqrt-d-lower-bound.md`](01-sqrt-d-lower-bound.md) and setting $D = d + 1$ for `SYMPLECTIC-GOLDIN` below).

<a id="proposition-5-1"></a>
### 5.1 Proposition 5.1 (Exact Tightness of Goldin's `SAME`/`DIFF` Ensemble)

Recall Goldin's identical-channel ensembles $\mathsf{SAME}$ ($b_{\mathrm{DIFF}} = 0$) and $\mathsf{DIFF}$ ($b_{\mathrm{DIFF}} = 1$) on $\mathcal{H}_{\mathrm{In}} = \operatorname{Span}(|s\rangle) \oplus (\mathcal{H}([L]) \otimes \mathcal{H}([d_{\mathrm{blk}}]))$ of dimension $D = L d_{\mathrm{blk}} + 1$ ([`arXiv:2611.04573`](https://arxiv.org/abs/2611.04573), Def. 7.6; [`01-sqrt-d-lower-bound.md`](01-sqrt-d-lower-bound.md) §2). Tracing out the environment registers yields the reduced channel
$$
\Phi(|s\rangle\langle s|) = \frac{1}{2L}\sum_{x \in [L]} |x\rangle\langle x| \otimes (P_{x,0} + P_{x,1}),
\qquad
\Phi(|x, u\rangle\langle x', v|) = \delta_{xx'}\langle v|u\rangle\,|s\rangle\langle s|,
$$
$$
\Phi(|s\rangle\langle x, \phi_{x, b}|) = \frac{(-1)^{b \cdot b_{\mathrm{DIFF}}}}{\sqrt{2L}}\,|x, \phi_{x, b \oplus 1}\rangle\langle s|,
\qquad
\Phi(|s\rangle\langle x, \psi|) = 0 \quad (\psi \perp \phi_{x,0}, \phi_{x,1}),
$$
where $P_{x, b} := |\phi_{x, b}\rangle\langle\phi_{x, b}|$. At $d_{\mathrm{blk}} = 2$, writing $V_x := U_x J_\pm U_x^T \in U(2)$ with $J_+ = X$ (`COE(2)`) and $J_- = -iY$ (`CSE(2)`), Goldin's channel is literally the block-diagonal ($L$ blocks of size $2$) special case of `SYMPLECTIC-GOLDIN` ([§6](#6-symplectic-goldin-and-omega-d-bounds)): $\Phi(|s\rangle\langle x, i|) = \frac{1}{\sqrt{2L}}|x, V_x i\rangle\langle s|$.

**Proposition 5.1 (Non-Adaptive Unambiguous Zero-Error Algorithm for Goldin `SAME`/`DIFF`; ASB-22).** *For every $L \ge 1$, $d_{\mathrm{blk}} \ge 2$, and failure probability $\delta \in (0, 1)$, put $r := \lceil 2 d_{\mathrm{blk}}^2 \ln(2/\delta)\rceil$ and $q := \max\!\big\{8r,\; \lceil 4\sqrt{r L}\rceil + 1\big\}$. There exists a non-adaptive depth-1 parallel algorithm making $q$ queries to $\Phi$ that identifies $b_{\mathrm{DIFF}} \in \{0, 1\}$ with **zero false positives** (outputs `SAME`, `DIFF`, or `inconclusive`) and probability of `inconclusive` at most $\delta$:*
$$
q \;=\; O\!\Big(d_{\mathrm{blk}}\sqrt{L\log(1/\delta)} + d_{\mathrm{blk}}^2\log(1/\delta)\Big).
$$
*In particular, at Goldin's choice $d_{\mathrm{blk}} = 2$, $L = \lfloor(D - 1)/2\rfloor$,*
$$
q \;=\; O\!\Big(\sqrt{D\log(1/\delta)} + \log(1/\delta)\Big),
$$
*matching the $\Omega((1 - 2\varepsilon)\sqrt{D})$ adaptive lower bound of [`01-sqrt-d-lower-bound.md`](01-sqrt-d-lower-bound.md) (**ASB-02**/**ASB-03**) up to a constant factor at constant error.*

*Proof.*
1. On each independent query $t = 1, \dots, q$, prepare $|\gamma_{\mathrm{all}}\rangle \in \mathcal{H}_{\mathrm{In}} \otimes \mathcal{H}_F \otimes \mathcal{H}_{X_R} \otimes \mathcal{H}_{J_R}$:
   $$
   |\gamma_{\mathrm{all}}\rangle \;:=\; \frac{1}{\sqrt{2}}\,|s\rangle|0\rangle_F|0, 0\rangle_R + \frac{1}{\sqrt{2 L d_{\mathrm{blk}}}}\sum_{x \in [L]}\sum_{j=0}^{d_{\mathrm{blk}}-1} |x, j\rangle|1\rangle_F|x, j\rangle_R.
   $$
2. Apply $\Phi$ to $\mathrm{In}$ and execute the complete projective measurement $\{\Pi_x\}_{x \in [L]}$, where $\Pi_x := |x\rangle\langle x|_{\mathrm{In}}\otimes |0\rangle\langle 0|_F + |s\rangle\langle s|_{\mathrm{In}}\otimes |1\rangle\langle 1|_F \otimes |x\rangle\langle x|_{X_R}$. Every query yields a **uniformly random** index $x_t \in [L]$ (probability $1/L$ each, non-destructive across the starter–challenge cross block) together with the normalized $(2 d_{\mathrm{blk}})$-dimensional post-measurement state (keeping $\mathrm{In}_J$ if $F = 0$ and $J_R$ if $F = 1$):
   $$
   \hat\rho_{x_t} \;=\; \frac{1}{4}|0\rangle\langle 0|_F \otimes (P_{x_t, 0} + P_{x_t, 1}) + \frac{1}{2 d_{\mathrm{blk}}}|1\rangle\langle 1|_F \otimes I_{d_{\mathrm{blk}}}
   + \left(\frac{1}{2\sqrt{2 d_{\mathrm{blk}}}}\sum_{b=0}^1 (-1)^{b\cdot b_{\mathrm{DIFF}}}\,|0\rangle\langle 1|_F \otimes |\phi_{x_t, b\oplus 1}\rangle\langle\phi_{x_t, b}^*| + \text{h.c.}\right).
   $$
3. Greedily match disjoint colliding pairs $x_t = x_{t'} = x$. On each pair $\hat\rho_x \otimes \hat\rho_x$, project the two $d_{\mathrm{blk}}$-dimensional target registers onto $|\Phi_{d_{\mathrm{blk}}}^+\rangle = d_{\mathrm{blk}}^{-1/2}\sum_k |\phi_{x, k}, \phi_{x, k}^*\rangle$ and $(F_1, F_2)$ onto $\operatorname{span}\{|01\rangle, |10\rangle\}$. Since $\langle\Phi_{d_{\mathrm{blk}}}^+ | \phi_{x, b\oplus 1}, \phi_{x, b'}^*\rangle = d_{\mathrm{blk}}^{-1/2}\delta_{b', b\oplus 1}$ (so $b + b' \equiv 1 \pmod 2$), the subnormalized post-selected matrix on $\{|01\rangle, |10\rangle\}$ is identically rank $1$:
   $$
   \frac{1}{4 d_{\mathrm{blk}}^2}\begin{pmatrix} 1 & (-1)^{b_{\mathrm{DIFF}}} \\ (-1)^{b_{\mathrm{DIFF}}} & 1 \end{pmatrix}
   \;=\; \frac{1}{2 d_{\mathrm{blk}}^2}\,|\Psi^\pm\rangle\langle\Psi^\pm|
   $$
   ($|\Psi^+\rangle$ for `SAME`, $|\Psi^-\rangle$ for `DIFF` — zero false positives for every $L \ge 1, d_{\mathrm{blk}} \ge 2$). Measuring $\{|\Psi^+\rangle\langle\Psi^+|, |\Psi^-\rangle\langle\Psi^-|\}$ succeeds unambiguously with probability $\frac{1}{2 d_{\mathrm{blk}}^2}$ per colliding pair ($\frac{1}{8}$ at $d_{\mathrm{blk}} = 2$).
4. **Online-matching concentration:** Maintain the set $A_{t-1} \subseteq [L]$ of unmatched indices after query $t - 1$, and let $M_{t-1}$ be the number of disjoint matched pairs formed so far. For every $t > \lceil q/2 \rceil$, whenever $M_{t-1} < r$ we have $|A_{t-1}| = t - 1 - 2 M_{t-1} > q/2 - 2r \ge q/4$ (since $q \ge 8r$). If $q/4 \ge L$, this is impossible because $|A_{t-1}| \le L$, so $M_{t-1} \ge r$ deterministically. Otherwise $q/(4L) < 1$, and each of the $\lfloor q/2 \rfloor$ steps $t > \lceil q/2\rceil$ with $M_{t-1} < r$ produces a new match with probability $|A_{t-1}|/L > q/(4L)$. Thus $M_q$ stochastically dominates $\min\big(r, \mathrm{Bin}(\lfloor q/2\rfloor, q/(4L))\big)$, whose binomial mean satisfies $\mu := \lfloor q/2\rfloor \frac{q}{4L} \ge \frac{q - 1}{2}\frac{q}{4L} > \frac{(2\sqrt{rL})(4\sqrt{rL})}{4L} = 2r$ (since $q \ge \lceil 4\sqrt{rL}\rceil + 1$). By the multiplicative Chernoff bound ($\Pr[Z \le \mu/2] \le e^{-\mu/8}$), $\Pr[M_q < r] \le e^{-r/4} \le \delta/2$ (as $r \ge 8\ln(2/\delta)$). Given $M_q \ge r$, testing the first $r$ disjoint pairs yields `inconclusive` with probability $(1 - \frac{1}{2 d_{\mathrm{blk}}^2})^r \le e^{-r/(2 d_{\mathrm{blk}}^2)} \le \delta/2$. Union bound gives total inconclusive probability $\le \delta$. $\square$

*(Remark on general $(L, d_{\mathrm{blk}})$: An adaptive two-stage singlet protocol also solves Goldin's ensemble in $O(L\log(1/\delta))$ queries independent of $d_{\mathrm{blk}}$ — query $\Phi(|s\rangle\langle s|)$ $m = L + 2\lceil 16 L \ln(1/\delta)\rceil$ times to collect $\ge \lceil 16 L \ln(1/\delta)\rceil$ disjoint same-$x$ pairs, run the antisymmetric SWAP test on each to herald exact singlet $|\Psi^-_{P_x}\rangle$ w.p. $1/4$, and query $\frac{1}{\sqrt{2}}(|s\rangle_1|x,\Psi^-_{P_x}\rangle_{2R} + |x,\Psi^-_{P_x}\rangle_{1R}|s\rangle_2)$ with 2 parallel calls to succeed unambiguously w.p. $\frac{1}{4L}$. Combined with Proposition 5.1, every $(L, d_{\mathrm{blk}})$ with $D = L d_{\mathrm{blk}} + 1$ is solved in $O\big(\min(d_{\mathrm{blk}}\sqrt{L} + d_{\mathrm{blk}}^2,\, L)\log(1/\delta)\big) \le O(D^{2/3}\log(1/\delta))$ queries, worst case $d_{\mathrm{blk}} \sim D^{1/3}, L \sim D^{2/3}$.)*

---

<a id="theorem-5-2"></a>
### 5.2 Theorem 5.2, Lemma 5.3, and Corollary 5.4 (Universal $O(D/\delta^2)$ Single-Switch Estimator & Barrier)

**Theorem 5.2 (Universal Depth-1 Parallel Estimator for Switch Coherence $S_{01}$; ASB-22).** *Let $D \ge 2$, let $|\Psi\rangle_{C, \mathrm{In}, R} = \alpha|0\rangle_C|\psi_0\rangle_{\mathrm{In}, R} + \beta|1\rangle_C|\psi_1\rangle_{\mathrm{In}, R}$ be any pure bipartite switch input ($|\alpha|^2 + |\beta|^2 = 1$, arbitrary $\mathcal{H}_R$, even infinite-dimensional), and let $M \in \mathcal{L}(\mathcal{H}_{\mathrm{Out}} \otimes \mathcal{H}_R)$ be any contraction ($\|M\|_\infty \le 1$, not necessarily Hermitian). For arbitrary unknown $D$-dimensional CPTP channels $\Phi_1, \Phi_2$ (identical or distinct, possibly non-unital of full rank $D^2$), put $S_{01}[\Phi_1, \Phi_2] := \langle 0|_C \mathcal{S}_D[\Phi_1, \Phi_2](|\Psi\rangle\langle\Psi|)|1\rangle_C$. For any integers $q_1, q_2 \ge 1$, there exists a strictly non-adaptive depth-1 parallel algorithm making $q_1$ queries to $\Phi_1$ and $q_2$ queries to $\Phi_2$ and executing a single projective measurement outputting a real random variable $\hat\mu$ such that, for every pair $(\Phi_1, \Phi_2)$,*
$$
\mathbb{E}[\hat\mu \mid \Phi_1, \Phi_2] \;=\; \operatorname{Re}\operatorname{Tr}\!\big(M\, S_{01}[\Phi_1, \Phi_2]\big),
\qquad
\operatorname{Var}(\hat\mu \mid \Phi_1, \Phi_2) \;\le\; \frac{D^2}{2 q_1 q_2} + \frac{D}{4 q_1} + \frac{D}{4 q_2}.
\tag{5.1}
$$

*Proof.* First restrict $\mathcal{H}_R$ to the $(\le 2D)$-dimensional joint Schmidt support $P_R$ of $|\psi_0\rangle$ and $|\psi_1\rangle$, replacing $M \leftarrow (I_{\mathrm{Out}} \otimes P_R) M (I_{\mathrm{Out}} \otimes P_R)$ (which leaves $\operatorname{Tr}(M S_{01})$ unchanged and preserves $\|M\|_\infty \le 1$). If $\alpha\beta = 0$, then $S_{01} = 0$ identically and outputting $\hat\mu \equiv 0$ satisfies (5.1) with variance $0$. Assume henceforth $\alpha\beta \ne 0$; write $\alpha\beta^* = |\alpha\beta| e^{i\phi}$ and absorb $e^{i\phi}$ into $M$ (preserving $\|M\|_\infty \le 1$).

Introduce $R_{\mathrm{Bell}} \cong \mathbb{C}^D$ and the direct-sum reference space $\tilde{R} := (R \otimes |0\rangle_{\mathrm{tag}}) \oplus (R_{\mathrm{Bell}} \otimes |1\rangle_{\mathrm{tag}})$. Prepare
$$
|\tilde\Psi_1\rangle \;:=\; \frac{1}{\sqrt{2}}\big(|\psi_0\rangle_{\mathrm{In}, R}|0\rangle + |\Phi_D^+\rangle_{\mathrm{In}, R_{\mathrm{Bell}}}|1\rangle\big),
\qquad
|\tilde\Psi_2\rangle \;:=\; \frac{1}{\sqrt{2}}\big(|\psi_1\rangle_{\mathrm{In}, R}|0\rangle + |\Phi_D^+\rangle_{\mathrm{In}, R_{\mathrm{Bell}}}|1\rangle\big).
$$
Query $\Phi_1$ in parallel on $q_1$ copies of $|\tilde\Psi_1\rangle$ to obtain $\sigma_1^{\otimes q_1}$, and $\Phi_2$ in parallel on $q_2$ copies of $|\tilde\Psi_2\rangle$ to obtain $\sigma_2^{\otimes q_2}$ (if $\Phi_1 = \Phi_2 = \Phi$, this uses $q_1 + q_2$ parallel queries to $\Phi$ and preserves the exact product state $\sigma_1^{\otimes q_1} \otimes \sigma_2^{\otimes q_2}$). Writing $J_\ell[(i, j), (i', j')] := \langle j|\Phi_\ell(|i\rangle\langle i'|)|j'\rangle$ for the unnormalized Choi matrix ($\operatorname{Tr}_{\mathrm{out}} J_\ell = I_D$), the off-diagonal tag blocks are:
$$
\begin{aligned}
\langle j, r, 0 | \sigma_1 | k', j', 1 \rangle &= \frac{1}{2\sqrt{D}}\sum_{i=1}^D (\psi_0)_{i, r}\, J_1[(i, j), (j', k')], \\
\langle k, j, 1 | \sigma_2 | j', r', 0 \rangle &= \frac{1}{2\sqrt{D}}\sum_{i'=1}^D (\psi_1^*)_{i', r'}\, J_2[(j, k), (i', j')].
\end{aligned}
$$
Meanwhile, with Kraus decompositions $\Phi_1(\rho) = \sum_a K_a \rho K_a^\dagger$ and $\Phi_2(\rho) = \sum_b L_b \rho L_b^\dagger$ ($W_{a, b} = |0\rangle\langle 0|_C \otimes L_b K_a + |1\rangle\langle 1|_C \otimes K_a L_b$),
$$
\big(S_{01}[\Phi_1, \Phi_2]\big)_{(k, r), (k', r')} \;=\; \alpha\beta^* \sum_{i, i', j, j'} (\psi_0)_{i, r}(\psi_1^*)_{i', r'}\, J_1[(i, j), (j', k')]\, J_2[(j, k), (i', j')].
$$
Define the two-copy operator $A_M$ on $(\mathcal{H}_{\mathrm{Out}} \otimes \tilde{R})^{\otimes 2}$ and its Hermitization $B_M$ by
$$
A_M \;:=\; \sum_{k, k', j, j' \in [D]}\sum_{r, r'} M_{(k', r'), (k, r)}\,|k', j', 1;\; j', r', 0\rangle\langle j, r, 0;\; k, j, 1|,
\qquad
B_M \;:=\; \frac{A_M + A_M^\dagger}{2 D}.
$$
Up to wire reordering, $A_M = D\,\big(M_{(k', r'), (k, r)} \otimes |\Phi_D^+\rangle\langle\Phi_D^+|_{j', j}\big)$ maps $(\mathrm{tag}_1 = 0, \mathrm{tag}_2 = 1) \to (\mathrm{tag}_1 = 1, \mathrm{tag}_2 = 0)$, so $A_M^2 = 0$, $\|A_M\|_\infty = D\|M\|_\infty \le D$, and $\|B_M\|_\infty \le \frac{1}{2}$. Define the Hermitian U-statistic observable on $\sigma_1^{\otimes q_1} \otimes \sigma_2^{\otimes q_2}$ (measured in one shot in its eigenbasis):
$$
\hat\mu \;:=\; \frac{4 D^2 |\alpha\beta|}{q_1 q_2}\sum_{s=1}^{q_1}\sum_{t=1}^{q_2} (B_M)_{s, t}.
$$

1. **Unbiasedness:** With $e^{i\phi}$ absorbed into $M$, $\operatorname{Tr}(A_M(\sigma_1 \otimes \sigma_2)) = \frac{1}{4D|\alpha\beta|}\operatorname{Tr}(M S_{01})$, so $\mathbb{E}[\hat\mu] = 4 D|\alpha\beta|\operatorname{Re}\operatorname{Tr}(A_M(\sigma_1 \otimes \sigma_2)) = \operatorname{Re}\operatorname{Tr}(M S_{01})$.
2. **Pair variance $\mathbb{E}[B_M^2] \le \frac{1}{8 D^2}$:** Since $A_M^2 = 0$, $B_M^2 = \frac{1}{4D^2}(A_M^\dagger A_M + A_M A_M^\dagger)$. From $M^\dagger M \preceq I$,
   $$
   A_M^\dagger A_M \;\preceq\; D^2\,(\Pi_{\mathrm{tag}_1 = 0} \otimes \Pi_{\mathrm{tag}_2 = 1})\big(I_{r, k} \otimes |\Phi_D^+\rangle\langle\Phi_D^+|_{j_1, j_2}\big).
   $$
   Tracing out $r$ in $\sigma_1|_{\mathrm{tag}=0}$ gives $\frac{1}{2}\Phi_1(\rho_{\psi_0})$ ($\rho_{\psi_0} := \operatorname{Tr}_R|\psi_0\rangle\langle\psi_0|$), and tracing out the channel output $k$ in $\sigma_2|_{\mathrm{tag}=1}$ gives $\frac{1}{2}\frac{I_D}{D}$ by trace preservation of $\Phi_2$ (no unitality needed). Hence
   $$
   \operatorname{Tr}\!\big(A_M^\dagger A_M (\sigma_1 \otimes \sigma_2)\big) \;\le\; D^2\operatorname{Tr}\!\left(|\Phi_D^+\rangle\langle\Phi_D^+|\left(\frac{\Phi_1(\rho_{\psi_0})}{2} \otimes \frac{I_D}{2D}\right)\right) \;=\; \frac{1}{4}.
   $$
   Similarly, from $M M^\dagger \preceq I$, $A_M A_M^\dagger \preceq D^2(\Pi_{\mathrm{tag}_1=1} \otimes \Pi_{\mathrm{tag}_2=0})(I_{k', r'} \otimes |\Phi_D^+\rangle\langle\Phi_D^+|_{j'_1, j'_2})$; tracing out $k'$ in $\sigma_1|_{\mathrm{tag}=1}$ ($\frac{1}{2}\frac{I_D}{D}$ by TP of $\Phi_1$) and $r'$ in $\sigma_2|_{\mathrm{tag}=0}$ ($\frac{1}{2}\Phi_2(\rho_{\psi_1})$) yields $\operatorname{Tr}(A_M A_M^\dagger(\sigma_1 \otimes \sigma_2)) \le \frac{1}{4}$. Thus $\mathbb{E}[B_M^2] \le \frac{1/4 + 1/4}{4 D^2} = \frac{1}{8 D^2}$.
3. **3-copy covariance $\le \frac{1}{16 D^3}$:** Even though $(B_M)_{1, 1}$ and $(B_M)_{1, 2'}$ do not commute, because wires $2$ and $2'$ are distinct on the product state $\sigma_1 \otimes \sigma_2 \otimes \sigma_{2'}$, expanding $B_M = \sum_p E_p \otimes F_p$ gives exact factorization:
   $$
   \operatorname{Tr}\!\big((B_M)_{1, 1}(B_M)_{1, 2'}(\sigma_1 \otimes \sigma_2 \otimes \sigma_{2'})\big)
   \;=\; \sum_{p, q}\operatorname{Tr}_1(E_p E_q \sigma_1)\operatorname{Tr}_2(F_p \sigma_2)\operatorname{Tr}_{2'}(F_q \sigma_2)
   \;=\; \operatorname{Tr}_1(B_1^2 \sigma_1),
   $$
   where $B_1 := \operatorname{Tr}_2(B_M(I_1 \otimes \sigma_2)) = \frac{1}{2}(X_1 + X_1^\dagger)$ and $X_1 := \frac{1}{D}\operatorname{Tr}_2(A_M(I_1 \otimes \sigma_2))$ maps $\mathrm{tag}_1 = 0 \to \mathrm{tag}_1 = 1$ (so $X_1^2 = 0$ and $\|B_1\|_\infty = \frac{1}{2}\|X_1\|_\infty$). Entrywise, using $\Phi_2$'s Kraus operators $\{L_b\}$:
   $$
   (X_1)_{(k', j'), (j, r)} \;=\; \frac{1}{2 D^{3/2}}\sum_b \sum_{k, r'} M_{(k', r'), (k, r)} (L_b)_{k, j} \sum_{i'} (L_b^*)_{j', i'} (\psi_1^*)_{i', r'}.
   $$
   For any unit vectors $u_{(k', j')}, v_{(j, r)}$, define $(w_b)_{k', r'} := \sum_{j', i'} u_{k', j'}(L_b)_{j', i'}(\psi_1)_{i', r'}$ and $(z_b)_{k, r} := \sum_j (L_b)_{k, j} v_{j, r}$. By Cauchy–Schwarz over $b$ and $\|M\|_\infty \le 1$,
   $$
   \big|\langle u | X_1 | v \rangle\big| \;=\; \frac{1}{2 D^{3/2}}\left|\sum_b \langle w_b | M | z_b \rangle\right| \;\le\; \frac{1}{2 D^{3/2}}\sqrt{\sum_b \|w_b\|_2^2}\sqrt{\sum_b \|z_b\|_2^2}.
   $$
   By TP of $\Phi_2$ ($\sum_b L_b^\dagger L_b = I_D$), $\sum_b \|z_b\|_2^2 = 1$, and $\sum_b \|w_b\|_2^2 = \sum_{k'} \langle u_{k'}^* | \Phi_2(\rho_{\psi_1}) | u_{k'}^* \rangle \le \|\Phi_2(\rho_{\psi_1})\|_\infty \le 1$. Thus $\|X_1\|_\infty \le \frac{1}{2 D^{3/2}}$ and $\operatorname{Cov}(B_{1, 1}, B_{1, 2'}) \le \operatorname{Tr}_1(B_1^2 \sigma_1) \le \frac{1}{16 D^3}$. By the exact symmetric calculation using $\Phi_1$'s Kraus operators $\{K_a\}$ and $M^\dagger$, $\|X_2\|_\infty \le \frac{1}{2 D^{3/2}}$ and $\operatorname{Cov}(B_{1, 1}, B_{2, 1}) \le \operatorname{Tr}_2(B_2^2 \sigma_2) \le \frac{1}{16 D^3}$.
4. **Combine:** Disjoint pairs $(s, t), (s', t')$ ($s \ne s', t \ne t'$) are uncorrelated on $\sigma_1^{\otimes q_1} \otimes \sigma_2^{\otimes q_2}$. Using $4|\alpha\beta|^2 \le (|\alpha|^2 + |\beta|^2)^2 = 1$:
   $$
   \operatorname{Var}(\hat\mu \mid \Phi_1, \Phi_2)
   \;\le\; 16 D^4 |\alpha\beta|^2\!\left(\frac{1}{8 D^2 q_1 q_2} + \frac{q_2 - 1}{16 D^3 q_1 q_2} + \frac{q_1 - 1}{16 D^3 q_1 q_2}\right)
   \;\le\; \frac{D^2}{2 q_1 q_2} + \frac{D}{4 q_1} + \frac{D}{4 q_2}. \qquad \square
   $$

<a id="lemma-5-3"></a>
**Lemma 5.3 (Strictly Depth-1 Parallel Diagonal U-Statistic for $S_{00}$ and $S_{11}$).** *Let $O = O^\dagger \in \mathcal{L}(\mathcal{H}_{\mathrm{Out}} \otimes \mathcal{H}_R)$ satisfy $\|O\|_\infty \le 1$, and let $|\psi_0\rangle_{\mathrm{In}, R}$ be any pure state. For any $q_1, q_2 \ge 1$, querying $\Phi_1$ in parallel on $q_1$ copies of $|\psi_0\rangle$ (giving $\sigma_1^{\otimes q_1}$) and $\Phi_2$ in parallel on $q_2$ copies of $|\Phi_D^+\rangle_{\mathrm{In}, R_{\mathrm{Bell}}}$ (giving $\sigma_2^{\otimes q_2}$), and measuring the Hermitian U-statistic $\hat\mu_{00} := \frac{1}{q_1 q_2}\sum_{s=1}^{q_1}\sum_{t=1}^{q_2} (C_O)_{s, t}$ where*
$$
C_O \;:=\; D \sum_{k, k', j, j' \in [D]}\sum_{r, r'} O_{(k', r'), (k, r)}\,|j', r';\; k', j'\rangle\langle j, r;\; k, j|
\;=\; D^2\big(O_{(k', r'), (k, r)} \otimes |\Phi_D^+\rangle\langle\Phi_D^+|_{j', j}\big)
$$
*(up to wire reordering), yields an unbiased estimator of $\operatorname{Tr}\!\big(O\,(\Phi_2 \circ \Phi_1 \otimes \mathrm{id}_R)(|\psi_0\rangle\langle\psi_0|)\big)$ with*
$$
\operatorname{Var}(\hat\mu_{00} \mid \Phi_1, \Phi_2) \;\le\; \frac{D^2}{q_1 q_2} + \frac{1}{q_1} + \frac{D}{q_2}.
\tag{5.2}
$$
*Symmetrically (swapping $\Phi_1 \leftrightarrow \Phi_2$ and $|\psi_0\rangle \leftrightarrow |\psi_1\rangle$), an estimator $\hat\mu_{11}$ estimates $\operatorname{Tr}\!\big(O\,(\Phi_1 \circ \Phi_2 \otimes \mathrm{id}_R)(|\psi_1\rangle\langle\psi_1|)\big)$ with variance at most $\frac{D^2}{q_1 q_2} + \frac{D}{q_1} + \frac{1}{q_2}$.*

*Proof.* Since $(\sigma_2)_{(k, j), (k', j')} = \frac{1}{D} J_2[(j, k), (j', k')]$, $\operatorname{Tr}(C_O(\sigma_1 \otimes \sigma_2)) = \sum O_{(k', r'), (k, r)}(\sigma_1)_{(j, r), (j', r')} J_2[(j, k), (j', k')] = \operatorname{Tr}(O(\Phi_2 \circ \Phi_1 \otimes \mathrm{id}_R)(|\psi_0\rangle\langle\psi_0|))$. Moreover:
1. $C_O^2 = D^4(O^2 \otimes |\Phi_D^+\rangle\langle\Phi_D^+|) \preceq D^4(I_{k, r} \otimes |\Phi_D^+\rangle\langle\Phi_D^+|)$; using $\operatorname{Tr}_k \sigma_2 = I_D/D$ (TP of $\Phi_2$), $\mathbb{E}[C_O^2] \le D^4 \operatorname{Tr}(|\Phi_D^+\rangle\langle\Phi_D^+|(\Phi_1(\rho_{\psi_0})\otimes \frac{I_D}{D})) = D^2$.
2. $C_1 := \operatorname{Tr}_2(C_O(I_1 \otimes \sigma_2)) = (\Phi_2^\dagger \otimes \mathrm{id}_R)(O)$ obeys $\|C_1\|_\infty \le \|O\|_\infty \le 1$ (since $\Phi_2^\dagger$ is completely positive and unital), so $\operatorname{Tr}(C_1^2 \sigma_1) \le 1$.
3. Writing $\sigma_1 = \sum_\alpha |\phi_\alpha\rangle\langle\phi_\alpha|$ and defining $V|k, j\rangle := \sum_{r, \alpha}(\phi_\alpha)_{j, r}|k, r, \alpha\rangle$ gives $C_2 := \operatorname{Tr}_1(C_O(\sigma_1 \otimes I_2)) = D\,V^\dagger(O \otimes I_E)V$ with $V^\dagger V = I_k \otimes \Phi_1(\rho_{\psi_0})^T \preceq I$. Hence $C_2^2 \preceq D^2(I_k \otimes \Phi_1(\rho_{\psi_0})^T)$ and $\operatorname{Tr}(C_2^2 \sigma_2) \le D^2\operatorname{Tr}(\Phi_1(\rho_{\psi_0})^T \frac{I_D}{D}) = D$.

Summing diagonal ($q_1 q_2$), overlapping-$s$ ($q_1 q_2(q_2 - 1)$), and overlapping-$t$ ($q_1(q_1 - 1)q_2$) terms gives (5.2). $\square$

<a id="corollary-5-4"></a>
**Corollary 5.4 (No-Go Beyond $\Omega(D)$ for Single-Switch Binary Hypothesis Tests; ASB-22).** *Let $(\mathcal{E}_0, \mathcal{E}_1)$ be any two channel-pair distributions on $\mathbb{C}^D$ such that $\mathrm{TD}\!\big(\mathbb{E}_{\mathcal{E}_0}[\mathcal{S}_D[\Phi_1, \Phi_2](\rho)],\, \mathbb{E}_{\mathcal{E}_1}[\mathcal{S}_D[\Phi_1, \Phi_2](\rho)]\big) \ge \delta > 0$ for some fixed input $\rho_{C, \mathrm{In}, R}$ (by convexity, attained at a pure state $|\Psi\rangle = \alpha|0\rangle|\psi_0\rangle + \beta|1\rangle|\psi_1\rangle$). Then:*
1. *(General $\delta \in (0, 1]$ and arbitrary slack $\eta \in (0, \delta/2)$):* *Let $\{E, I - E\}$ be the optimal Helstrom POVM ($0 \preceq E \preceq I$), so $p(\Phi_1, \Phi_2) := \operatorname{Tr}(E\,\mathcal{S}_D[\Phi_1, \Phi_2](|\Psi\rangle\langle\Psi|)) = |\alpha|^2 \mu_{00} + |\beta|^2 \mu_{11} + \operatorname{Re}\operatorname{Tr}((2 E_{01}^\dagger) S_{01}) \in [0, 1]$ with $\|E_{00}\|_\infty, \|E_{11}\|_\infty, \|2 E_{01}^\dagger\|_\infty \le 1$. Running three independent depth-1 parallel blocks of $q_1 = q_2 = \lceil 4 D/\eta^2\rceil$ queries each for $\hat{p}_{00} := |\alpha|^2 \hat\mu_{00}$ (Lemma 5.3), $\hat{p}_{11} := |\beta|^2 \hat\mu_{11}$ (Lemma 5.3), and $\hat\mu$ (Theorem 5.2 with $M = 2 E_{01}^\dagger$), forming $\hat{p} := \mathrm{clip}_{[0, 1]}(\hat{p}_{00} + \hat{p}_{11} + \hat\mu)$, and outputting $1$ with probability $\hat{p}$ yields a strictly **depth-1 parallel** binary test with distinguishing bias $\mathbb{E}_{\mathcal{E}_0}[\hat{p}] - \mathbb{E}_{\mathcal{E}_1}[\hat{p}] \ge \delta - 2\eta$ using $6\lceil 4 D/\eta^2\rceil = O(D/\eta^2)$ total queries. Setting $\eta = \varepsilon$ rules out proving any $\omega_\varepsilon(D)$ lower bound on $Q_\varepsilon(\mathcal{S}_D)$ from a single-switch binary hypothesis test at **every** fixed $\varepsilon \in (0, \delta/2)$.* *(When $\delta < 1$ and $\varepsilon \to 0$, this upper bound scales as $O(D/\varepsilon^2)$.)*
2. *(Perfect single-switch tests, $\delta = 1$):* *When $\delta = 1$, $p(\Phi_1, \Phi_2) \in \{0, 1\}$ almost surely on $\operatorname{supp}(\mathcal{E}_0) \cup \operatorname{supp}(\mathcal{E}_1)$. Estimating $\hat{p}_{00}, \hat{p}_{11}, \hat\mu$ **inside each independent batch** — using $q_1 = q_2 = 8D$ for $\hat\mu$ ($\operatorname{Var} \le \frac{9}{128}$) together with either $q_1 = q_2 = 64D$ each for $\hat{p}_{00}, \hat{p}_{11}$ (**strictly depth-1 parallel**, total $272D$ queries/batch) or $m = 8$ sequential pairs each (**depth-2**, total $16D + 32$ queries/batch) — gives total conditional variance $\le \frac{9}{128} + \frac{1}{32} = \frac{13}{128}$ and per-batch threshold-$1/2$ error $\le \frac{13}{32} < \frac{1}{2}$ by Chebyshev's inequality. Taking majority vote (equivalently median against threshold $1/2$) over $K = O(\log(1/\varepsilon))$ independent batches distinguishes $\mathcal{E}_0$ and $\mathcal{E}_1$ with error $\le \varepsilon$ pointwise on $\operatorname{supp}(\mathcal{E}_0) \cup \operatorname{supp}(\mathcal{E}_1)$ using **$O(D\log(1/\varepsilon))$ strictly depth-1 parallel queries**.*
3. *(Positive byproduct — observable estimation on arbitrary mixed inputs):* *For any **mixed** input state $\rho_{C, \mathrm{In}, R}$ and any Hermitian contraction $O$ ($\|O\|_\infty \le 1$), **purify** $\rho_{C, \mathrm{In}, R}$ to a pure state $|\Psi\rangle_{C, \mathrm{In}, R R'}$ and replace $O \leftarrow O \otimes I_{R'}$ (preserving $\|O \otimes I_{R'}\|_\infty \le 1$; note convexity would not give low variance on a single sampled pure component). Applying Theorem 5.2 and Lemma 5.3 estimates $\operatorname{Tr}(O\,\mathcal{S}_D[\Phi_1, \Phi_2](\rho))$ to additive error $\delta$ (w.h.p.) in **$O(D/\delta^2)$ depth-1 parallel queries** — quadratically better in $D$ than full state simulation via dPBT ($O(D^2/\sqrt{\delta})$).*
4. *(Necessary ingredients for beating $\Omega(D)$):* *Every lower bound achieving $Q_\varepsilon(\mathcal{S}_D) = \Omega(D^\alpha)$ with $\alpha > 1$ must escape Corollary 5.4 via at least one of:* **(a)** *asymmetric single-slot budgets (at $q_1 = 1$, only the cross term $D^2/(2 q_1 q_2)$ drops to $O(1)$ at $q_2 = \Theta(D^2)$, while the single-slot term $D/(4 q_1)$ keeps Theorem 5.2's variance $\ge D/4$ even as $q_2 \to \infty$, preventing Corollary 5.4 from firing; cf. Theorem 4.2 of [`04`](04-omega-d-unrestricted-lower-bound.md#theorems-4-2-to-4-5)),* **(b)** *a **channel-dependent** verifier $M_{\Phi_1, \Phi_2}$ (such as Li's test effect $\Theta_{U, V}$ in [`04`](04-omega-d-unrestricted-lower-bound.md) and [§4](#4-log-free-omega-d32-for-2-switch-and-depth-2), which a simulator cannot hard-code into $B_M$), or* **(c)** *multiple switch calls.*

*Proof sketch of constants in (1)–(2).* Since $0 \preceq E \preceq I$, for any unit $u, v$ and phase $\theta$, $w_\pm := \frac{1}{\sqrt{2}}(|0\rangle u \pm e^{i\theta}|1\rangle v)$ obey $|\langle w_+ | E | w_+ \rangle - \langle w_- | E | w_- \rangle| = 2|\operatorname{Re}(e^{i\theta}\langle u|E_{01}|v\rangle)| \le 1$, so $\|2 E_{01}^\dagger\|_\infty \le 1$. For **(1)**, using $|\alpha|^4 + |\beta|^4 \le 1$ and $D + 1 \le \frac{3}{2} D$ ($D \ge 2$), the total conditional variance of $\hat{p}_{\mathrm{raw}} := \hat{p}_{00} + \hat{p}_{11} + \hat\mu$ at $q = \lceil 4 D/\eta^2\rceil$ is at most $\frac{3 D^2}{2 q^2} + \frac{2 D}{q} \le \frac{3\eta^4}{32} + \frac{\eta^2}{2} < \eta^2$. Because $p(\Phi_1, \Phi_2) \in [0, 1]$ pointwise and $\mathrm{clip}_{[0, 1]}$ is $1$-Lipschitz, $|\mathbb{E}[\hat{p} \mid \Phi_1, \Phi_2] - p(\Phi_1, \Phi_2)| \le \sqrt{\operatorname{Var}(\hat{p}_{\mathrm{raw}} \mid \Phi_1, \Phi_2)} \le \eta$ (surviving the law of total variance across mixtures $\mathcal{E}_0, \mathcal{E}_1$), so $\mathbb{E}_{\mathcal{E}_0}[\hat{p}] - \mathbb{E}_{\mathcal{E}_1}[\hat{p}] \ge \delta - 2\eta$. For **(2)**, $q_1 = q_2 = 8D$ gives $\operatorname{Var}(\hat\mu) \le \frac{1}{128} + \frac{1}{16} = \frac{9}{128}$; for $\hat{p}_{00} + \hat{p}_{11}$, $q = 64D$ parallel adds $\le (|\alpha|^4 + |\beta|^4)(\frac{1}{4096} + \frac{3}{128}) < \frac{1}{32}$, while $m = 8$ sequential pairs each add $\le \frac{|\alpha|^4 + |\beta|^4}{4m} \le \frac{1}{32}$; Chebyshev gives $\Pr[|\hat{p}_{\mathrm{raw}} - p| \ge \frac{1}{2} \mid \Phi_1, \Phi_2] \le 4\cdot\frac{13}{128} = \frac{13}{32} < \frac{1}{2}$, and Hoeffding's inequality over $K = \lceil \frac{2}{(3/32)^2}\ln(1/\varepsilon)\rceil$ batches finishes the proof. $\square$

---

<a id="6-symplectic-goldin-and-omega-d-bounds"></a>
## 6. The `SYMPLECTIC-GOLDIN` Family and $\Omega(D)$ Parallel, Offline-Parallel, and Incoherent Bounds (**ASB-22**)

Removing Goldin's classical $L$-block partition yields a maximally symmetric, $U(d)$-covariant channel family on $\mathcal{H}_{\mathrm{In}} := \operatorname{Span}(|s\rangle) \oplus \mathbb{C}^d$ of dimension $D := d + 1$ ($d \ge 2$). For any $V \in U(d)$, define the Stinespring isometry $V_{\Phi_V} : \mathbb{C}^{d+1} \to \mathbb{C}^{d+1} \otimes \mathbb{C}^d_E$ (Kraus rank $d$):
$$
V_{\Phi_V}|s\rangle \;:=\; \frac{1}{\sqrt{d}}\sum_{a=1}^d (V|a\rangle)_{\mathrm{In}}|a\rangle_E,
\qquad
V_{\Phi_V}|a\rangle \;:=\; |s\rangle_{\mathrm{In}}|a\rangle_E \qquad (a \in [d]),
$$
with Kraus operators $K_a = \frac{1}{\sqrt{d}}(V|a\rangle)\langle s| + |s\rangle\langle a|$ ($\sum_a K_a^\dagger K_a = I_{d+1}$). The induced CPTP channel decomposes as $\Phi_V = \Phi_{\mathrm{base}} + \frac{1}{\sqrt{d}}\Delta_V$, where:
$$
\begin{aligned}
\Phi_{\mathrm{base}}(|s\rangle\langle s|) &= \frac{I_d}{d}, &
\Phi_{\mathrm{base}}(|i\rangle\langle j|) &= \delta_{ij}|s\rangle\langle s|, &
\Phi_{\mathrm{base}}(|s\rangle\langle i|) &= \Phi_{\mathrm{base}}(|i\rangle\langle s|) = 0, \\
\Delta_V(|s\rangle\langle i|) &= (V|i\rangle)\langle s|, &
\Delta_V(|i\rangle\langle s|) &= |s\rangle(\langle i|V^\dagger), &
\Delta_V(|s\rangle\langle s|) &= \Delta_V(|i\rangle\langle j|) = 0.
\end{aligned}
$$

**Structural properties:**
1. **Entanglement-breaking reference & exact CP domination:** $\Phi_{\mathrm{base}}(\rho) = \langle s|\rho|s\rangle\frac{I_d}{d} + (1 - \langle s|\rho|s\rangle)|s\rangle\langle s|$. Putting $Z_s := |s\rangle\langle s| - I_d$, a **one-sided** conjugation flips the sign of $V$:
   $$
   \Phi_{-V} \;=\; \mathrm{Ad}_{Z_s} \circ \Phi_V \;=\; \Phi_V \circ \mathrm{Ad}_{Z_s},
   \qquad
   \mathrm{Ad}_{Z_s} \circ \Phi_{\mathrm{base}} \;=\; \Phi_{\mathrm{base}} \circ \mathrm{Ad}_{Z_s} \;=\; \Phi_{\mathrm{base}}
   $$
   *(note that two-sided conjugation cancels the two minus signs: $\mathrm{Ad}_{Z_s} \circ \Phi_V \circ \mathrm{Ad}_{Z_s} = +\Phi_V$)*. Since $\frac{1}{2}(\Phi_V + \Phi_{-V}) = \Phi_{\mathrm{base}}$, we have $0 \le_{\mathrm{CP}} \Phi_V \le_{\mathrm{CP}} 2\,\Phi_{\mathrm{base}}$ for all $V \in U(d)$, so $\operatorname{supp}(\mathcal{A}^{\Phi_V}(\rho_0)) \subseteq \operatorname{supp}(\mathcal{A}^{\Phi_{\mathrm{base}}}(\rho_0))$ for every adaptive circuit $\mathcal{A}$.
2. **Exact covariance:** For all $W_L, W_R \in U(d)$, $\mathrm{Ad}_{1 \oplus W_L} \circ \Phi_V \circ \mathrm{Ad}_{1 \oplus W_R^\dagger} = \Phi_{W_L V W_R^T}$.
3. **Exact switch evaluation on $|+\rangle_C |s\rangle$:** For any $U, V \in U(d)$, $\mathcal{S}_D[\Phi_U, \Phi_V](|+\rangle\langle +|_C \otimes |s\rangle\langle s|) = \rho_C \otimes |s\rangle\langle s|$ with $\langle + | \rho_C | + \rangle = \frac{1}{2}\big(1 + \frac{1}{d}\operatorname{Re}\operatorname{Tr}(U^T V^\dagger)\big)$.
4. **Two-query composition:** $\Phi_V \circ \Phi_U(|s\rangle\langle s|) = |s\rangle\langle s|$, $\Phi_V \circ \Phi_U(|i\rangle\langle j|) = \delta_{ij}\frac{I_d}{d}$, and $\Phi_V \circ \Phi_U(|s\rangle\langle i|) = \frac{1}{d}|s\rangle(\langle i| U^T V^\dagger)$.

**Exact $\mathrm{TD}_{\mathrm{switch}} = 1$ variants:**
- **Two-channel Haar `SYMPLECTIC-GOLDIN` (any $D = d + 1 \ge 3$):** Sample $U \sim \mathrm{Haar}(U(d))$; $\mathsf{SAME}_2$ sets $(A, B) = (\Phi_{+U^T}, \Phi_U)$ ($p_+ = 1$), and $\mathsf{DIFF}_2$ sets $(A, B) = (\Phi_{-U^T}, \Phi_U)$ ($p_+ = 0$). Both $V_{\Phi_U}$ and $V_{\Phi_{\pm U^T}}$ use only a single controlled **forward** query to $U$ (since $V_{\Phi_{\pm U^T}}|s\rangle = \pm d^{-1/2}\sum_a |a\rangle_{\mathrm{In}}(U|a\rangle)_E$).
- **Identical-channel `COE(d)` vs. `CSE(d)` (even $d = 2M$):** Sample $U \sim \mathrm{Haar}(U(d))$, set $J_- := I_M \otimes \begin{pmatrix}0 & -1 \\ 1 & 0\end{pmatrix}$. $\mathsf{SAME}$ sets $V = U U^T \sim \mathrm{COE}(d)$ ($V^T = +V, p_+ = 1$); $\mathsf{DIFF}$ sets $V = U J_- U^T \sim \mathrm{CSE}(d)$ ($V^T = -V, p_+ = 0$). Exact 2-query parallel diamond distance is $\frac{2}{d^2}$ (and $\mathrm{TD} = \frac{1}{d^2}$ on $\sigma_V^{\otimes 2}$); sequential $\Phi_V^2$ has $\mathrm{TD} = \frac{1}{d}$ and **root** fidelity $1 - F_{\mathrm{root}}(\Phi_+^2, \Phi_-^2) = \frac{2}{d^2 + 1}$.
- **Combinatorial variants (`MATCHING-GOLDIN` & `PHASE-SAME`/`DIFF`):** For even $d$, `MATCHING-GOLDIN` draws a uniform fixed-point-free involution $\pi \in S_d$ with independent $\omega_e \sim \mathrm{Unif}(\mathbb{Z}_4)$ ($V_{b, a} = \omega_e$, $V_{a, b} = (-1)^{b_{\mathrm{DIFF}}}\omega_e$). For any $d \ge 2$, `PHASE-SAME`/`DIFF` draws $\binom{d}{2}$ independent phases $\omega_{\{x, y\}} \sim \mathrm{Unif}(U(1))$ with $\omega_{y, x} = \omega_{\{x, y\}}$, $\omega_{x, y} = (-1)^{b_{\mathrm{DIFF}}}\omega_{\{x, y\}}$ and $V_\Phi^{(\omega)}|s\rangle = \frac{1}{\sqrt{d(d-1)}}\sum_{x \ne y} \omega_{y, x}|y\rangle|x\rangle_E$, $V_\Phi^{(\omega)}|x\rangle = |s\rangle|x\rangle_E$. Both achieve $p_+ = 1$ vs. $0$ and 2-query parallel $\mathrm{TD} \le \frac{2}{d(d-1)}$.
- **Rank-$md$ bipartite generalization $\Phi_V^{(m, d)}$ ($D = m + d$, $d$ even):** $K_{j, a} := d^{-1/2}(V|a\rangle)_T\langle s_j| + m^{-1/2}|s_j\rangle_S\langle a|_T$ ($j \in [m], a \in [d]$) achieves Kraus rank $md = \Theta(D^2)$ and exact $\mathrm{TD}_{\mathrm{switch}} = 1$ on $|+\rangle_C|\Phi_m^+\rangle_{S, R}$ with $\mathrm{ctrl}_1\text{-}\mathrm{SWAP}(S, R)$; conjugating by $Q \sim \mathrm{Haar}(O(D))$ hides $S$ with switch bias $+\frac{m}{D} + \frac{|\operatorname{Tr} V|^2}{Dd}$ (`COE`) vs. $-\frac{m}{D}$ (`CSE`).

---

### 6.1 Three Auxiliary Lemmas

**Lemma 6.1 (Symmetric $\chi^2_{1/2}$ trace-distance bound).** *For density matrices $\rho, \sigma$ with $\operatorname{supp}(\rho) \subseteq \operatorname{supp}(\sigma)$,*
$$
\mathrm{TD}(\rho, \sigma) \;\le\; \frac{1}{2}\sqrt{\chi^2_{1/2}(\rho \| \sigma)},
\qquad
\chi^2_{1/2}(\rho \| \sigma) \;:=\; \operatorname{Tr}\!\big(\sigma^{-1/2}(\rho - \sigma)\sigma^{-1/2}(\rho - \sigma)\big),
$$
*where $\sigma^{-1/2}$ is the Moore–Penrose pseudoinverse.*

*Proof.* By three-term Schatten–Hölder ($\frac{1}{4} + \frac{1}{2} + \frac{1}{4} = 1$), $\|\rho - \sigma\|_1 = \|\sigma^{1/4}[\sigma^{-1/4}(\rho - \sigma)\sigma^{-1/4}]\sigma^{1/4}\|_1 \le \|\sigma^{1/4}\|_4^2 \|\sigma^{-1/4}(\rho - \sigma)\sigma^{-1/4}\|_2 = \sqrt{\operatorname{Tr}\sigma}\sqrt{\chi^2_{1/2}(\rho\|\sigma)}$. $\square$

**Lemma 6.2 (Unitary Weingarten $\ell^1$ identity via Jucys–Murphy elements).** *(Classic result of Jucys 1974; Collins–Matsumoto 2009; Novak 2010 [`arXiv:0811.3595`](https://arxiv.org/abs/0811.3595); Matsumoto–Novak 2013 [`arXiv:0905.1992`](https://arxiv.org/abs/0905.1992).) For all integers $1 \le k \le d$, the unitary Weingarten function $\mathrm{Wg}_d$ on $S_k$ satisfies $\operatorname{sgn}(\sigma)\,\mathrm{Wg}_d(\sigma) \ge 0$ for every $\sigma \in S_k$, and*
$$
\sum_{\sigma \in S_k} \big|\mathrm{Wg}_d(\sigma)\big| \;=\; \frac{1}{d_{(k)}}.
$$

*Proof.* In $\mathbb{C}[S_k]$, the Gram element $G_d := \sum_{\sigma \in S_k} d^{c(\sigma)}\sigma$ ($c(\sigma) :=$ cycle count of $\sigma$) admits the Jucys–Murphy factorization $G_d = d\prod_{m=2}^k (d + J_m)$ with $J_m := \sum_{i=1}^{m-1} (i\ m)$ (by induction on $k$: multiplying a permutation on $[m - 1]$ by $\mathrm{id}$ adds fixed point $m$ and $+1$ cycle; multiplying by $(i\ m)$ inserts $m$ into $i$'s cycle leaving $c$ unchanged). The Jucys–Murphy elements **pairwise commute**, $[J_m, J_{m'}] = 0$ (for $m < m'$, $J_m$ lives in $\mathbb{C}[S_{m'-1}]$ and $J_{m'}$ commutes with every element of $S_{m'-1}$ by conjugation), so inverting the product does not reverse its order. Since $\|J_m\|_{\ell^1(S_k)} = m - 1 \le k - 1 < d$, the Neumann series
$$
G_d^{-1} \;=\; d^{-k}\prod_{m=2}^k \sum_{r_m=0}^\infty \frac{(-1)^{r_m}}{d^{r_m}} J_m^{r_m}
$$
converges absolutely in the Banach algebra $\ell^1(S_k)$. Every term in $J_m^{r_m}$ is a product of $r_m$ transpositions (sign $(-1)^{r_m}$) with positive integer coefficient, so $(-1)^{r_m} J_m^{r_m}$ has strictly nonnegative $\operatorname{sgn}(\sigma)$-weighted coefficients. Because $\operatorname{sgn} : \mathbb{C}[S_k] \to \mathbb{C}$ is a continuous algebra homomorphism, $\operatorname{sgn}$-weighted nonnegativity is preserved under multiplication and limits in $\ell^1(S_k)$. Thus $\operatorname{sgn}(\sigma)\mathrm{Wg}_d(\sigma) \ge 0$, and applying $\operatorname{sgn}$ sends each $J_m \mapsto -(m - 1)$, yielding $\sum_{\sigma \in S_k}|\mathrm{Wg}_d(\sigma)| = \operatorname{sgn}(G_d^{-1}) = d^{-k}\prod_{m=2}^k (1 - \frac{m-1}{d})^{-1} = 1/d_{(k)}$. $\square$

**Lemma 6.3 (Partial-trace Frobenius inequality).** *For any operator $Q = [Q_{x, y}]_{x, y = 1}^{d_1}$ on $\mathbb{C}^{d_1} \otimes \mathcal{H}$, $\|\operatorname{Tr}_1(Q)\|_F \le \sqrt{d_1}\,\|Q\|_F$.*

*Proof.* $\|\sum_x Q_{xx}\|_F \le \sum_x \|Q_{xx}\|_F \le \sqrt{d_1 \sum_x \|Q_{xx}\|_F^2} \le \sqrt{d_1}\,\|Q\|_F$. $\square$

---

<a id="theorem-6-4"></a>
### 6.2 Theorem 6.4 (Tight $\Omega((1-2\varepsilon)D)$ Parallel Lower Bound on `SYMPLECTIC-GOLDIN`)

**Theorem 6.4 (Parallel Lower Bound on `SYMPLECTIC-GOLDIN`; ASB-22).** *Let $D = d + 1 \ge 3$ and $q_A, q_B \ge 0$ with $q := q_A + q_B \le 2d - 1$. Put $m := \lfloor q/2 \rfloor < d$ (so $q - m = \lceil q/2 \rceil \le d$ and $m(q - m) \le q^2/4 < d^2$). For two-channel Haar `SYMPLECTIC-GOLDIN` $(\Phi_{\pm U^T}, \Phi_U)$ with $U \sim \mathrm{Haar}(U(d))$,*
$$
\frac{1}{2}\Big\|\mathbb{E}_U\!\big[\Phi_U^{\otimes q_B} \otimes \Phi_{+U^T}^{\otimes q_A}\big] - \mathbb{E}_U\!\big[\Phi_U^{\otimes q_B} \otimes \Phi_{-U^T}^{\otimes q_A}\big]\Big\|_\diamond
\;\le\; \frac{\sqrt{m(q - m)}}{\sqrt{d^2 - m(q - m)}}
\;\le\; \frac{q}{\sqrt{4 d^2 - q^2}}.
\tag{6.1}
$$
*Consequently, any non-adaptive depth-1 parallel simulator (allowing arbitrary entangled probe across all $q$ query slots and reference $R$, arbitrary joint final POVM/recovery, and classical randomization over splits $(q_A, q_B)$ with $q_A + q_B \le q$) that approximates $\mathcal{S}_D[A, B]$ to per-input half trace distance $\varepsilon \in [0, \frac{1}{2})$ requires*
$$
q \;\ge\; \frac{2(1 - 2\varepsilon)}{\sqrt{1 + (1 - 2\varepsilon)^2}}\,(D - 1) \;=\; \Omega\!\big((1 - 2\varepsilon)\,D\big)
\tag{6.2}
$$
*total channel queries (matching Corollary 5.4's $O(D)$ parallel distinguisher).*

*Proof.* By the **one-sided** unitary symmetry $\Phi_{-U^T} = \mathrm{Ad}_{Z_s} \circ \Phi_{+U^T}$ and $\mathrm{Ad}_{Z_s} \circ \Phi_{\mathrm{base}} = \Phi_{\mathrm{base}}$, unitary invariance of the diamond norm gives
$$
\frac{1}{2}\big\|\mathbb{E}_U[\Phi_U^{\otimes q_B} \otimes \Phi_{-U^T}^{\otimes q_A}] - \Phi_{\mathrm{base}}^{\otimes q}\big\|_\diamond
\;=\; \frac{1}{2}\big\|\mathbb{E}_U[\Phi_U^{\otimes q_B} \otimes \Phi_{+U^T}^{\otimes q_A}] - \Phi_{\mathrm{base}}^{\otimes q}\big\|_\diamond.
$$
By the triangle inequality through $\Phi_{\mathrm{base}}^{\otimes q}$ and Lemma 6.1 (factor $2 \cdot \frac{1}{2} = 1$), it suffices to show $\chi^2_{1/2}(\bar\rho^+ \| \sigma) \le \frac{m(q - m)}{d^2 - m(q - m)}$ for every pure input $|\Psi\rangle_{1\dots q, R} = \sum_{A \subseteq [q]}\sum_{\vec{x} \in [d]^{A^c}} |s\rangle_A |\vec{x}\rangle_{A^c} |v_{A, \vec{x}}\rangle_R$ ($\sum \|v_{A, \vec{x}}\|_2^2 = 1$). (The case $m = 0$, i.e. $q \in \{0, 1\}$, gives $\bar\rho^+ = \sigma$ and $\chi^2_{1/2} = 0$ immediately since $\mathbb{E}_U[U] = 0$.)

Put $\gamma_A := \sum_{\vec{x}} |v_{A, \vec{x}}\rangle\langle v_{A, \vec{x}}|_R$ and $p_A := \operatorname{Tr}(\gamma_A)$ ($\sum_A p_A = 1$). Then
$$
\sigma \;:=\; (\Phi_{\mathrm{base}}^{\otimes q} \otimes \mathrm{id}_R)(|\Psi\rangle\langle\Psi|)
\;=\; \bigoplus_{A \subseteq [q]} \left(\frac{I_d}{d}\right)^{\otimes A} \otimes |s\rangle\langle s|^{\otimes A^c} \otimes \gamma_A.
$$
By $\Phi_V \le_{\mathrm{CP}} 2\,\Phi_{\mathrm{base}}$, $\operatorname{supp}(\bar\rho^+) \subseteq \operatorname{supp}(\sigma)$, and diagonal blocks $(\bar\rho^+)_{A, A} = \sigma_A$ cancel identically:
$$
\chi^2_{1/2}(\bar\rho^+ \| \sigma) \;=\; \sum_{\substack{A, B \subseteq [q] \\ A \ne B}} \big\|\sigma_A^{-1/4}(\bar\rho^+)_{A, B}\sigma_B^{-1/4}\big\|_F^2.
$$
Fix $A \ne B$, put $c := |A \cap B|$, and partition $A \setminus B = B_+ \sqcup A_+$ ($|B_+| = r_+, |A_+| = s_+$) and $B \setminus A = B_- \sqcup A_-$ ($|B_-| = r_-, |A_-| = s_-$) between $B$-slots $[q_B]$ and $A$-slots $\{q_B + 1, \dots, q\}$. By $U \mapsto e^{i\theta} U$, $(\bar\rho^+)_{A, B} = 0$ unless $r_+ + s_+ = r_- + s_- =: k$, which forces $1 \le k \le \lfloor q/2 \rfloor = m < d$ (so Lemma 6.2 applies on $S_k$).

The $I_d^{\otimes c}$ Frobenius norm ($d^{c/2}$) times the prefactors $d^{(c+k)/2} d^{-c - k}$ yields scalar factor $d^{-k/2}$. Expanding the $k$-th Haar moment via Weingarten calculus produces $\sum_{\pi, \tau \in S_k} \mathrm{Wg}_d(\pi\tau^{-1})\, O_{\pi, \tau}$, where $\pi$ matches left indices $(\vec{a}_B, \vec{j}_A) \leftrightarrow (\vec{b}_B, \vec{i}_A)$ and $\tau$ matches right indices $(\vec{j}_B, \vec{a}_A) \leftrightarrow (\vec{i}_B, \vec{b}_A)$:
- Under $\pi$: $m_1$ pairs $(B_+ \to B_-)$ give free output sums $a_x = b_{\pi(x)}$; $m_2 = r_+ - m_1$ pairs $(B_+ \to A_-)$ pin $a_x = i_{\pi(x)}$; $m_3 = r_- - m_1$ pairs $(A_+ \to B_-)$ pin $b_{\pi(x)} = j_x$; $m_4$ pairs $(A_+ \to A_-)$ tie $j_x = i_{\pi(x)}$.
- Under $\tau$: $n_1$ pairs $(A_+ \to A_-)$ give free output sums $a_y = b_{\tau(y)}$; $n_2 = s_+ - n_1$ pairs $(A_+ \to B_-)$ pin $a_y = i_{\tau(y)}$; $n_3 = s_- - n_1$ pairs $(B_+ \to A_-)$ pin $b_{\tau(y)} = j_y$; $n_4$ pairs $(B_+ \to B_-)$ tie $j_y = i_{\tau(y)}$.

Distinct $(\vec{a}_{\mathrm{free}}, \vec{i}_{\mathrm{pin}}, \vec{j}_{\mathrm{pin}})$ index orthonormal output basis elements $|\vec{a}_B, \vec{a}_A\rangle\langle\vec{b}_B, \vec{b}_A|$. Putting $(Q_A)_{\vec{x}, \vec{x}'} := \langle v_{A, \vec{x}}|\gamma_A^{-1/2}|v_{A, \vec{x}'}\rangle$ (so $\|Q_A\|_F^2 = \operatorname{Tr}(\gamma_A) = p_A$, using Moore–Penrose pseudoinverse) and similarly $Q_B$ ($\|Q_B\|_F^2 = p_B$), the sum over $(\vec{i}_{\mathrm{pin}}, \vec{j}_{\mathrm{pin}})$ (disjoint from tied indices, and summing over $(A \cup B)^c$) is an inner product of partial traces of $Q_A$ and $Q_B$ over $\vec{i}_{\mathrm{pin}}$ (dim $d^{m_2 + n_2}$) and $\vec{j}_{\mathrm{pin}}$ (dim $d^{m_3 + n_3}$). By Cauchy–Schwarz and Lemma 6.3,
$$
\|O_{\pi, \tau}\|_F^2 \;\le\; d^{m_1 + n_1}\cdot \sqrt{d^{m_2 + n_2} p_A}\cdot\sqrt{d^{m_3 + n_3} p_B} \;=\; d^k \sqrt{p_A p_B},
$$
using $2(m_1 + n_1) + (m_2 + n_2 + m_3 + n_3) = (r_+ + s_+) + (r_- + s_-) = 2k$. Multiplying by $d^{-k/2}$ cancels $d^{k/2}$. By Minkowski's inequality and Lemma 6.2:
$$
\big\|\sigma_A^{-1/4}(\bar\rho^+)_{A, B}\sigma_B^{-1/4}\big\|_F
\;\le\; \sum_{\pi, \tau \in S_k}\big|\mathrm{Wg}_d(\pi\tau^{-1})\big|\,(p_A p_B)^{1/4}
\;=\; \frac{k!}{d_{(k)}}\,(p_A p_B)^{1/4}.
$$

For each fixed $k \in \{1, \dots, m\}$, let $H_k$ be the symmetric adjacency matrix on $2^{[q]}$ with $(H_k)_{A, B} = 1$ iff $|A \setminus B| = |B \setminus A| = k$. On Hamming level $|A| = a$, every row sum of $H_k$ equals $\binom{a}{k}\binom{q - a}{k}$. For all $k \le a \le q - k - 1$, $\binom{a}{k}\binom{q - a}{k} \le \binom{a+1}{k}\binom{q-a-1}{k} \iff (a+1)(q-a-k) \ge (a+1-k)(q-a) \iff k(q - 2a - 1) \ge 0 \iff a \le \frac{q-1}{2}$; thus the row sum is maximized at $a \in \{m, q - m\}$, giving
$$
\max_{0 \le a \le q} \binom{a}{k}\binom{q - a}{k} \;=\; \binom{m}{k}\binom{q - m}{k}
$$
*(which equals $\binom{m}{k}^2$ for even $q = 2m$, and $\binom{m}{k}\binom{m+1}{k} > \binom{m}{k}^2$ for odd $q = 2m + 1$ — replacing $m^2$ by $m(q - m)$ is essential for odd $q \ge 3$, since at $q = 3$ a $W$-state attains $\chi^2_{1/2} = \frac{2}{d^2} > \frac{1}{d^2 - 1}$!)*.

By Schur's test ($\sum_{A, B} (H_k)_{A, B}\sqrt{p_A p_B} \le \|H_k\|_\infty \sum_A p_A \le \binom{m}{k}\binom{q - m}{k}$) and monotonicity $0 < \frac{m - j}{d - j} \le \frac{m}{d}$ and $0 < \frac{q - m - j}{d - j} \le \frac{q - m}{d}$ for all $0 \le j \le m - 1$ (since $m < d$ and $q - m \le d$):
$$
\chi^2_{1/2}(\bar\rho^+ \| \sigma)
\;\le\; \sum_{k=1}^m \binom{m}{k}\binom{q - m}{k}\left(\frac{k!}{d_{(k)}}\right)^2
\;=\; \sum_{k=1}^m \frac{m_{(k)}(q - m)_{(k)}}{(d_{(k)})^2}
\;\le\; \sum_{k=1}^m \left(\frac{m(q - m)}{d^2}\right)^k
\;\le\; \frac{m(q - m)}{d^2 - m(q - m)}
\;\le\; \frac{q^2}{4 d^2 - q^2}
$$
(where $\le$ holds also at $m = 0$). Taking square roots gives (6.1). For (6.2): by convexity of $\mathrm{TD}$, any classical randomization over splits $(q_A, q_B)$ with $q_A + q_B \le q$ obeys the same upper bound. If $q \ge 2d$, then (6.2) holds automatically since $\frac{2x}{\sqrt{1 + x^2}} \le \sqrt{2} < 2$ for $x = 1 - 2\varepsilon \in (0, 1]$; if $q \le 2d - 1$, then $\mathrm{TD}_{\mathrm{switch}} = 1$ forces $1 - 2\varepsilon \le \frac{q}{\sqrt{4 d^2 - q^2}}$, rearranging to (6.2). $\square$

*(Remarks: (i) Keeping only odd $s_+ + s_- \ge 1$ in $\bar\rho^+ - \bar\rho^-$ sharpens the asymmetric parallel bound to $O(\sqrt{q_A q_B}/d)$ for $q_A + q_B \le d$. (ii) For identical channels `COE(d)` vs. `CSE(d)` on product copies $\sigma_V^{\otimes q}$, $\chi^2_{1/2}(\mathbb{E}[\sigma_V^{\otimes q}] \| \sigma_{\mathrm{base}}^{\otimes q}) = \mathbb{E}_{V_1, V_2}\big[(1 + \frac{\operatorname{Re}\operatorname{Tr}(V_2^\dagger V_1)}{d})^q\big] - 1 = O(q^2/d^2)$ likewise yields $q = \Omega(D)$.)*

---

<a id="theorem-6-5"></a>
### 6.3 Theorem 6.5 (Single-Slot Offline-Parallel $\Omega(D)$ Bound on `SYMPLECTIC-GOLDIN`)

**Theorem 6.5 (Single-Slot Offline-Parallel `SYMPLECTIC-GOLDIN` Bound; ASB-22).** *For $D = d + 1 \ge 3$ and any $1 \le q_B \le 2d - 2$, write $r := \frac{q_B - 1}{2(d - 1)} \in [0, 1)$. For any pure probe $|\Psi\rangle_{1\dots q_B, R}$ and arbitrary CPTP recovery $\mathcal{G}$ (WLOG a unitary $G$ via Stinespring dilation into $R$), letting $\rho_U := (\Phi_U^{\otimes q_B} \otimes \mathrm{id}_R)(|\Psi\rangle\langle\Psi|)$,*
$$
\mathrm{TD}\!\Big(\mathbb{E}_U\big[(\Phi_{+U^T} \otimes \mathrm{id})(G\rho_U G^\dagger)\big],\; \mathbb{E}_U\big[(\Phi_{-U^T} \otimes \mathrm{id})(G\rho_U G^\dagger)\big]\Big)
\;\le\; \frac{2\sqrt{q_B}}{d\,(1 - r^2)}.
\tag{6.3}
$$
*In particular, at $q_B = d = D - 1$ (valid for all $D \ge 3$, giving $r = \frac{1}{2}$), the distinguishing advantage is at most $\frac{8}{3\sqrt{d}} = O(D^{-1/2}) \to 0$ (and at $q_B = D$ for $D \ge 4$, still $O(D^{-1/2})$); thus achieving fixed switch error $\varepsilon \in [0, \frac{1}{2})$ on `SYMPLECTIC-GOLDIN` requires $q_B \ge (2 - o(1))D = \Omega(D)$ offline parallel calls to $B$.* *(Note: on worst-case channels — in fact already on unitary $B$ and Pauli $A$ — Theorems 2.4 and 3.2 strengthen this offline architecture to exact $\Theta(D^2/\sqrt{\varepsilon})$.)*

*Proof.* Set $\tilde\rho_U := G\rho_U G^\dagger$ and $\sigma := (\Phi_{\mathrm{base}}^{\otimes q_B} \otimes \mathrm{id}_R)(|\Psi\rangle\langle\Psi|)$. Since $\Phi_{+U^T} - \Phi_{-U^T} = \frac{2}{\sqrt{d}}\Delta_{U^T}$, $\mathbb{E}_U[(\Delta_{U^T} \otimes \mathrm{id})(\tilde\rho_U)] = Z + Z^\dagger$ where $Z := \sum_{a_0, i_0 = 1}^d |i_0\rangle\langle s| \otimes \langle s|_1 \mathbb{E}_U[U_{a_0 i_0}\tilde\rho_U]|a_0\rangle_1$ and $Z, Z^\dagger$ have orthogonal left and right supports ($\|Z + Z^\dagger\|_1 = 2\|Z\|_1$). By trace-norm duality over contractions $M = \sum_{i_0=1}^d |i_0\rangle \otimes M_{i_0}$ ($\sum_{i_0} M_{i_0}^\dagger M_{i_0} \preceq I$):
$$
\mathrm{TD} \;=\; \frac{2}{\sqrt{d}}\sup_{\|M\|_\infty \le 1}\left|\sum_{a_0, i_0 = 1}^d \operatorname{Tr}\!\big(A_{a_0, i_0}\, Y_{a_0, i_0}\big)\right|,
\qquad
A_{a_0, i_0} := G^\dagger(|a_0\rangle\langle s| \otimes M_{i_0}^\dagger)G,
\quad
Y_{a_0, i_0} := \mathbb{E}_U[U_{a_0 i_0}\,\rho_U].
$$
Because $0 \preceq \rho_U \preceq 2^{q_B}\sigma$, we have $Y_{a_0, i_0} = Y_{a_0, i_0}\sigma^{-1/2}\sigma^{1/2}$. Applying Frobenius Cauchy–Schwarz to $\operatorname{Tr}\!\big((\sigma^{1/2} A_{a_0, i_0})(Y_{a_0, i_0}\sigma^{-1/2})\big)$ and using $\sum_{a_0, i_0} A_{a_0, i_0} A_{a_0, i_0}^\dagger = G^\dagger(I_d \otimes \sum_{i_0} M_{i_0}^\dagger M_{i_0})G \preceq I$ yields
$$
\mathrm{TD} \;\le\; \frac{2}{\sqrt{d}}\sqrt{\mathrm{yp}_{q_B}},
\qquad
\mathrm{yp}_{q_B} \;:=\; \sum_{a_0, i_0 = 1}^d \operatorname{Tr}\!\big(\sigma^{-1} Y_{a_0, i_0}^\dagger Y_{a_0, i_0}\big)
\;=\; \sum_{A, B \subseteq [q_B]}\sum_{a_0, i_0 = 1}^d \big\|(Y_{a_0, i_0})_{A, B}\,\sigma_B^{-1/2}\big\|_F^2.
$$
By $U(1)$ phase invariance ($U \mapsto e^{i\theta} U$), $(Y_{a_0, i_0})_{A, B} = 0$ unless $|B \setminus A| = |A \setminus B| + 1 =: k + 1$, where $2k + 1 \le q_B \le 2d - 2 \implies k + 1 \le d - 1 < d$. Expanding the $(k + 1)$-th Haar moment via $\mathrm{Wg}_d$ on $S_{k+1}$ yields terms $O_{\pi, \tau}^{(a_0, i_0)}$ with $\vec{a}' = (a_0, \vec{a})$ matched to $\vec{b}$ (all $k + 1$ indices free, factor $d^{k+1}$) and $\vec{j}' = (i_0, \vec{j})$ matched to $\vec{i}$. Factoring $V_B = \gamma_B^{1/2} U_B$ (partial isometry $U_B := \gamma_B^{-1/2} V_B$ with $U_B^\dagger U_B \preceq I$) and summing over $i_0 \in [d]$ gives $\sum_{a_0, i_0}\|O_{\pi, \tau}^{(a_0, i_0)}\|_F^2 \le d^{k+1} p_A$. Combining with the scalar factor $d^{-2c - 2k - 1}\cdot d^{c + k + 1}\cdot d^c = d^{-k}$ ($c := |A \cap B|$), Minkowski's inequality in $\ell^2([d]^2; \mathrm{HS})$, and Lemma 6.2 gives
$$
\sum_{a_0, i_0 = 1}^d \big\|(Y_{a_0, i_0})_{A, B}\,\sigma_B^{-1/2}\big\|_F^2 \;\le\; d\left(\frac{(k + 1)!}{d_{(k+1)}}\right)^2 p_A.
$$
For fixed $A$ ($|A| = a$), there are $\binom{a}{k}\binom{q_B - a}{k + 1}$ choices of $B$. Using $q_B - a \le q_B$, AM–GM $(a - j)(q_B - 1 - a - j) \le \big(\frac{q_B - 1}{2} - j\big)^2$, and $\frac{(q_B - 1)/2 - j}{d - 1 - j} \le r < 1$:
$$
\mathrm{yp}_{q_B}
\;\le\; \sum_A p_A \sum_{k=0}^{\lfloor(q_B - 1)/2\rfloor} d\cdot\frac{(k + 1) q_B \prod_{j=0}^{k-1}\big((q_B - 1)/2 - j\big)^2}{d^2 \prod_{j=0}^{k-1}(d - 1 - j)^2}
\;\le\; \frac{q_B}{d}\sum_{k=0}^\infty (k + 1) r^{2k}
\;=\; \frac{q_B}{d(1 - r^2)^2}. \qquad \square
$$

---

<a id="proposition-6-6"></a>
### 6.4 Proposition 6.6 (Ancilla-Free Incoherent Adaptive Scaling)

**Proposition 6.6 (Known-$V$ Incoherent Adaptive Lower Bound; ASB-22).** *Let $D = d + 1 \ge 3$ and $\varepsilon \in [0, \frac{1}{2})$. Any **ancilla-free incoherent adaptive** algorithm (feeding an unentangled state into each query, measuring immediately after each query, with arbitrary classical feed-forward across $q$ queries) that simulates $\mathcal{S}_D[A, B]$ to error $\le \varepsilon$ on two-channel `SYMPLECTIC-GOLDIN` $(\Phi_{\pm U^T}, \Phi_U)$ requires*
$$
q \;\ge\; \frac{(1 - 2\varepsilon)^2}{4}\,D \;=\; \Omega\!\big((1 - 2\varepsilon)^2 D\big)
$$
*queries — even when $U \in U(d)$ is **known** to the algorithm.*

*Proof.* For any fixed $V \in U(d)$ and pure unentangled input $|\psi\rangle = \sqrt{p}|s\rangle + \sqrt{1 - p}|w\rangle \in \mathbb{C}^{d+1}$ ($|w\rangle \in \mathbb{C}^d$ unit, $a := p/d$, $b := 1 - p$), set $|v\rangle := V|w\rangle$. On $\operatorname{Span}\{|v\rangle, |s\rangle\}$, $\Phi_{\pm V}(|\psi\rangle\langle\psi|)$ equals the rank-1 matrix $|\alpha_\pm\rangle\langle\alpha_\pm|$ with $|\alpha_\pm\rangle := \sqrt{a}|v\rangle \pm \sqrt{b}|s\rangle$, while $\Phi_{\mathrm{base}}(|\psi\rangle\langle\psi|)$ equals $\operatorname{diag}(a, b)$; on the orthogonal complement, all three agree with $\frac{p}{d}(I_d - |v\rangle\langle v|)$ of trace $1 - (a + b)$. Therefore:
- Exact root fidelity between $\Phi_V$ and $\Phi_{\mathrm{base}}$:
  $$
  F_{\mathrm{root}}\big(\Phi_V(|\psi\rangle\langle\psi|),\, \Phi_{\mathrm{base}}(|\psi\rangle\langle\psi|)\big)
  \;=\; 1 - (a + b) + \sqrt{a^2 + b^2} \;\ge\; 1 - \min(a, b) \;\ge\; 1 - \frac{1}{d + 1}
  $$
  *(and squared fidelity $F \ge 1 - 2\min(a, b) \ge 1 - \frac{2}{d + 1}$ — note that $1 - 2\min(a, b)$ is an inequality, not an equality, for $\Phi_V$ vs. $\Phi_{\mathrm{base}}$).*
- Exact root fidelity between $\Phi_{+V}$ and $\Phi_{-V}$:
  $$
  F_{\mathrm{root}}\big(\Phi_{+V}(|\psi\rangle\langle\psi|),\, \Phi_{-V}(|\psi\rangle\langle\psi|)\big)
  \;=\; 1 - (a + b) + |a - b| \;=\; 1 - 2\min(a, b) \;\ge\; 1 - \frac{2}{d + 1},
  $$
  since $\min(p/d, 1 - p)$ is maximized at $p = \frac{d}{d + 1}$ with value $\frac{1}{d + 1}$.

By joint concavity of $F_{\mathrm{root}}$, the same lower bound holds for mixed unentangled inputs, and by monotonicity under measurement every single-query outcome distribution pair $(P_t, Q_t)$ satisfies Bhattacharyya overlap $\sum_x \sqrt{P_t(x) Q_t(x)} \ge 1 - \frac{2}{d + 1}$ (when querying slot $A = \Phi_{\pm U^T}$; and $= 1$ when querying slot $B = \Phi_U$). By induction on the adaptive classical transcript tree, the squared Hellinger distance $H^2(P, Q) := 1 - \sum_x \sqrt{P(x) Q(x)}$ obeys $H^2(P^{\mathrm{tree}}, Q^{\mathrm{tree}}) \le 1 - (1 - \frac{2}{d+1})^q \le \frac{2q}{d + 1}$. Hence
$$
1 - 2\varepsilon \;\le\; \mathrm{TD}(P^{\mathrm{tree}}, Q^{\mathrm{tree}}) \;\le\; \sqrt{2 H^2(P^{\mathrm{tree}}, Q^{\mathrm{tree}})} \;\le\; \sqrt{\frac{4 q}{d + 1}},
$$
giving $q \ge \frac{(1 - 2\varepsilon)^2}{4}(d + 1) = \frac{(1 - 2\varepsilon)^2}{4} D$. $\square$

*Remark (fixed non-adaptive POVM for unknown Haar $V$):* Setting $p = \frac{1}{2}$ ($|\psi\rangle = \frac{1}{\sqrt{2}}(|s\rangle + |e_0\rangle)$) and measuring the single-copy POVM $E_{k, \pm} := \frac{d + 1}{2 d}|u_{k, \pm}\rangle\langle u_{k, \pm}|$ where $|u_{k, \pm}\rangle := \frac{1}{\sqrt{d + 1}}|s\rangle \pm \sqrt{\frac{d}{d + 1}}|e_k\rangle$ ($k \in [d]$; note $\sum_{k, \pm} E_{k, \pm} = I_{d+1}$) yields exact probabilities $p_V(k, \pm) = \frac{1}{2d}(1 \pm \operatorname{Re} V_{k, 0})$. Under **this fixed non-adaptive POVM**, pairwise replica covariance gives sample complexity $\Theta(D^{3/2})$ for `COE(d)` vs. $\Phi_{\mathrm{base}}$ and $\Theta(D^2)$ for `COE(d)` vs. `CSE(d)` (via $V_{0, 0} = 0$ vs. $\mathbb{E}|V_{0, 0}|^2 = \frac{2}{d + 1}$). Extending these unknown-$V$ exponents beyond $\Omega((1 - 2\varepsilon)^2 D)$ to *arbitrary adaptive* incoherent algorithms remains open.
