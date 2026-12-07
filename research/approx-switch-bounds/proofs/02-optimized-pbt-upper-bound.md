# $O(d^2/\sqrt{\varepsilon})$ Query Upper Bound via Single-Slot Optimized Port-Based Teleportation

> **Status:** Analytical query-only upper bound combining published results on unitary estimation and deterministic port-based teleportation (dPBT), checked numerically on finite instances by [`checks/verify_all.py`](../checks/verify_all.py). **Not Lean-verified.** Original scratch origins: [`source-notes/2026-12-03-switch-program-precision.md`](../source-notes/2026-12-03-switch-program-precision.md) and [`source-notes/2026-12-04-sequential-random-dilation-screen.md`](../source-notes/2026-12-04-sequential-random-dilation-screen.md).

## 1. Optimized Deterministic PBT Accuracy

Let $d \ge 2$ and $\varepsilon \in (0, 1]$. Define

$$a_d \;:=\; \pi\,\frac{(d-1)^2(3d-2)}{d} \;=\; \Theta(d^2), \qquad n(d, \varepsilon) \;:=\; \max\!\left\{2d(d-1),\; \left\lceil a_d\sqrt{\frac{2}{\varepsilon}} \right\rceil\right\}.$$

**Lemma (Explicit dPBT Diamond-Norm Bound).** *With $N = n(d, \varepsilon) + 1 = O(d^2/\sqrt{\varepsilon})$ ports of local dimension $d$, there exists a covariant deterministic port-based teleportation protocol inducing the channel $T_N : \mathcal L(\mathbb C^d) \to \mathcal L(\mathbb C^d)$ with*

$$\frac{1}{2}\|T_N - \mathrm{id}_d\|_\diamond \;\le\; \varepsilon.$$

*Proof.*
1. By **Yang–Renner–Chiribella** ([arXiv:2007.10363](https://arxiv.org/abs/2007.10363), Theorem 2, Eq. (5), and Appendix B Eqs. (B1)–(B2)), for every $n \ge 2d(d-1)$ there exists an $n$-call parallel unitary-estimation measure-and-operate protocol $\mathcal E_{\mathrm{mo}, U}$ achieving $\frac{1}{2}\sup_{U \in \mathrm{SU}(d)} \|\operatorname{Ad}_U - \mathcal E_{\mathrm{mo}, U}\|_\diamond \le 2 a_d^2 / n^2$.
2. Evaluating on the maximally entangled state $|\Phi_d^+\rangle$ and measuring the target projector $|U\rangle\langle U| = (\operatorname{Ad}_U \otimes \mathrm{id})(|\Phi_d^+\rangle\langle\Phi_d^+|)$ yields entanglement infidelity
   $$1 - F_{\mathrm{ent}}(\operatorname{Ad}_U, \mathcal E_{\mathrm{mo}, U}) \;\le\; \frac{1}{2}\big\|J(\operatorname{Ad}_U) - J(\mathcal E_{\mathrm{mo}, U})\big\|_1 \;\le\; \frac{1}{2}\|\operatorname{Ad}_U - \mathcal E_{\mathrm{mo}, U}\|_\diamond \;\le\; \frac{2a_d^2}{n^2}$$
   (uniformly over $U$, hence also averaged over Haar measure).
3. By **Yoshida et al.** ([arXiv:2408.11902v3](https://arxiv.org/abs/2408.11902v3), Theorem 1), optimal entanglement fidelity of deterministic port-based teleportation with $N = n + 1$ ports equals the optimal entanglement fidelity of $n$-call unitary estimation on $\mathbb C^d$, so $1 - F_{\mathrm{ent}}(T_N) \le 2a_d^2 / n^2$.
4. By **Christandl et al.** ([arXiv:1809.10751](https://arxiv.org/abs/1809.10751), Proposition 1.7), for the optimal covariant deterministic PBT channel $T_N$ (which is depolarizing), $\frac{1}{2}\|T_N - \mathrm{id}_d\|_\diamond = 1 - F_{\mathrm{ent}}(T_N)$. Choosing $n = n(d, \varepsilon)$ gives $2a_d^2 / n^2 \le \varepsilon$. $\square$

---

## 2. Single-Slot Quantum-Switch Compilation (`N + 1` Queries)

**Theorem (Optimized Quantum-Switch Query Upper Bound).** *For arbitrary unknown $d$-dimensional quantum channels $A, B$ and any $\varepsilon \in (0, 1]$, an ordinary fixed-order quantum circuit making $N$ parallel offline calls to $B$ and $1$ online call to $A$—total query count*

$$N + 1 \;=\; n(d, \varepsilon) + 2 \;=\; O\!\left(\frac{d^2}{\sqrt{\varepsilon}}\right)$$

*—simulates the full control–target quantum switch $\mathcal S[A, B]$ within half diamond norm $\varepsilon$. (Improves Li [arXiv:2611.16229](https://arxiv.org/abs/2611.16229) §4.4's $O(d^2/\varepsilon)$ and avoids programming both slots.)*

*Proof (explicit Kraus & Stinespring verification).*
1. **Offline program preparation ($N$ calls to $B$):** Start from a pure optimized dPBT resource state $|\Psi\rangle_{A^N B^N}$ (with $N$ port registers $A_1,\dots,A_N$ held by Alice and $B_1,\dots,B_N$ held by Bob). Apply $B^{\otimes N}$ offline to $B^N$, obtaining the (generally mixed) program state
   $$\sigma_B \;:=\; (\mathrm{id}_{A^N} \otimes B^{\otimes N})\!\big(|\Psi\rangle\langle\Psi|\big) \;=\; \sum_{\vec\beta} |\phi_{\vec\beta}\rangle\langle\phi_{\vec\beta}|, \qquad |\phi_{\vec\beta}\rangle := \big(I_{A^N} \otimes K_{\beta_1} \otimes \cdots \otimes K_{\beta_N}\big)|\Psi\rangle,$$
   where $\{K_\beta\}$ are Kraus operators of $B$.
2. **Known unitary dilation of the recovery processor:** Let $U_P$ be a fixed unitary dilation of the known dPBT recovery (Alice's $N$-outcome POVM on input $X$ and $A^N$, followed by swapping Bob's port $B_i$ into $X$), acting on $X \otimes A^N B^N \otimes W$ (with fresh ancilla $|0\rangle_W$) and discarding an environment register $E_P$ (basis $\{|e\rangle\}$). Define $M_{\vec\beta, e} : \mathcal H_X \to \mathcal H_X$ by
   $$M_{\vec\beta, e} |\psi\rangle_X \;:=\; \langle e|_{E_P} U_P \big(|\psi\rangle_X \otimes |\phi_{\vec\beta}\rangle_{A^N B^N} \otimes |0\rangle_W\big).$$
   Because Alice's POVM acts only on $X A^N$, it commutes with $B^{\otimes N}$ on $B^N$; swapping port $B_i$ into $X$ and tracing the unused ports produces the exact channel $B \circ T_N$. Thus $\{M_{\vec\beta, e}\}_{\vec\beta, e}$ is a valid Kraus decomposition of $B \circ T_N$.
3. **Online coherent order control ($1$ call to $A$):** Given switch control $C$, target input $X$, any inaccessible reference $R$, and the single offline copy of $\sigma_B \otimes |0\rangle\langle 0|_W$:
   - Controlled on $C = 1$, apply $U_P$ to $(X, A^N B^N, W)$.
   - Apply the single online query $A$ (Kraus operators $\{A_\alpha\}$) to $X$.
   - Controlled on $C = 0$, apply $U_P$ to $(X, A^N B^N, W)$.
   - Discard $E_P$ (the private environment holding $\vec\beta$ was already discarded offline and is never touched online).

   Notice that on each fixed branch $(\alpha, \vec\beta, e)$—and for every reference-entangled input $|\chi\rangle_{CXR}$—the Kraus operator on $CX$ is
   $$|0\rangle\langle 0|_C \otimes M_{\vec\beta, e} A_\alpha \;+\; |1\rangle\langle 1|_C \otimes A_\alpha M_{\vec\beta, e}.$$
   Summing over $\alpha, \vec\beta, e$ yields the **exact** channel $\mathcal S[A, B \circ T_N]$ (since the quantum switch depends only on the input channels, not on the choice of Kraus representation / Stinespring dilation). This exact Choi-matrix equality is verified numerically on random non-unitary rank-2 channels for $d=2, N \in \{2, 3\}$ in `check_5` of [`checks/verify_all.py`](../checks/verify_all.py) (error $\le 3.42 \times 10^{-15}$).
4. **Slot-wise diamond-norm contraction:** Holding slot $A$ fixed, $\Phi \mapsto \mathcal S[A, \Phi]$ is a valid one-slot quantum superchannel (implementable with a controlled known unitary dilation of $A$ and one call to $\Phi$), hence contractive in diamond norm (as in Li [arXiv:2611.16229](https://arxiv.org/abs/2611.16229), §4.4):
   $$\frac{1}{2}\big\|\mathcal S[A, B] - \mathcal S[A, B \circ T_N]\big\|_\diamond \;\le\; \frac{1}{2}\big\|B - B \circ T_N\big\|_\diamond \;\le\; \frac{1}{2}\|T_N - \mathrm{id}_d\|_\diamond \;\le\; \varepsilon. \qquad \square$$

**Caveat:** This is strictly a **query-complexity** bound. Preparing the optimized dPBT resource state $|\Psi\rangle_{A^N B^N}$ and implementing the controlled dilation of $U_P$ are known input-independent operations whose gate complexity is uncharged. *(Explicit count note: comparing $N+1 \approx 3\pi\sqrt{2/\varepsilon}\,d^2$ against Li §4.4's two-slot Bell-pair baseline $2\lceil 2d(d-1)/\varepsilon\rceil \approx 4d^2/\varepsilon$, `N+1` already beats the baseline for all $d \in \{2,4,8,16\}$ at both $\varepsilon = 0.1$ and $\varepsilon = 0.01$—e.g., $31$ vs $80$ at $(d=2, \varepsilon=0.1)$ and $91$ vs $800$ at $(d=2, \varepsilon=0.01)$—and beats it for all large $d$ whenever $\varepsilon < (4/(3\pi\sqrt{2}))^2 \approx 0.090$; see `yrc_explicit_table` in [`evidence/validation.json`](../evidence/validation.json).)*

---

## 3. Sequential Random-Dilation Upper Bound

<a id="sequential-random-dilation-upper-bound"></a>

The same optimized dPBT lemma also improves the query complexity of simulating $m$ **sequential forward calls** to a single shared random Stinespring isometry $V : \mathcal H_A \to \mathcal H_B \otimes \mathcal H_E$ of an unknown channel $\Lambda : A \to B$ (input dimension $d_{\mathrm{in}} = \dim \mathcal H_A$), with arbitrary environment feedback allowed between calls:

**Proposition ($O(m^{3/2} d_{\mathrm{in}}^2 / \sqrt{\varepsilon})$ Forward-Isometry Simulation).** *For any $m \ge 1$ and $\varepsilon \in (0, 1]$, simulating $m$ adaptive forward calls to one shared random Stinespring isometry $V$ of $\Lambda$ within worst-case half trace distance $\varepsilon$ (over arbitrary interleaved testers retaining environments and reference registers) uses at most*

$$m \cdot \big(n(d_{\mathrm{in}}, \varepsilon/m) + 1\big) \;=\; O\!\left(\frac{m^{3/2}\, d_{\mathrm{in}}^2}{\sqrt{\varepsilon}}\right)$$

*ordinary parallel forward queries to $\Lambda$.*

*Proof sketch (details in [`source-notes/2026-12-04-sequential-random-dilation-screen.md`](../source-notes/2026-12-04-sequential-random-dilation-screen.md)).*
1. Allocate $m$ independent optimized dPBT resource blocks, each with $N = n(d_{\mathrm{in}}, \varepsilon/m) + 1 = O(d_{\mathrm{in}}^2 \sqrt{m/\varepsilon})$ ports of dimension $d_{\mathrm{in}}$.
2. Apply **Yoshida et al.'s exact parallel random-dilation superchannel** ([arXiv:2512.21260v2](https://arxiv.org/abs/2512.21260v2), Theorem 3) simultaneously to all $mN$ Bob port halves (keeping Alice's halves untouched as reference), consuming $mN$ ordinary forward calls to $\Lambda$. This outputs the exact mixture over a single shared random Stinespring isometry $V$ applied to all $mN$ Bob ports.
3. Condition on a fixed $V$. On online slot $k \in \{1,\dots,m\}$, run Alice's measurement and Bob's port selection on block $k$, outputting *both* the system $B$ and environment $E$ of the selected port while discarding unused ports. Because Alice's measurement commutes with $V^{\otimes N}$ on Bob's halves, slot $k$ implements $\mathcal V \circ T_N$ (where $\mathcal V(X) = V X V^\dagger$), with half-diamond error at most $\frac{1}{2}\|T_N - \mathrm{id}_{d_{\mathrm{in}}}\|_\diamond \le \varepsilon/m$.
4. Since the $m$ blocks are independent conditional on $V$, a standard $m$-step adaptive hybrid bounds the final half trace distance by $m(\varepsilon/m) = \varepsilon$ for every fixed $V$; averaging over $V$ preserves the bound by convexity. $\square$

*(Scope note: this supplies forward-isometry calls $\mathcal V$ only; Yoshida et al. Theorem 5's $O(m^2 d_{\mathrm{in}}^2/\varepsilon)$ provides sequential calls to a stronger unitary reflection completion.)*
