# $\Omega(\sqrt{D})$ ($\Omega(2^{n/2})$) Lower Bound for Approximate Quantum-Switch Simulation

> **Status:** Analytical refinement of Goldin ([arXiv:2611.04573](https://arxiv.org/abs/2611.04573), §7.2, Claim 4), independently audited against the preprint text and verified on finite instances by [`checks/verify_all.py`](../checks/verify_all.py). **Not Lean-verified.** Original scratch origin: [`source-notes/2026-12-03-goldin-overlap-scratch.md`](../source-notes/2026-12-03-goldin-overlap-scratch.md).

## 1. Main Statement

Let $\mathrm{TD}(\rho, \sigma) := \frac{1}{2}\|\rho - \sigma\|_1$ denote half trace distance. Fix $L \ge 1$ and $d \ge 2$, and consider Goldin's identical-channel ensembles $\mathsf{SAME}$ and $\mathsf{DIFF}$ on $\mathcal H_{\mathrm{In}} := \operatorname{Span}(|s\rangle) \oplus (\mathcal H([L]) \otimes \mathcal H([d]))$ of dimension $Ld + 1$ ([arXiv:2611.04573](https://arxiv.org/abs/2611.04573), Definition 7.6).

**Theorem (Refined `SAME`/`DIFF` Lower Bound).** *Let $\mathcal A^{(\cdot)}$ be any adaptive quantum oracle algorithm (arbitrary workspace, reference registers, and classical control) making at most $q \ge 1$ forward queries to a single fixed unknown channel drawn from $\mathsf{SAME}$ or $\mathsf{DIFF}$. Let $\rho_{\mathsf{SAME}}$ and $\rho_{\mathsf{DIFF}}$ be its final states averaged over the hidden Haar pairs. Then*

$$\mathrm{TD}(\rho_{\mathsf{SAME}}, \rho_{\mathsf{DIFF}}) \;\le\; 2\sqrt{\frac{q(q-1)}{L}} \;<\; \frac{2q}{\sqrt{L}}.$$

*In particular, $\rho_{\mathsf{SAME}} = \rho_{\mathsf{DIFF}}$ for $q = 1$, and achieving constant distinguishing advantage requires $q = \Omega(\sqrt{L})$ forward queries (improving Goldin Theorem 7.9's $8q^{3/2}/\sqrt{L}$ and $\Omega(L^{1/3})$).*

**Corollary (Approximate Quantum-Switch Simulation).** *Fix $D \ge 3$ and $0 \le \varepsilon < 1/2$. Any universal simulator that uses only ordinary adaptive forward channel queries (in fixed or classically controlled causal order, with arbitrary private quantum memory and classical feed-forward) to simulate one application of the two-channel quantum switch $\mathcal S[\Phi_1, \Phi_2]$ on $D$-dimensional channels to half trace distance at most $\varepsilon$ on every input (a fortiori half diamond distance at most $\varepsilon$) requires*

$$q(q-1) \;\ge\; \frac{(1 - 2\varepsilon)^2}{4}\,\left\lfloor\frac{D-1}{2}\right\rfloor \quad\Longrightarrow\quad q \;>\; \frac{1 - 2\varepsilon}{2}\,\sqrt{\left\lfloor\frac{D-1}{2}\right\rfloor} \;=\; \Omega\!\big((1 - 2\varepsilon)\sqrt{D}\big)$$

*total channel queries in the worst case—even when promised $\Phi_1 = \Phi_2$. For $n$-qubit channels ($D = 2^n$, $n \ge 2$), $L = 2^{n-1} - 1$ gives*

$$q \;>\; \frac{1 - 2\varepsilon}{2}\,\sqrt{2^{n-1} - 1} \;=\; \Omega\!\big((1 - 2\varepsilon)\,2^{n/2}\big).$$

*(Comparison: Li [arXiv:2611.16229](https://arxiv.org/abs/2611.16229) Theorem 2 proves $\Omega_\varepsilon(2^{n/4})$ for uniform mixtures of Haar unitaries; Goldin [arXiv:2611.04573](https://arxiv.org/abs/2611.04573) Corollary 7.2 proves $\Omega_\varepsilon(2^{n/3})$ for the exact same `SAME`/`DIFF` ensemble used here. Note that `SAME`/`DIFF` are non-unitary channels, so the mixed-unitary exponent remains $1/4$.)*

---

## 2. Recall of Goldin's Ensemble and Exact Hybrids

For each $x \in [L]$, sample an ordered orthonormal pair $(|\phi_{x,0}\rangle, |\phi_{x,1}\rangle)$ in $\mathbb C^d$ as the first two columns of an independent Haar-random unitary. Introduce internal registers $X = \mathcal H([L])$, $B = \mathcal H(\{0,1\})$, and $\mathrm{Extra} \cong \mathrm{In}$. For $b_{\mathrm{DIFF}} \in \{0,1\}$ (`0` = `SAME`, `1` = `DIFF`), define the isometry $V^{(b_{\mathrm{DIFF}})} : \mathrm{In} \to \mathrm{In} \otimes X \otimes B \otimes \mathrm{Extra}$ by

$$\begin{aligned}
V^{(b_{\mathrm{DIFF}})} |s\rangle_{\mathrm{In}} &= \frac{1}{\sqrt{2L}} \sum_{x \in [L],\, b \in \{0,1\}} |x, \phi_{x,b}\rangle_{\mathrm{In}} |x, b\rangle_{XB} |s\rangle_{\mathrm{Extra}}, \\
V^{(b_{\mathrm{DIFF}})} |x, \phi_{x,b}\rangle_{\mathrm{In}} &= (-1)^{b \cdot b_{\mathrm{DIFF}}} |s\rangle_{\mathrm{In}} |x, b \oplus 1\rangle_{XB} |s\rangle_{\mathrm{Extra}}, \\
V^{(b_{\mathrm{DIFF}})} |x, \psi\rangle_{\mathrm{In}} &= |s\rangle_{\mathrm{In}} |0, 0\rangle_{XB} |x, \psi\rangle_{\mathrm{Extra}} \qquad \big(|\psi\rangle \perp |\phi_{x,0}\rangle, |\phi_{x,1}\rangle\big),
\end{aligned}$$

and let $\Phi^{(b_{\mathrm{DIFF}})}(\rho) := \operatorname{Tr}_{X,B,\mathrm{Extra}}\!\big(V^{(b_{\mathrm{DIFF}})} \rho (V^{(b_{\mathrm{DIFF}})})^\dagger\big)$.

By **Goldin Proposition 7.7**, for *every* realization of the hidden pairs, the self-switch $\mathcal S[\Phi, \Phi]$ applied to $|+\rangle\langle+|_C \otimes |s\rangle\langle s|_{\mathrm{In}}$ yields $|+\rangle\langle+| \otimes |s\rangle\langle s|$ for $\mathsf{SAME}$ and $|-\rangle\langle-| \otimes |s\rangle\langle s|$ for $\mathsf{DIFF}$ (verified numerically in `check_1` of `verify_all.py`).

Goldin §7.2 defines stateful hybrid oracles $\mathrm{Hyb}_{1,b_{\mathrm{DIFF}}}, \dots, \mathrm{Hyb}_{6,b_{\mathrm{DIFF}}}$ maintaining a private subset register $\mathrm{St} = \mathcal H(2^{[L]})$ initialized to $|\emptyset\rangle$. Writing $\rho_{i,b_{\mathrm{DIFF}}}$ for $\mathcal A$'s final state under $\mathrm{Hyb}_{i,b_{\mathrm{DIFF}}}$ (averaged over hidden pairs), Goldin proves **exact equalities** in every transition except $\mathrm{Hyb}_1 \to \mathrm{Hyb}_2$:

- **Claim 3:** $\rho_{1,0} = \rho_{\mathsf{SAME}}$ and $\rho_{1,1} = \rho_{\mathsf{DIFF}}$.
- **Claim 5:** $\rho_{2,b_{\mathrm{DIFF}}} = \rho_{3,b_{\mathrm{DIFF}}}$ (measuring $X$ and updating $\mathrm{St}$ commutes with steps (e)–(f) that only read $X$ classically as a control).
- **Claim 6:** $\rho_{3,b_{\mathrm{DIFF}}} = \rho_{4,b_{\mathrm{DIFF}}}$ (once $x \in S$, the starter branch $C=1$ is excluded in $\mathrm{Hyb}_2/\mathrm{Hyb}_3$, and an explicit internal unitary $J$ relates $\mathrm{Hyb}_3$ and $\mathrm{Hyb}_4$).
- **Claim 7:** $\rho_{4,b_{\mathrm{DIFF}}} = \rho_{5,b_{\mathrm{DIFF}}}$ (each pair $(|\phi_{x,0}\rangle, |\phi_{x,1}\rangle)$ is used at most once, on the first query measuring $x$, so lazy sampling is exact).
- **Claim 8:** $\rho_{5,b_{\mathrm{DIFF}}} = \rho_{6,b_{\mathrm{DIFF}}}$ (Haar invariance under random sign $(-1)^r$ on $|\phi_{x,1}\rangle$).
- **Claim 9:** $\rho_{6,0} = \rho_{6,1}$ (purifying $r \in \{0,1\}$ in $|+\rangle_R$, the unitary $J|b\rangle_B|r\rangle_R = |b\rangle_B|r \oplus (b\oplus 1)\rangle_R$ satisfies $J U_{6,0} = U_{6,1}$ on the full reachable input subspace).

*(Why Goldin got $\Omega(L^{1/3})$: in Claim 4, he converted the single-step launch overlap $\langle\gamma_\emptyset|\gamma_S\rangle = \sqrt{1 - |S|/L}$ into the operator-norm distance $\|V_S - V_\emptyset\|_{\mathrm{op}} = \sqrt{2(1 - \sqrt{1-|S|/L})} \le \sqrt{2q/L}$ **before** summing over $q$ queries, obtaining $2q\sqrt{2q/L} \le 4q^{3/2}/\sqrt{L}$. Below, we instead telescope the **joint purified inner product** across all $q$ queries and apply $\sqrt{2(1 - \operatorname{Re} h_q)}$ only once at the end.)*

---

## 3. Shared-Stinespring Purification and Overlap Identity

If $q > L$, then $2\sqrt{q(q-1)/L} \ge 2\sqrt{L+1} > 1 \ge \mathrm{TD}(\rho_{\mathsf{SAME}}, \rho_{\mathsf{DIFF}})$ holds trivially. Assume therefore $1 \le q \le L$, and pad $\mathcal A$ with discarded queries so it makes exactly $q$ queries.

Fix any realization of the hidden pairs $\{|\phi_{x,0}\rangle, |\phi_{x,1}\rangle\}_{x\in[L]}$ and any fixed $b_{\mathrm{DIFF}} \in \{0,1\}$. Let $P_s := |s\rangle\langle s|_{\mathrm{In}}$. For query $t \in \{1,\dots,q\}$, allocate a fresh private environment block

$$E_t := C_t \otimes X_t \otimes B_t \otimes \mathrm{Extra}_t \otimes X_t' \otimes \mathrm{St}_t^{\mathrm{old}},$$

where $C_t \cong \mathbb C^2$, $X_t \cong X_t' \cong \mathcal H([L])$, $B_t \cong \mathbb C^2$, $\mathrm{Extra}_t \cong \mathrm{In}$, and $\mathrm{St}_t^{\mathrm{old}} \cong \mathcal H(2^{[L]})$. Define two query maps $W_{1,t}, W_{2,t} : \mathcal H_{\le t-1} \to \mathrm{In} \otimes \mathrm{St} \otimes E_t$ on the reachable subspace $\mathcal H_{\le t-1} := \mathrm{In} \otimes \operatorname{Span}\{|S\rangle_{\mathrm{St}} : |S| \le t-1\}$ (note $|S| \le t-1 \le q-1 < L$, so $L - |S| \ge 1$) by composing three stages:

$$W_{i,t} \;=\; P_t \, G_{i,t} \, A_t \qquad (i \in \{1, 2\}).$$

1. **Common pre-isometry $A_t$ (Goldin steps (a)–(b)):** Initialize $|0\rangle_{C_t}|0\rangle_{X_t}|0\rangle_{B_t}|s\rangle_{\mathrm{Extra}_t}$ and apply $M_{P_s}$ to $(\mathrm{In}, C_t)$:
   $$|s\rangle_{\mathrm{In}} |S\rangle_{\mathrm{St}} \mapsto |s\rangle_{\mathrm{In}}|1\rangle_{C_t}|0\rangle_{X_t}|0\rangle_{B_t}|s\rangle_{\mathrm{Extra}_t}|S\rangle_{\mathrm{St}}, \qquad |x,\psi\rangle_{\mathrm{In}}|S\rangle_{\mathrm{St}} \mapsto |x,\psi\rangle_{\mathrm{In}}|0\rangle_{C_t}|0\rangle_{X_t}|0\rangle_{B_t}|s\rangle_{\mathrm{Extra}_t}|S\rangle_{\mathrm{St}}.$$
2. **Launch isometries $G_{1,t}, G_{2,t}$ (Goldin step (c) — the *only* difference):** Both act as the identity on $C_t = 0$. Controlled on $C_t = 1$ (which isolates $P_s = |s\rangle\langle s|$) and pre-query $|S\rangle_{\mathrm{St}}$ ($|S| \le t-1 < L$):
   $$\begin{aligned}
   G_{1,t} : |0,0\rangle_{X_t B_t} |S\rangle_{\mathrm{St}} &\;\mapsto\; |\gamma_\emptyset\rangle_{X_t B_t} |S\rangle_{\mathrm{St}}, & |\gamma_\emptyset\rangle &:= \frac{1}{\sqrt{2L}} \sum_{x \in [L],\, b \in \{0,1\}} |x, b\rangle_{X_t B_t}, \\
   G_{2,t} : |0,0\rangle_{X_t B_t} |S\rangle_{\mathrm{St}} &\;\mapsto\; |\gamma_S\rangle_{X_t B_t} |S\rangle_{\mathrm{St}}, & |\gamma_S\rangle &:= \frac{1}{\sqrt{2(L-|S|)}} \sum_{x \in [L]\setminus S,\, b \in \{0,1\}} |x, b\rangle_{X_t B_t}.
   \end{aligned}$$
3. **Common post-isometry $P_t$ (Goldin steps (d)–(g)):**
   - **(d)** Controlled on $C_t = 0$: $|x,\psi\rangle_{\mathrm{In}}|0\rangle_{X_t} \mapsto |x,\psi\rangle_{\mathrm{In}}|x\rangle_{X_t}$.
   - **(e)** Controlled on $C_t = 1$: $|s\rangle_{\mathrm{In}}|x,b\rangle_{X_t B_t} \mapsto |x,\phi_{x,b}\rangle_{\mathrm{In}}|x,b\rangle_{X_t B_t}$. Controlled on $C_t = 0$: $|x,\phi_{x,b}\rangle_{\mathrm{In}}|x,0\rangle_{X_t B_t}|s\rangle_{\mathrm{Extra}_t} \mapsto (-1)^{b\cdot b_{\mathrm{DIFF}}}|s\rangle_{\mathrm{In}}|x,b\oplus 1\rangle_{X_t B_t}|s\rangle_{\mathrm{Extra}_t}$, and for $|\psi\rangle \perp |\phi_{x,0}\rangle, |\phi_{x,1}\rangle$, $|x,\psi\rangle_{\mathrm{In}}|x,0\rangle_{X_t B_t}|s\rangle_{\mathrm{Extra}_t} \mapsto |s\rangle_{\mathrm{In}}|x,0\rangle_{X_t B_t}|x,\psi\rangle_{\mathrm{Extra}_t}$.
   - **(f)** Uncompute $C_t$ via $M_{I - P_s}$: sets $C_t$ to $|0\rangle$ on both branches.
   - **(g)** Purify standard-basis measurement of $X_t$ and reversible update of $\mathrm{St}$:
     $$|x\rangle_{X_t} |S\rangle_{\mathrm{St}} \;\mapsto\; |x\rangle_{X_t} |x\rangle_{X_t'} |S \cup \{x\}\rangle_{\mathrm{St}} |S\rangle_{\mathrm{St}_t^{\mathrm{old}}}.$$

**Verification that $P_t$ is isometric and preserves reduced states:**
- *Isometry of $P_t$:* After step (f), images of $C_t = 1$ lie in $(I - P_s)_{\mathrm{In}}$ while images of $C_t = 0$ lie in $(P_s)_{\mathrm{In}}$, so the two branches remain mutually orthogonal even after erasing $C_t$. Within $C_t = 1$, distinct $(x, b)$ give orthogonal $|x, \phi_{x,b}\rangle|x,b\rangle$. Within $C_t = 0$, valid $|x,\phi_{x,b}\rangle$ have $\mathrm{Extra}_t = |s\rangle$ while orthogonal $|x,\psi\rangle$ have $\mathrm{Extra}_t = |x,\psi\rangle \perp |s\rangle$. Finally, step (g) is injective because $(x, S)$ is uniquely recovered from $(x, x, S\cup\{x\}, S)$. Hence $P_t^\dagger P_t = I$ on the joint image of $G_{1,t}A_t$ and $G_{2,t}A_t$.
- *Exact reduced channel (including starter–challenge coherence):* Because $\mathrm{St}$ starts in $|\emptyset\rangle$ and every prior query copies its measured index $x_k$ into $X_k'$, conditioned on $(x_1,\dots,x_{t-1})$ the register $\mathrm{St}$ is already in the definite basis state $|S\rangle = |\{x_1,\dots,x_{t-1}\}\rangle$; storing $|S\rangle$ in $\mathrm{St}_t^{\mathrm{old}}$ introduces no extra decoherence. Moreover, on a fixed pre-query $|S\rangle$ and fixed $x \in [L]$, a starter term $(x, b=0)$ and a challenge term $|x,\phi_{x,1}\rangle$ both map to the **exact same** private state $|0\rangle_{C_t}|x\rangle_{X_t}|0\rangle_{B_t}|s\rangle_{\mathrm{Extra}_t}|x\rangle_{X_t'}|S\cup\{x\}\rangle_{\mathrm{St}}|S\rangle_{\mathrm{St}_t^{\mathrm{old}}}$, so tracing out $E_t$ preserves all coherence between starter and challenge branches. Thus tracing out $\mathrm{St}, E_1, \dots, E_q$ yields the exact reduced states of $\mathrm{Hyb}_{1,b_{\mathrm{DIFF}}}$ and $\mathrm{Hyb}_{2,b_{\mathrm{DIFF}}}$.

**Exact Operator Overlap Identity.** Since $P_t^\dagger P_t = I$ on the joint image of $G_{1,t}A_t$ and $G_{2,t}A_t$,

$$W_{1,t}^\dagger W_{2,t} \;=\; A_t^\dagger G_{1,t}^\dagger P_t^\dagger P_t G_{2,t} A_t \;=\; A_t^\dagger G_{1,t}^\dagger G_{2,t} A_t.$$

Both $G_{1,t}$ and $G_{2,t}$ preserve $C_t$ and $\mathrm{St}$, so there are no cross terms between $C_t = 0$ and $C_t = 1$ or between distinct $S, S'$. On $C_t = 0$ they agree ($I$). On $C_t = 1$ with pre-query set $S$ ($|S| \le t-1 < L$),

$$\langle \gamma_\emptyset | \gamma_S \rangle \;=\; \frac{2(L - |S|)}{\sqrt{2L}\,\sqrt{2(L - |S|)}} \;=\; \sqrt{1 - \frac{|S|}{L}}.$$

Therefore, on $\mathcal H_{\le t-1}$,

$$W_{1,t}^\dagger W_{2,t} \;=\; I - \Delta_t, \qquad \Delta_t \;:=\; P_s \otimes \sum_{|S| \le t-1} \!\left(1 - \sqrt{1 - \frac{|S|}{L}}\right) |S\rangle\langle S|_{\mathrm{St}}.$$

The operator $\Delta_t$ is diagonal in the $(P_s, |S\rangle)$ basis and positive semidefinite with operator norm

$$\|\Delta_t\|_{\mathrm{op}} \;=\; 1 - \sqrt{1 - \frac{t-1}{L}} \;=\; \frac{(t-1)/L}{1 + \sqrt{1 - (t-1)/L}} \;\le\; \frac{t-1}{L},$$

using $1 - \sqrt{1-u} \le u$ for all $u \in [0,1]$ (since $1 - u \ge (1-u)^2$).

---

## 4. Improved Distinguishing and Switch-Simulation Bounds

**Proof of Theorem (Refined Claim 4).** Purify the adaptive algorithm $\mathcal A$ (including any classical randomness, intermediate measurements, and feed-forward) into fixed interquery isometries $U_1, \dots, U_q$ and a final isometry $U_{q+1}$ acting solely on $\mathcal A$'s accessible registers $\mathrm{Alg}$ (comprising $\mathrm{In}$ and algorithm workspace/reference, disjoint from $\mathrm{St}$ and $E_1,\dots,E_q$).

Start from the common unit vector $|\Psi^{(1)}_0\rangle = |\Psi^{(2)}_0\rangle = |\psi_{\mathrm{init}}\rangle_{\mathrm{Alg}} |\emptyset\rangle_{\mathrm{St}}$. For $t = 1, \dots, q$, set

$$|\tilde\Psi^{(i)}_{t-1}\rangle := (U_t \otimes I)|\Psi^{(i)}_{t-1}\rangle, \qquad |\Psi^{(i)}_t\rangle := (W_{i,t} \otimes I)|\tilde\Psi^{(i)}_{t-1}\rangle \qquad (i \in \{1,2\}).$$

By induction, both $|\tilde\Psi^{(1)}_{t-1}\rangle$ and $|\tilde\Psi^{(2)}_{t-1}\rangle$ are unit vectors supported on $|S| \le t-1$ (each query adds at most one element to $S$). Writing $h_t := \langle \Psi^{(1)}_t | \Psi^{(2)}_t \rangle$, isometry of $U_t$ gives $\langle \tilde\Psi^{(1)}_{t-1} | \tilde\Psi^{(2)}_{t-1} \rangle = h_{t-1}$, so

$$|h_t - h_{t-1}| \;=\; \big|\langle \tilde\Psi^{(1)}_{t-1} | (\Delta_t \otimes I) | \tilde\Psi^{(2)}_{t-1} \rangle\big| \;\le\; \|\Delta_t\|_{\mathrm{op}} \;\le\; \frac{t-1}{L}.$$

Since $h_0 = 1$, telescoping over $t = 1, \dots, q$ yields

$$1 - \operatorname{Re}(h_q) \;=\; \operatorname{Re}(h_0 - h_q) \;\le\; \sum_{t=1}^q |h_t - h_{t-1}| \;\le\; \sum_{t=1}^q \frac{t-1}{L} \;=\; \frac{q(q-1)}{2L}.$$

For any two unit vectors $|\alpha\rangle, |\beta\rangle$ with overlap $h = \langle\alpha|\beta\rangle$,

$$\mathrm{TD}(|\alpha\rangle\langle\alpha|, |\beta\rangle\langle\beta|) \;=\; \sqrt{1 - |h|^2} \;\le\; \sqrt{2(1 - \operatorname{Re} h)}.$$

*(If $\operatorname{Re} h \in [0,1]$, $1 - |h|^2 \le 1 - (\operatorname{Re} h)^2 = (1 - \operatorname{Re} h)(1 + \operatorname{Re} h) \le 2(1 - \operatorname{Re} h)$; if $\operatorname{Re} h < 0$, $1 - |h|^2 \le 1 < 2(1 - \operatorname{Re} h)$.)* Applying this to $|\Psi^{(1)}_q\rangle, |\Psi^{(2)}_q\rangle$ gives

$$\mathrm{TD}\!\big(|\Psi^{(1)}_q\rangle\langle\Psi^{(1)}_q|,\, |\Psi^{(2)}_q\rangle\langle\Psi^{(2)}_q|\big) \;\le\; \sqrt{2 \cdot \frac{q(q-1)}{2L}} \;=\; \sqrt{\frac{q(q-1)}{L}}.$$

Applying $U_{q+1}$, tracing out $\mathrm{St}, E_1, \dots, E_q$ and discarded algorithm registers (CPTP contractivity of $\mathrm{TD}$), and averaging over the Haar-random frames (joint convexity of $\mathrm{TD}$) gives

$$\mathrm{TD}(\rho_{1,b_{\mathrm{DIFF}}}, \rho_{2,b_{\mathrm{DIFF}}}) \;\le\; \sqrt{\frac{q(q-1)}{L}} \qquad (b_{\mathrm{DIFF}} \in \{0,1\}).$$

*(Note: this bound also holds trivially for $q > L$, since $\sqrt{q(q-1)/L} > 1$.)*

Combining with Goldin's exact equalities (Claims 3 and 5–9) and the triangle inequality:

$$\mathrm{TD}(\rho_{\mathsf{SAME}}, \rho_{\mathsf{DIFF}}) \;\le\; \mathrm{TD}(\rho_{1,0}, \rho_{2,0}) + \mathrm{TD}(\rho_{2,1}, \rho_{1,1}) \;\le\; 2\sqrt{\frac{q(q-1)}{L}}. \qquad \square$$

*(Tightness remark for the $\mathrm{Hyb}_1 \to \mathrm{Hyb}_2$ step: when $\mathcal A$ queries a fresh copy of $|s\rangle$ on every round, $\Delta_t$ is saturated and $h_q = \prod_{k=0}^{q-1}\sqrt{1 - k/L} = \exp(-\Theta(q^2/L))$, verified at $q=2$ in `check_3` of `verify_all.py`. Thus pushing past $\Omega(\sqrt{L})$ would require a different channel ensemble or avoiding the collision-exclusion hybrid altogether.)*

**Proof of Corollary (Switch Simulation).** Set $d = 2$ and $L = \lfloor(D-1)/2\rfloor \ge 1$; if $D = 2L + 2$ is even, pad $\mathrm{In}$ with one orthogonal dummy basis state mapped identically to itself (in a fresh orthogonal output/environment sector). Suppose an ordinary $q$-query simulator $\mathcal A^{(\cdot)}$ outputs $\tilde\sigma_\Phi$ within half trace distance $\varepsilon < 1/2$ of $\mathcal S[\Phi, \Phi](|+\rangle\langle+| \otimes |s\rangle\langle s|)$ for every $D$-dimensional channel $\Phi$. Note that classical control of causal order collapses to ordinary adaptive query access when both slots receive the same channel (Goldin Remark 7.3). By Goldin Proposition 7.7 and the triangle inequality (plus convexity over the ensemble averages),

$$1 - 2\varepsilon \;\le\; \mathrm{TD}\!\big(\mathbb E[\tilde\sigma_{\Phi_{\mathsf{SAME}}}],\, \mathbb E[\tilde\sigma_{\Phi_{\mathsf{DIFF}}}]\big) \;\le\; 2\sqrt{\frac{q(q-1)}{L}}.$$

Rearranging gives $q(q-1) \ge \frac{(1-2\varepsilon)^2}{4} L$, hence $q^2 > q(q-1) \ge \frac{(1-2\varepsilon)^2}{4} L$ (for $q \ge 1$) and $q > \frac{1-2\varepsilon}{2}\sqrt{L}$. $\square$

---

## 5. Corollaries

<a id="corollaries"></a>

1. **Two sequential queries to a fixed random Stinespring isometry (strengthens Goldin Corollary 7.4).** By Goldin Corollary 7.8, two adaptive forward queries to *any* fixed Stinespring isometry $V_\Phi$ of $\Phi$ (with common environment dimension $D^2$) distinguish $\mathsf{SAME}$ and $\mathsf{DIFF}$ with certainty by feeding only the ordinary output of call 1 into call 2 and running a final swap test on the two delayed environments. Hence any universal simulator using only ordinary forward queries to $\Phi$ with total trace-distance error $\varepsilon \in [0, 1/2)$ requires $q > \frac{1-2\varepsilon}{2}\sqrt{\lfloor(D-1)/2\rfloor} = \Omega((1-2\varepsilon)\sqrt{D})$ queries—already in Yoshida et al.'s weak delayed-environment tester model.
2. **$m$-instance hidden-string search (strengthens Goldin Theorem 7.10 and Corollary 7.5).** For $z \leftarrow \{0,1\}^m$ and Goldin's indexed channel $C_z$ of dimension $m(Ld+1)$, replacing Theorem 7.9 inside the $m$-step hybrid proof of Theorem 7.10 yields per-step gap $|p_j - p_{j-1}| \le \frac{1}{2} \cdot 2\sqrt{q(q-1)/L} = \sqrt{q(q-1)/L}$, giving
   $$\Pr\!\big[\mathcal A^{C_z} = z\big] \;\le\; 2^{-m} + m\sqrt{\frac{q(q-1)}{L}}$$
   (vs $2^{-m} + 4mq^{3/2}/\sqrt{L}$). With $m = n$, $d = 2$, and $L = 2^{3n}$ as in Corollary 7.5, for any $q \le 2^{cn}$ with $c = 1/2$ (improved from $c = 1/4$), the bound is $2^{-n} + n\,2^{n/2}/2^{3n/2} = (n+1)2^{-n}$, exponentially small in $n$ (or at fixed $c = 1/4$, $L$ can be reduced from $2^{3n}$ to $2^{2n}$ for all sufficiently large $n$).
