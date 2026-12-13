# The d²/√ε gap for approximate quantum-switch simulation: where it really sits, a sharper polynomial tool, and routes to close it

*Working write-up for Dantong, prepared from the `approx-switch-bounds` branch (commit `af8cd50`). Synced to this folder on Dec 12, 2026 and updated Dec 13; scripts are in `scripts/`, outputs in `outputs/`, saved arrays in `data/`. Every claim is tagged **[PROVED]** (full proof here or in a cited branch file), **[NUMERICAL]** (supported by the scripts), or **[HEURISTIC / CONJECTURE]**.*

---

## 0. Summary

1. **The ε-exponent gap at fixed d is only about balancing M against N.** At fixed d, the minimal *product* of calls is already settled: $\min MN = \Theta_d(\varepsilon^{-1/2})$. The lower bound is the branch's qubit bound plus a dimension embedding, and the upper bound is optimized PBT with $M=1$. The open question is whether a *balanced* protocol ($M\approx N$) can realise that product, which would make $q\sim\varepsilon^{-1/4}$. Every existing lower bound controls only $MN$, or $N$ when $M=1$. So no existing technique can push the fixed-d bound past $\varepsilon^{-1/4}$ without a new "imbalance" inequality. **[PROVED]** (§3)
2. **A linear-degree replacement for Markov's inequality.** If a polynomial has Bernstein coefficients bounded by $K$ and sup-norm $\eta$ on $[0,1]$, then $|p'(0)|\le 25\,n\,\eta\,\max(2,\log(K/\eta))$, instead of Markov's $2n^2\eta$. The LP optimum is $\approx 3.8\,n\eta\log(1/\eta)$, so the law is tight up to the constant. Every dilution-corner argument in the branch has bounded Bernstein coefficients, because they are channels. So the factor $4M^2N^2$ there can be replaced by $625\,MN\log^2(1/\varepsilon)$. **[PROVED + NUMERICAL]** (§4)
3. **Where the current proofs actually lose.** The binding term in the $\varepsilon^{-1/4}$ bounds is the Cauchy–Schwarz leakage step: the signal of the averaged $(1,1)$ comb is at most $\sqrt{\text{leakage}}\lesssim\sqrt\varepsilon$. Markov's inequality is not the binding term. Item 2 therefore improves constants and removes Markov-type caps, but it does not by itself move the exponent. **[PROVED, as an analysis of the branch's proofs]** (§5)
4. **Concrete conjectures and routes.** These are the Balancing Conjecture with its error exponent $\alpha\in[2,4]$, and a "coherent time-shift needs storage" conjecture for $\Omega(d^2)$. For each, the write-up gives a precise target statement, a proof strategy, and the computation that would decide it. **[CONJECTURE]** (§6–7)

5. **Round 2: the numerics point to $\varepsilon^{-1/4}$ on the branch's hard family.** The branch's own balanced SDP values on the $X$-Schur × $Z$-Schur bidisk fit $\varepsilon\approx14/(q+1)^4$ for $q=2,\dots,6$ (exponent 3.8–4.0). On that family the proven $\varepsilon^{-1/4}$ lower bound is then tight, and the PBT upper bound is loose. Wider qubit families are harder at $q=2$ by a constant factor; their decay rate is still unmeasured, because $q=3$ needs more than 16 GB with a generic solver. **[NUMERICAL]** (§10.1–10.2)
6. **Round 2: a three-protocol PBT combination reaches $O(d^2\varepsilon^{-1/4})$, but with one negative weight.** Exactly, $S[\tilde A,B]+S[A,\tilde B]-S[\tilde A,\tilde B]=S[A,B]-p_Mp_N\,S[A-A\circ R,\,B-B\circ R]$ for PBT-stored $\tilde A,\tilde B$, so the error is at most $4p_Mp_N=O(d^8/(MN)^2)$. This is a valid *quasi*-comb (weights $+1,+1,-1$). Consequence: a lower bound that uses only linearity and boundedness of the comb can never beat $d^2\varepsilon^{-1/4}$. To prove $\varepsilon^{-1/2}$ at fixed $d$, one must use positivity of the comb in an essential way. **[PROVED; identity checked numerically to $10^{-16}$]** (§10.3)

I did **not** close the gap. Round 2 makes $Q_\varepsilon=\Theta_d(\varepsilon^{-1/4})$ the better-supported answer at fixed $d$, and reduces the upper-bound side to one question: make the three-protocol combination physical (§10.5).

---

## 1. Problem and current bounds (from the branch)

$Q_\varepsilon(\mathcal S_d)$ is the minimal total number of calls $q=M+N$ of a QC-CC comb (classically controlled order) that simulates the quantum switch $\mathcal S_d[A,B]$ to half-diamond error $\varepsilon$ for all $d$-dimensional channels $A,B$. Here $\delta=\tfrac12-\varepsilon$.

Current frontier (`research/approx-switch-bounds/README.md`, `proofs/21`, eq. (1.1)):
$$\Omega\!\Big(\max\Big\{\delta^{3/2}d,\ \min\big(\varepsilon^{-1},\ d^{5/9}\varepsilon^{-1/2},\ d^{23/18}\varepsilon^{-1/4}\big)\Big\}\Big)\ \le\ Q_\varepsilon(\mathcal S_d)\ \le\ O\!\big(d^2/\sqrt\varepsilon\big).$$

- **Upper bound** (ASB-06, `proofs/02`): program $B$ into an optimized deterministic PBT resource with $N=O(d^2/\sqrt\varepsilon)$ offline calls, then run $\mathcal S[A,B\circ T_N]$ exactly with **one** call to $A$, using coherent control of the known recovery dilation. The error is $\le 1-F_{\rm ent}(T_N)=\Theta(d^4/N^2)$. Constants: about $3.33\,d^2/\sqrt\varepsilon$ non-asymptotically and $1.46\,d^2/\sqrt\varepsilon$ asymptotically (ASB-41).
- **Tight only in restricted models:** depth-1 (ASB-20), depth-2 at constant ε (ASB-50), asymmetric (ASB-68), QC-CC(1,N) at fixed ε (ASB-52), and $K$-oracle QC-CC(1,K) (ASB-43).
- **Fixed-d precision bounds:** ASB-14 / ASB-38 (`proofs/11` Thm, eq. (1)) give, at $d=2$,
  $$\frac1{MN}\le (e+2\sqrt e+2)\sqrt\varepsilon+3e\,\varepsilon+16MN\varepsilon,\qquad \frac1N\le(\sqrt e+3)\sqrt\varepsilon+6\sqrt e\,\varepsilon+8N\varepsilon\ \ (M=1).$$

---

## 2. Literature grounding (read for this write-up)

- **Haah, Kothari, O'Donnell, Tang**, *Query-optimal estimation of unitary channels in diamond distance*, arXiv:2302.14066. Learning an unknown $d$-dimensional unitary to diamond distance ε takes $\Theta(d^2/\varepsilon)$ uses. The lower bound holds even with inverse and controlled access. This is the "estimate, then compile" baseline. It is worse in ε than storage-and-retrieval, which is why the upper bound uses PBT and not estimation.
- **Yoshida, Koizumi, Studziński, Quintino, Murao**, *One-to-one correspondence between deterministic port-based teleportation and unitary estimation*, arXiv:2408.11902. Optimal dPBT fidelity with $N=n+1$ ports equals optimal unitary-estimation fidelity with $n$ calls, and $1-O(d^4)N^{-2}\le F\le 1-\Omega(d^4)N^{-2}$. For $n\le d-1$ the fidelity is $(n+1)/d^2$. This is the source of the $d^2/\sqrt\varepsilon$ in the upper bound and of the branch's storage converses (ASB-19).
- **Cheng**, *Simulating the quantum switch with quantum circuits is impossible*, arXiv:2611.10615. The paper proves no exact finite-call simulation, even for qubit channels; approximation to any accuracy; and bounds $O(d^2/\varepsilon)$ and $\Omega(d)$ for $d$-dimensional channels. The same holds for producing Stinespring dilations. The branch's dilution argument generalises Cheng's causal-normalization operators (`proofs/05` §5).
- **Markov-type inequalities under coefficient constraints.** Classical sharp results constrain zeros, for example Erdélyi, *Bernstein-type inequalities for the derivatives of constrained polynomials*, Proc. AMS 112(3) (1991), on polynomials with at most $k$ zeros in the unit disk. I did not find the bounded-*Bernstein-coefficient* statement of §4 in the sources I checked, so treat it as "proved here, possibly known".
- From my earlier reading in this task, used only as context: Yoshida et al. arXiv:2512.21260 (Fig. 8: switch ≤ two weak sequential calls to a shared random dilation of $A$ plus one call to $B$), and the random-Stinespring superchannel arXiv:2512.20599 (parallel channel queries become parallel queries to a random isometry).

---

## 3. At fixed d the product MN is settled; the gap is a balancing gap

**Proposition 3.1 [PROVED].** For every fixed $d\ge2$ and $\varepsilon\in(0,\varepsilon_0)$, write $\Pi_\varepsilon(d):=\min\{MN:\ \text{some QC-CC}(M,N)\text{ simulates }\mathcal S_d\text{ to error }\varepsilon\}$. Then
$$c\,\varepsilon^{-1/2}\ \le\ \Pi_\varepsilon(d)\ \le\ C\,d^2\varepsilon^{-1/2},$$
with $c\approx 0.10$ for all $d$, from the branch's qubit constant.

*Proof.*
- **Upper bound.** ASB-06 uses $M=1$ and $N=O(d^2/\sqrt\varepsilon)$.
- **Lower bound for $d=2$.** This is `proofs/11` eq. (1). Since $16MN\varepsilon$ is the only term growing in $MN$, solving the quadratic gives $MN\sqrt\varepsilon\ge 0.103$ (the branch's table, §2.2).
- **Lower bound for $d>2$, by embedding.** Fix a 2-dimensional subspace $P$. Given qubit channels $A_2,B_2$, define $A_d(\rho)=A_2(P\rho P)+(1-P)\rho(1-P)$, and $B_d$ likewise. These are CPTP (pinching followed by blockwise channels).
  - One call to $A_d$ can be simulated with at most one call to $A_2$: measure the block $\{P,1-P\}$ and apply $A_2$ only on outcome $P$.
  - For inputs supported in $P$ (control ⊗ $P$), $\mathcal S_d[A_d,B_d]$ restricts to $\mathcal S_2[A_2,B_2]$.
  - Hence a QC-CC$(M,N)$ simulator of $\mathcal S_d$ yields a QC-CC$(M,N)$ simulator of $\mathcal S_2$ with no larger error on these inputs.
  - The qubit lower bound uses the probe $|\Phi_2^+\rangle$ on control ⊗ $P$ ⊗ reference, which lies in this class. $\square$

**Corollary 3.2 [PROVED].** At fixed $d$:
$$Q_\varepsilon(\mathcal S_d)=\Theta_d(\varepsilon^{-1/2})\iff\text{no balanced protocol does much better than the }M=1\text{ PBT protocol.}$$
$$Q_\varepsilon(\mathcal S_d)=\Theta_d(\varepsilon^{-1/4})\iff\text{some QC-CC}(m,m)\text{ reaches error }O_d(m^{-4}).$$
Any lower bound that bounds only $MN$ gives at most $q\ge2\sqrt{MN}\gtrsim\varepsilon^{-1/4}$. This explains why every unrestricted fixed-$d$ bound in the branch (ASB-14, ASB-38, ASB-58) lands at $\varepsilon^{-1/4}$, while the single-slot QC-CC(1,N) bound lands at $\varepsilon^{-1/2}$.

**What a proof of $\Omega(\varepsilon^{-1/2})$ must contain.** It needs an *imbalance* inequality of the form
$$\frac1{N\,g(M)}\ \le\ c\sqrt\varepsilon\quad(\text{and symmetrically in }A\leftrightarrow B),\qquad g(M)=M^{o(1)},$$
meaning extra $A$-calls cannot substitute for $B$-calls. The branch's QC-CC(1,N) theorem is the case $g\equiv1$, $M=1$.

---

## 4. A Markov inequality that is linear in the degree

All the branch's precision bounds expand the simulator's output on diluted inputs $A_x=(1-x)\mathrm{id}+xA$ and $B_y=(1-y)\mathrm{id}+yB$ as a bidegree-$(M,N)$ Bernstein polynomial (`proofs/05` §2.1):
$$\mathcal Q[A_x,B_y]=\sum_{a,b}B_{M,a}(x)B_{N,b}(y)\,\bar{\mathcal Q}_{a,b},$$
where each $\bar{\mathcal Q}_{a,b}$ is a **channel** (an average of the comb with $a$ slots filled by $A$, $b$ by $B$, the rest by $\mathrm{id}$). They then extract $\partial_x\partial_y$ at the corner with Markov's inequality, paying $4M^2N^2$. Markov's inequality is extremal for Chebyshev polynomials, whose Bernstein coefficients grow like $2^n$. Bounded coefficients rule that out.

**Theorem 4.1 [PROVED].** Let $p(x)=\sum_{k=0}^n b_kB_{n,k}(x)$ (complex coefficients allowed) with $|b_k|\le K$, and $|p(x)|\le\eta$ for $x\in[0,1]$, where $0<\eta\le K$. Put $\Lambda:=\max(2,\log(K/\eta))$. Then
$$|p'(0)|=n|b_1-b_0|\ \le\ 25\,n\,\eta\,\Lambda .$$

*Proof.*
- **Case $\log(K/\eta)<3$.** Then $|p'(0)|\le2nK<2e^3n\eta<50\,n\eta\le25n\eta\Lambda$.
- **Case $n<L/2$, with $L:=\log(K/\eta)\ge3$.** Markov gives $|p'(0)|\le2n^2\eta<nL\eta$.
- **Main case $L\ge3$, $n\ge L/2$.**
  1. *Growth bound.* Set $q(z):=p(z/n)$, which is entire. For complex $x$, $|p(x)|\le K\sum_k\binom nk|x|^k|1-x|^{n-k}=K(|x|+|1-x|)^n\le K(1+2|x|)^n$. Hence $|q(z)|\le Ke^{2|z|}$ for all $z$, and $|q(t)|\le\eta$ for $t\in[0,n]$.
  2. *Two-constants setup.* Let $R:=L/2\le n$ and $G:=\{|z|<R\}\setminus[0,R]$. The map $\zeta=\sqrt z$ (cut along $[0,\infty)$) sends $G$ onto the upper half-disk of radius $\rho=\sqrt R$. Both edges of the slit go to the diameter, and the circle goes to the semicircle.
  3. *Harmonic measure.* The harmonic measure of the semicircle is $\omega(\zeta)=\frac2\pi\arg\frac{\rho+\zeta}{\rho-\zeta}$. It vanishes on the diameter, equals 1 on the arc, and satisfies $\omega\le\frac4\pi\arcsin(|\zeta|/\rho)$.
  4. *Two-constants bound.* $\log|q|$ is subharmonic, at most $\log\eta$ on the slit and at most $\log K+2R$ on the circle. So on $|z|=r<R$:
     $$\log|q(z)|\le\log\eta+\tfrac4\pi\arcsin\!\big(\sqrt{r/R}\big)\,(L+2R).$$
  5. *Choice of radius.* Take $\sqrt{r/R}=u:=\pi/(4L)\le\pi/12$. Then $\arcsin u\le1.0118\,u$, so the exponent is at most $2.024$. Cauchy's estimate gives
     $$|q'(0)|\le\frac{\eta e^{2.024}}{r}=\frac{32e^{2.024}}{\pi^2}\,\eta L<24.6\,\eta L.$$
  6. Finally $p'(0)=n\,q'(0)$. $\square$

**Corollary 4.2 (bivariate) [PROVED].** If $r(x,y)=\sum c_{ab}B_{M,a}(x)B_{N,b}(y)$ with $|c_{ab}|\le K$ and $|r|\le\eta$ on $[0,1]^2$, then
$$|\partial_x\partial_y r(0,0)|\le 625\,MN\,\eta\,\Lambda^2.$$
The same holds on any sub-box $[0,x_0]\times[0,y_0]$ after rescaling, because de Casteljau subdivision keeps the coefficients in the convex hull. That gives $|\partial_x\partial_yr(0,0)|\le625\,MN\eta\Lambda^2/(x_0y_0)$ with $\eta$ the sup over the box.

*Proof.*
1. For fixed $y$, the $x$-coefficients $\sum_bc_{ab}B_{N,b}(y)$ are bounded by $K$. So $|\partial_xr(0,y)|\le\eta_1:=25M\eta\Lambda$ by Theorem 4.1.
2. $g(y)=\partial_xr(0,y)$ has $y$-coefficients $M(c_{1b}-c_{0b})$, bounded by $K_1=2MK$.
3. Apply Theorem 4.1 again. Since $\log(K_1/\eta_1)=\log(2K/(25\eta\Lambda))\le\Lambda$, the result follows. $\square$

**Numerical check [NUMERICAL]** (`lp_bernstein_markov.py`, output in `lp_bernstein_markov.out`). An LP maximizes $n(b_1-b_0)$ subject to $|b_k|\le1$ and $|p|\le\eta$ on a dense grid. Columns give the optimum divided by $n\eta\log(1/\eta)$:

| $\eta$ | n=10 | 20 | 40 | 80 | 160 | Markov $2n^2\eta$ at n=160 |
|---|---|---|---|---|---|---|
| 1e-2 | 3.33 | 3.57 | 3.69 | 3.74 | 3.77 | 5.1e2 (optimum 27.8) |
| 1e-4 | 2.17 | 3.31 | 3.63 | 3.76 | 3.82 | 5.1 (optimum 0.56) |
| 1e-6 | 1.45 | 2.90 | 3.48 | 3.69 | 3.80 | 5.1e-2 (optimum 8.4e-3) |
| 1e-10 | 0.87 | 1.74 | 2.78 | 3.12 | 3.26 | 5.1e-6 (optimum 1.2e-6) |

For $n\lesssim\log(1/\eta)$ the optimum equals Markov's $2n^2\eta$. Beyond that it grows *linearly* in $n$ with slope $\approx3.8\,\eta\log(1/\eta)$. So the $\log$ factor is genuinely needed (the slope over $n\eta$ goes 17, 26, 35, 53 as $\log(1/\eta)$ goes 4.6, 6.9, 9.2, 13.8), and the true constant is about 4, not 25.

A bivariate LP (`lp_bivariate.py`) agrees with Markov at $n=6$ (4.97 against 5.18) and is already far below it at $n=12$ (30.0 against 82.9). Larger $n$ was too slow to finish here.

**Consequences.**
- **(a) Qubit constants [PROVED].** In `proofs/11` Step 6, $r$ has Bernstein coefficients $|c_{ab}|\le4$ and $\sup|r|\le4\varepsilon$. Corollary 4.2 replaces $16M^2N^2\varepsilon$ by $2500\,MN\,\varepsilon\Lambda^2$, so $\frac1{MN}\le|\mathrm{Tr}[M_GW]|+2500\,\varepsilon\log^2(1/\varepsilon)$. Combined with Step 5:
  $$\liminf_{\varepsilon\to0}MN\sqrt\varepsilon\ \ge\ \frac1{e+2\sqrt e+2}=0.1248\quad\Big(\to\tfrac1{(\sqrt e+1)^2}=0.1425\ \text{if }\min(M,N)\to\infty\Big),$$
  $$\liminf_{\varepsilon\to0}N\sqrt\varepsilon\ \ge\ \frac1{\sqrt e+3}=0.2151\quad(M=1).$$
  These compare with 0.1034, 0.1133 and 0.1671 in the branch's table. The gain needs $\sqrt\varepsilon\log^2(1/\varepsilon)\ll10^{-3}$ because of the constant 625. With the empirical constant (about $3.8^2$), it would apply already around $\varepsilon\lesssim10^{-8}$.
- **(b) Markov caps disappear [PROVED, structural].** `proofs/05` §7.1 item 2 notes that "naive Markov" caps a symmetric proof at $q=O(d^{2/5}\varepsilon^{-1/5})$. That cap comes from the $M^2N^2$ factor. With Corollary 4.2, the corner-derivative error term is $O(MN\varepsilon\log^2)$, the same order as the signal $1$ when $MN\sim1/\varepsilon$. Markov is then never the binding constraint below $q\sim\varepsilon^{-1/2}$.
- **(c) Corner lower bound [PROVED].** On the box $[0,\lambda]\times[0,\mu]$, any $(M,N)$ comb whose averaged $(1,1)$ comb has signal gap $\gamma$ incurs corner error $\ge\gamma\lambda\mu/(625\,MN\Lambda^2)$. This matches, up to logs, the hypothesis $O(\lambda\mu/(MN))$ in the branch's conditional barrier (`proofs/16`). So that hypothesis is the best achievable on corners and is not contradicted. The open quantity remains the corner exponent β.

---

## 5. Why the current method stops at ε^{-1/4}

In `proofs/11` the chain is:
$$1-MN\,\mathrm{Tr}[M_GW]=-\partial_x\partial_y r(0,0)\quad(\text{Markov or Cor. 4.2}),\qquad |\mathrm{Tr}[M_GW]|\le a_1\sqrt\varepsilon+O(\varepsilon)\quad(\text{Step 5}).$$
Step 5 is the binding step.
- The averaged $(1,1)$ comb $W$ can produce switch "signal" only through matrix entries pairing the ideal subspace $V_{XZ}$ with its complement.
- By positivity, $|W_{ij}|\le\sqrt{W_{ii}W_{jj}}$, so signal ≤ $\sqrt{\text{leakage}}$, and leakage is forced to be $O(\varepsilon)$.
- Hence $MN\gtrsim\varepsilon^{-1/2}$ (product only), and **no improvement of the polynomial step can beat** $q\gtrsim\varepsilon^{-1/4}$ in this framework.

The weak-Bell $(1,1)$ simulator (`proofs/05` Prop. 7.1) confirms this from the other side: one call each already reaches corner error $\frac{d^2-1}4\lambda\mu^2$. That is quadratically small, so corner-only certificates cannot see the full family's hardness.

**Implication for closing the ε-gap.** A proof of $\Omega(\varepsilon^{-1/2})$ must use information *away from the identity corner*, at $x,y=\Theta(1)$. There the filler slots carry genuine copies of $A$ and $B$, and the averaged comb depends on $(A,B)$. I checked the tempting shortcut of using Bernstein's interior inequality, which is linear in degree, at $(\tfrac12,\tfrac12)$. It **fails**: there, a $(1,1)$ comb that knows $A$ can realise the exact signal $S[a,b]$ by "probe-and-difference". Measure $a(\omega)=A(\omega)-\omega$ with a two-outcome POVM, then apply $S[A,\cdot]$ or $S[\mathrm{id},\cdot]$ with one call to the $B$-slot. This gives $D=S[a,b]$ in the cone of $(A,B)$-dependent $(1,1)$ combs. So the interior route needs a quantitative cost for "knowing $A$", meaning the $(M-1)$ filler copies. That cost is exactly the storage cost in §6.

---

## 6. The Balancing Conjecture (fixed d) and how to decide it

Let $e_d(m)$ be the optimal error of QC-CC$(m,m)$ for $\mathcal S_d$. Known: $e_d(m)\ge c\,m^{-4}$ (§3) and $e_d(m)\le C_d\,m^{-2}$ (the $M=1$ protocol with $N=2m-1$).

**Conjecture 6.1 (dichotomy).** $e_2(m)=\Theta(m^{-\alpha})$ for some $\alpha\in[2,4]$.
- $\alpha=2$ means the PBT upper bound is ε-optimal and $Q_\varepsilon=\Theta_d(\varepsilon^{-1/2})$.
- $\alpha=4$ means it is loose and $Q_\varepsilon=\Theta_d(\varepsilon^{-1/4})$.
- The branch's results $\beta\in[0,2]$ and $Q=\tilde O(\varepsilon^{-1/(2+\beta)})$ correspond to $\alpha=2+\beta$.

*Evidence so far (branch).*
- ABABAB beats BBBBAB at $q=6$ ($[0.0050,0.0066]$ against $\ge0.0095$, `proofs/11` and `proofs/16`).
- The either-unitary boundary achieves $O(\varepsilon^{-1/3})$.

Both favour $\alpha>2$ on the boundary. Nothing yet decides it on the interior (genuinely non-unitary $A$ and $B$).

**Route to α = 4 (upper bound): realise the product law.** The bilinear identity
$$S[A,B]=S[\tilde A,B]+S[A,\tilde B]-S[\tilde A,\tilde B]+S[A-\tilde A,B-\tilde B]$$
has error $\|A-\tilde A\|\cdot\|B-\tilde B\|\sim m^{-2}\cdot m^{-2}$ when both channels are PBT-stored with $m$ calls. Each of the three main terms is cheap: one real call plus a stored copy. The obstruction is the $-1$ weight.
- *Concrete test:* is there a CPTP comb whose output is within $O(m^{-4})$ of the right-hand side without the last term? A necessary condition is that the three-term combination is CP up to $O(m^{-4})$. With $\tilde A=A\circ T_m$, $\tilde B=B\circ T_m$ and $T_m$ near-depolarizing, it equals $S[A,B]-S[a',b']$ with $a'=A\circ(\mathrm{id}-T_m)$. That is a second-order perturbation of a channel, and is CP up to its own size. So the necessary condition holds. What is missing is a *physical* mechanism, for example a heralded fallback that corrects the $(\tilde A,\tilde B)$ branch.
- *First numerical experiment:* at $d=2$, take $m$-port PBT stores for both and optimise only the final $(1,1)$ "combiner" comb by SDP. Its Choi matrix is $256\times256$, which is feasible. Measure the error exponent on a grid of qubit channels. If the combiner reaches $O(m^{-3})$ or better, the fixed-d exponent is not $1/2$.

**Route to α = 2 (lower bound): the imbalance inequality.**
- *Target:* $\frac1N\le c\sqrt\varepsilon\cdot M^{o(1)}$, or even $\frac1N\le c\sqrt\varepsilon\,\mathrm{polylog}(M)$.
- *Plan:* generalise the QC-CC(1,N) witness of `proofs/11` (ASB-38(2)) by averaging over the $A$-slots *before* taking the $B$-derivative. In $y$ alone, at $x=1$ (all $A$-slots filled with the true unitary $A$), $r(1,\cdot)$ is a degree-$N$ polynomial with bounded coefficients. Theorem 4.1 then gives $|N\,\mathrm{Tr}[M_G\bar W^{(A)}]-1|\le100N\varepsilon\Lambda$, where $\bar W^{(A)}$ is an $(M,1)$ comb with $A$ hard-wired.
- *Missing step:* a leakage bound for $(M,1)$ combs with $A$ hard-wired that does not grow with $M$. For unitary $A$ this fails, because the 3-call trick is exact. So the hard instance must have $A$ non-unitary and *unknown to the filler*. Concretely, average over a Haar family of $A$ as in ASB-28, and control the information the $M$ filler calls carry about that $A$ via the dSAR converse ASB-19 ($F\le(n+1)/d^2$). This is the cleanest-looking path to $\Omega(\varepsilon^{-1/2})$ at fixed d, but it needs a $d$ large enough that storage is hard. So it naturally gives $\Omega(\min(d^2,\ \varepsilon^{-1/2}))$-type statements, which links §6 to §7.

---

## 7. The d-direction: Ω(d²) at constant ε

**Candidate hard family [HEURISTIC].** Unflagged two-outcome mixtures $A=\tfrac12(\mathrm{id}+\mathrm{Ad}_U)$ and $B=\tfrac12(\mathrm{id}+\mathrm{Ad}_V)$ with $U,V$ Haar. Write $f,g\in\{0,1\}$ for the hidden "fire" bits. Then
$$\mathcal S[A,B]=\tfrac14\sum_{f,g}\mathrm{Ad}\big(|0\rangle\langle0|\otimes V^gU^f+|1\rangle\langle1|\otimes U^fV^g\big).$$
Fixed order is off by $\approx\tfrac14$ (the $f=g=1$ term). Flagged versions are easy (repeat-until-fire relabelling; the branch's flagged barrier $O(d/\varepsilon^2)$, ASB-33).

**Computation: why the 3-call trick fails here [PROVED].** Consider $(A,B,A)$ with the target routed through call 1 (branch 0) or call 3 (branch 1), and a dummy $|d\rangle$ through the other.
- Branch coherence survives only on $f_1=f_3$.
- When $f_1\ne f_3$, the two branches leave the dummy in $|d\rangle$ and $U|d\rangle$. For Haar $U$ and large $d$ these are nearly orthogonal, so the dummy *nearly flags the mismatch*.
- Post-selecting on the dummy returning to $|d\rangle$ projects branch 0 onto $f_3=0$ and branch 1 onto $f_1=0$. These are different events. The resulting state is a mixture of $|{+}\rangle V\psi$ (weight ½), $|0\rangle VU\psi$ (¼) and $|1\rangle UV\psi$ (¼). The coherent $f=g=1$ term is lost entirely.
- So "almost-flags" on dummies cannot be transferred to the target. The fire event must be *reused at two times*, which is the defining feature of storage.

**Conjecture 7.1 (coherent time-shift needs storage).** Let a QC-CC comb make $M$ calls to $A=\tfrac12(\mathrm{id}+\mathrm{Ad}_U)$ ($U$ Haar) and $N$ calls to $B$ as above. If it simulates $\mathcal S[A,B]$ to error $\varepsilon\le\varepsilon_0$, then $\min(M,N)\ge c\,d^2$, or more weakly $MN\ge c\,d^4$.

*Why single-oracle reductions fail.* If $V$ is known to the comb, $\mathcal S[A,B]$ costs one call to $A$ via the known dilution of $B$. So no reduction can supply one of the channels itself. Any reduction must keep *both* channels unknown to the simulator, and treat its own knowledge of $V$ as post-processing only.

*Proposed route.* Define *interleaved-retrieval SAR*: $n$ calls to an unknown $U$, where a retrieval input may enter *between* calls, but $U$ must be applied to it coherently with a fire event shared with an earlier call.
1. Prove a $(n+1)/d^2$-type converse for it, extending Yoshida et al.'s $n\le d-1$ result and ASB-19.
2. Show that the $f=g=1$ coherence of a switch simulator on the 2-mixture family implements this task with $n\le M$.
3. Steps 1 and 2 would give $M=\Omega(d^2)$ at constant ε, closing the d-gap to $\Theta(d^2)$ at constant ε.

---

## 8. Status table

| Claim | Status |
|---|---|
| $\min MN=\Theta_d(\varepsilon^{-1/2})$ at fixed d (Prop. 3.1) | PROVED (from branch results plus embedding) |
| ε-gap is exactly the balancing question (Cor. 3.2) | PROVED |
| Bounded-Bernstein Markov lemma, $25n\eta\Lambda$ (Thm 4.1, Cor. 4.2) | PROVED |
| Its scale $n\eta\log(1/\eta)$ is tight; constant ≈ 3.8 | NUMERICAL (LP) |
| Improved qubit asymptotic constants (0.1248 / 0.1425 / 0.2151) | PROVED (ε→0 limits) |
| Leakage Cauchy–Schwarz, not Markov, is the binding step | PROVED (analysis of `proofs/11`) |
| Interior-Bernstein shortcut fails (probe-and-difference) | PROVED |
| Balancing dichotomy $\alpha\in[2,4]$ and both routes | CONJECTURE plus plan |
| Unflagged 2-mixtures need Ω(d²); time-shift needs storage | HEURISTIC / CONJECTURE |
| D² balanced optimum ≈ 14/(q+1)^4, so α = 4 on D² (§10.1) | NUMERICAL (branch data, q ≤ 6) |
| Wider qubit families harder at q = 2; their exponent unknown (§10.2) | NUMERICAL (partial) |
| Three-protocol PBT identity and quasi-comb Q = O(d²ε^{-1/4}) (§10.3) | PROVED, given ASB-06 |
| Linear/bounded lower-bound methods cannot beat d²ε^{-1/4} (Cor. 10.2) | PROVED |
| Exact (1,1) switch when one channel is teleportation-covariant (§10.4) | PROVED (sketch) |
| Physical comb with error O(1/(MN)^2) at M ≈ N | CONJECTURE (favoured) |
| Axis-exact comb with one retrieval per store plus one fresh call each | HEURISTIC: infeasible; SDP too large to confirm here (§10.6) |

## 9. Files in this folder

- `switch-gap-analysis.md`: this write-up.
- `lp_bernstein_markov.py` and `lp_bernstein_markov.out`: univariate LP check of Theorem 4.1.
- `lp_bivariate.py` and `lp_bivariate.out`: bivariate LP check (partial: n = 6, 12).
- `comb_sdp.py`, `comb_sdp2.py`: definite-order qubit comb SDP (minimax Choi trace distance to $\mathcal S_+$); `comb_sdp2.py` is the lower-memory version.
- `run_general.py`, `run_hard.py`, `run_sym.py`, `run_small.py` with outputs `general.out`, `sym.out`, `small.out`: the §10.2 runs.
- `check_inclusion_exclusion.py`: numerical check of the §10.3 identity at d = 2, 3.
- `qcqc_su2.py`: SU(2)-reduced QC-QC SDP with restricted orders (validated as in §10.6).
- `cross_fo.py`, `pairing_sdp.py`, `pairing_ansatz.py`, `tilted_d2.py`, `tilted_fast.py` (+ `tilted_corner.out`): §10.7 checks.
- `cross_exact_sdp.py`: the §10.5 axis-exactness test (too large for 16 GB with cvxpy; see §10.6).
- `either_unitary.py`, `first_order.py`, `corner_anatomy.py`, `pair_probe.py` (+ `either_unitary.out`, `first_order.out`, `anatomy.out`, saved combs `W_*.npy`): §10.8.
- `d_algebra.py`, `dephase_only.py` (+ `dephase.out`): §10.9.
- `gen_corner.py` (+ `gen.out`, `glob.out`, `adg.out`): general-channel fixed-order comb solver; families `d2`, `ad`, `gen1` (corner), `d2g`, `sym`, `adg` (global grids), `pauliB` (§10.11g check). Env `SCS_LS=qdldl` avoids an MKL loading failure.
- `corner_scan.py` (+ `abab_scs8.out`): compressed $\mathbb D^2$ corner solver; `SOLVER=clarabel` for the exact interior-point solver (needs more than 10 GB at q = 4).
- `role_class.py`, `pattern_probe.py`, `rprofile.py`, `bern_lp.py`, `bern_lp2.py` (+ `pattern_*.out`, `Wgrid_*.npy`): §10.10 probes; `bern_lp*.py` is the rejected pattern LP.


---

## 10. Round 2: which side is true, and a quasi-protocol at ε^{-1/4}

### 10.1 The branch's own data decay like (q+1)^{-4} **[NUMERICAL]**

These are the balanced-schedule SDP values on the full bidisk $\mathbb D^2$ ($X$-Schur $A$, $Z$-Schur $B$, control $|+\rangle$), from `proofs/16` §5.4. "mid" is the bracket midpoint and "adv" the certified adversarial value.

| q | schedule | mid | $(q+1)^4\cdot$mid | adv | $(q+1)^4\cdot$adv |
|---|---|---|---|---|---|
| 2 | AB | 0.173268 | 14.03 | 0.173586 | 14.06 |
| 3 | BAB | 0.056440 | 14.45 | 0.058108 | 14.88 |
| 4 | ABAB | 0.024016 | 15.01 | 0.024801 | 15.50 |
| 5 | BABAB | 0.011498 | 14.90 | 0.012323 | 15.97 |
| 6 | ABABAB | 0.005787 | 13.89 | 0.006826 | 16.39 |

- With the shift fixed at 1, a least-squares fit of $\varepsilon=C(q+1)^{-\alpha}$ gives $\alpha=3.98$ (mid) and $\alpha=3.82$ (adv). With a free shift, $\alpha=4.82$ (mid) and $3.88$ (adv). By contrast $q^2\varepsilon$ falls steadily, from 0.69 at $q=2$ to 0.21 at $q=6$, so $\alpha=2$ does not fit.
- The branch's corner table shows the same thing: at matched $\lambda=1/(M+1)$, $(M+1)^2(N+1)^2\cdot$mid *decreases* as turns are added (for example ABBA 0.390, then BABAB 0.288). In the branch's corner language that is $\beta\ge2$, which by its Corollary 3.1 is exactly the $\varepsilon^{-1/4}$ case.
- **Reading.** On $\mathbb D^2$ the balanced optimum behaves like $14/(q+1)^4$. So on this family the proven $\Omega(\varepsilon^{-1/4})$ is very likely tight, and the conjectured exponent of §6 is $\alpha=4$. Two consequences follow. A proof of $\Omega(\varepsilon^{-1/2})$ at fixed $d$ must use channels outside $\mathbb D^2$. Or, if $\mathbb D^2$ is representative, the PBT upper bound is loose by $\varepsilon^{-1/4}$.
- *Caveat.* Only $q\le6$ is available, and the adv column rises slowly ($14.1\to16.4$). An exponent of 3.5 is not excluded.

### 10.2 An independent comb SDP, and families outside D² **[NUMERICAL, partial]**

`comb_sdp.py` / `comb_sdp2.py` set up the definite-order comb SDP directly. The comb $W$ is on $P\otimes I_1O_1\cdots I_qO_q\otimes F$ with $F=C\otimes T$, with the standard causal trace conditions. The objective is the minimax, over a finite set of channel pairs, of the normalized-Choi trace distance to $\mathcal S_+$. Solver: SCS via cvxpy.

- **Validation.** On the five $\mathbb D^2$ points $\{0,\pm1,\pm i\}^2$, AB gives 0.17324. The branch's full-disk AB is 0.173268, so the code agrees.
- **Wider families at q = 2 (AB).**

| test set | pairs | AB minimax error |
|---|---|---|
| $\mathbb D^2$ corners (X-type $A$, Z-type $B$) | 25 | 0.1732 |
| symmetric $\mathbb D^2$: both slots from {X-Schur, Z-Schur} at $\{0,\pm1,\pm i\}$ | 81 | 0.2079 |
| 10 channels: amplitude damping (3 bases), rotations about X, Y, Z, identity, 3 random | 100 | 0.2235 (BA: 0.2235) |
| the 10 above plus X/Z-Schur at $i$, $-1$, 0 (16 channels) | 256 | 0.2511 |
 So $\mathbb D^2$ is *not* the hardest qubit family; it is about 30% easier at $q=2$.
- **What failed.** The $q=3$ runs (a 512×512 complex comb) exceed the 16 GB memory here with a generic solver once the test set is representative. Small test sets are not representative (the four-pair $\mathbb D^2$ set gives only 0.052 at AB). So the decay *exponent* outside $\mathbb D^2$ is still unmeasured. Measuring it needs the branch's symmetry reduction (its 32-dimensional compression) extended to a symmetric family, or a first-order solver with sparse causal constraints.

### 10.3 The three-protocol PBT identity and a quasi-comb at O(d²ε^{-1/4}) **[PROVED, given ASB-06]**

**Setup.** Let $T_N$ be the optimal covariant deterministic PBT channel with $N$ ports. It is depolarizing: $T_N=(1-p_N)\,\mathrm{id}+p_N\,\mathcal R$, where $\mathcal R(\rho)=\mathrm{Tr}(\rho)\,I/d$ and $p_N=\frac{d^2}{d^2-1}\big(1-F_{\rm ent}(T_N)\big)\le\frac{d^2}{d^2-1}\cdot\frac{2a_d^2}{(N-1)^2}$ (`proofs/02`). Write $\tilde A=A\circ T_M$ and $\tilde B=B\circ T_N$. By ASB-06 (and its mirror image), three supermaps are exactly realizable by QC-CC combs:
- $P_A=\mathcal S[\tilde A,B]$ with $M$ calls to $A$ and 1 call to $B$;
- $P_B=\mathcal S[A,\tilde B]$ with 1 call to $A$ and $N$ calls to $B$;
- $P_{AB}=\mathcal S[\tilde A,\tilde B]$ with $M$ calls to $A$ and $N$ calls to $B$. Both are stored, so either order can be retrieved.

**Lemma 10.1 (bilinearity).** For fixed control, $\mathcal S[A,B]$ extends to a bilinear map of the Choi matrices $(J_A,J_B)$. *Proof.* The two diagonal blocks are $B\circ A$ and $A\circ B$. The cross block is $\sum_jB_j\,A(\rho B_j^\dagger)$, which is linear in $A$ as a linear map and linear in $B$ through $\sum_jB_j\otimes\bar B_j$. None depends on the Kraus choice. $\square$

**Theorem 10.1.** Exactly,
$$P_A+P_B-P_{AB}=\mathcal S[A,B]-p_Mp_N\,\mathcal S\big[A-A\circ\mathcal R,\;B-B\circ\mathcal R\big],$$
and $\tfrac12\|P_A+P_B-P_{AB}-\mathcal S[A,B]\|_\diamond\le4\,p_Mp_N$.

*Proof.* Expand each term by Lemma 10.1 with $\tilde A=(1-p_M)A+p_M\,A\circ\mathcal R$ and $\tilde B$ likewise. The coefficient of $\mathcal S[A,B]$ is $(1-p_M)+(1-p_N)-(1-p_M)(1-p_N)=1-p_Mp_N$. The coefficients of $\mathcal S[A\circ\mathcal R,B]$ and $\mathcal S[A,B\circ\mathcal R]$ are each $p_Mp_N$, and that of $\mathcal S[A\circ\mathcal R,B\circ\mathcal R]$ is $-p_Mp_N$. The error term is $p_Mp_N$ times a signed sum of four switch channels, and each has half-diamond norm 1. $\square$

*Check.* `check_inclusion_exclusion.py` verifies the identity for random qutrit and qubit channels with residual about $10^{-16}$.

**Corollary 10.1 (quasi-simulation).** Pick each of $P_A,P_B,P_{AB}$ with probability $1/3$ and reweight the outcome by $(+3,+3,-3)$. This is an unbiased quasi-probability simulation of $\mathcal S$ to error $4p_Mp_N$, with sampling overhead $\gamma=3$ and at most $M+1$ calls to $A$ and $N+1$ to $B$ per run. Taking $M=N$ with $4p_M^2\le\varepsilon$ gives
$$q_{\rm quasi}=O\big(a_d\,\varepsilon^{-1/4}\big)=O\big(d^2\varepsilon^{-1/4}\big).$$
At fixed $d$ this matches the physical lower bound $\Omega(\varepsilon^{-1/4})$.

**Corollary 10.2 (barrier).** The affine combination $W_A+W_B-W_{AB}$ is not known to be a comb, but it lies in the affine hull of QC-CC combs (so it satisfies every *linear* causal constraint), and it has quasi-probability weight 3. Hence any lower-bound argument that uses only those linear constraints plus a norm bound cannot give more than $\Omega(d^2\varepsilon^{-1/4})$. Examples are polynomial, Bernstein or Markov arguments, including Theorem 4.1. A proof of $\Omega(\varepsilon^{-1/2})$ at fixed $d$ must therefore use the positivity $W\succeq0$ in an essential way. The branch's leakage step (`J ⪰ 2αβ W_{--}`) does use positivity, but only reaches $\varepsilon^{-1/4}$.

### 10.4 Exactness when one channel is teleportation-covariant **[PROVED, sketch]**

If $A$ is teleportation-covariant ($A(\sigma_m\rho\sigma_m^\dagger)=\sigma_{m'}A(\rho)\sigma_{m'}^\dagger$; for qubits, any Pauli channel), then $\mathcal S[A,B]$ is exact with one call to each, for **arbitrary** $B$.

1. Call $A$ on half of $|\Phi^+\rangle$ to store its Choi state.
2. Call $B$ once at a fixed time, routing the target into it coherently: in branch 0 it gets the stored $A$'s output port, and in branch 1 the raw input.
3. Gate-teleport the target into the stored $A$ before $B$ (branch 0) or after $B$ (branch 1), then apply the Pauli correction.

Both branches leave identical garbage: a Bell state on the measured pair, with a uniformly distributed outcome. Covariance turns the correction into a Kraus-level unitary mixing that is the same in both branches. So the output is $\mathcal S[A',B]$ for a Kraus representation $A'$ of $A$, which equals $\mathcal S[A,B]$.

This explains why $\mathrm{Re}\,c$ (Pauli dephasing) is free on $\mathbb D^2$, and it is what makes the three-protocol combination plausible: the error should only appear when *both* channels are far from programmable.

### 10.5 Where this leaves the gap, and the next step

- **Fixed $d$, ε-exponent.** The evidence now favours $Q_\varepsilon=\Theta_d(\varepsilon^{-1/4})$. There are three supports: (i) the $\mathbb D^2$ fit; (ii) the quasi-comb achieves it; (iii) any proof of $\varepsilon^{-1/2}$ needs a genuinely positivity-based argument on a family outside $\mathbb D^2$.
- **Open step (upper bound).** Turn Theorem 10.1 into a physical comb. Equivalently: find a CPTP QC-CC$(M,N)$ comb within $O(p_Mp_N)$ of $P_A+P_B-P_{AB}$. A cleaner first target is an SDP for the best *physical* comb that uses PBT stores of size $m$ for both channels plus one "combiner" comb with $(1,1)$ fresh calls. Its size is independent of $m$ once the stores are replaced by their depolarized effective channels, which makes it feasible at $d=2$. If its error scales as $m^{-4}$, the gap at fixed $d$ closes to $\Theta(\varepsilon^{-1/4})$.
- **A sharper reduction of that open step [PROVED].** Suppose a comb $\mathcal C$ makes one retrieval from each PBT store (effective channels $\tilde A$, $\tilde B$, usable in coherently controlled order as in ASB-06) plus a constant number of fresh calls. Its output is *bi-affine* in $(p_M,p_N)$: $O=O_{00}+p_MO_{10}+p_NO_{01}+p_Mp_NO_{11}$, because the comb is linear in each store's Choi matrix and $\tilde A$ is affine in $p_M$. So if $\mathcal C$ is **exact on the two axes** ($p_M=0$ or $p_N=0$), its error is automatically at most $4p_Mp_N=O(d^8/(MN)^2)$, which gives a *physical* $Q_\varepsilon=O(d^2\varepsilon^{-1/4})$. By affinity it suffices to check the endpoints. The ε-gap at fixed $d$ therefore closes, on the upper-bound side, if this **finite, exact** problem is feasible:
  $$\mathcal C(A,B;A,B)=\mathcal C(A\circ\mathcal R,B;A,B)=\mathcal C(A,B\circ\mathcal R;A,B)=\mathcal S[A,B]\quad\text{for all channels }A,B.$$
  Here the first two arguments are the stores and the last two the fresh calls. In words: the comb must be exact whenever at most one store has been fully depolarized, without knowing which. $P_B$ satisfies the first two conditions and $P_A$ the first and third, but neither satisfies all three. At $d=2$ this is a QC-QC feasibility SDP with four operations, two of them with free order (Wechs–Dourdent–Abbott–Branciard characterization). I have not set it up yet. That is the next concrete step.
- **d-dependence.** The quasi-protocol costs $d^2\varepsilon^{-1/4}$, against the physical lower bound $d^{23/18}\varepsilon^{-1/4}$. No new progress on the $d^{23/18}$ versus $d^2$ gap this round. §7's storage conjecture remains the route.


### 10.6 Round 3: running the axis-exactness test **[NUMERICAL infrastructure; HEURISTIC conclusion]**

**What was built.** `qcqc_su2.py` is a QC-QC SDP (Wechs–Dourdent–Abbott–Branciard characterization) for qubit operations with a restricted set of orders. It reduces every block by the comb's covariance. The covariance was checked numerically: the comb is invariant under $\bar U_P\otimes(U_I\otimes\bar U_O)^{\otimes\text{ops}}\otimes 1_C\otimes U_T$, and the target transforms by $\bar U_P\otimes U_T$. In the frame rotated by $\sigma_y$ on $P$ and every $O_k$, the comb is $U^{\otimes n}$-invariant, so every block lives in the Schur–Weyl basis. `cross_exact_sdp.py` sets up the three axis conditions of §10.5 with operations $a$ (A-store), $b$ (B-store), $A$, $B$, with fresh $A$ before fresh $B$.

**Checks passed.**
- Trivial one-operation identity supermap: error $<10^{-8}$.
- Two operations, free QC-QC: the switch is exact (error $10^{-10}$).
- Two operations in fixed order AB: the unreduced solver reproduces 0.17324 on the $\mathbb D^2$ points. The covariant solver gives 0.3364, which is the value over the whole conjugation orbit of those points. A cross-check on 4 random rotations was started but stopped to free memory.
- Unit tests of the reduced partial-trace and identity-insertion maps agree to $10^{-15}$.

**Where it stopped.** The four-operation instance has 10 qubits plus the control. Even after the SU(2) reduction, cvxpy builds dense coefficient blocks of size about $8100\times8100$ for each reduced partial trace, and the run was killed at 14 GB. A rerun with a single channel pair (one constraint tuple) still failed under a 12 GB cap: cvxpy's canonicalization built a sparse matrix with about $1.3\times10^8$ nonzeros. So the bottleneck is the comb's own linear constraints, not the number of test channels. Making it fit needs a sequentially coupled (Yamanouchi) multiplicity basis, in which these maps are sparse. That is a few hours of solver engineering, not a conceptual obstacle.

**Heuristic expectation: one retrieval per store is not enough.** Take unitary $A,B$. A fully depolarized store is then the *fixed* channel $\mathcal D$, independent of the unitary.
- In case 1, any amplitude of the target routed through store $a$ is replaced by $I/2$. Exactness therefore forces the target's path to avoid $a$. The comb then needs the $A$-Kraus operator in both branches from the fresh call, which is $P_B$.
- In case 2, the target must avoid $b$ symmetrically, which forces $P_A$.
- One comb cannot avoid both stores, because then the target sees only fresh $A$ then fresh $B$ in definite order, and stores used only on ancillas do not help (the $UVU$ trick needs the store on the target in one branch). Interference between the two route types cannot repair a route through a depolarized store, because that route carries no information about the input.

This is not yet a proof: "the target's path" has to be made precise for general QC-QC combs, including teleportation-like uses of a store on half of an entangled pair. If it holds, the physical $\varepsilon^{-1/4}$ route needs either more fresh calls per store retrieval or a different, non-axis mechanism. The $\mathbb D^2$ numerics (§10.1) suggest some mechanism exists, at least on that family.


### 10.7 Round 4: structure of axis-exact protocols, and two caveats

**Lemma 10.3 (a cut store is ignored completely) [PROVED].** Let $C$ be any supermap (no causal assumption is needed) with a slot $a$ and other slots. Suppose that for some unitaries $A,B$ in the other slots, inserting the replacement channel $R$ (output $I/d$) into $a$ gives exactly the switch $S[A,B]$. Then $C$ outputs $S[A,B]$ whatever channel $X$ is inserted into $a$.
*Proof.* Purify $C$ to $|w\rangle\!\rangle$. For a channel $X$ with Kraus operators $K_k$, the output is $\sum_k \mathrm{Tr}_E |w*K_k\rangle\!\rangle\langle\!\langle w*K_k|$, and $|w*K\rangle\!\rangle$ is linear in $K$. The target $S[A,B]$ is pure, $|V_{AB}\rangle\!\rangle$. So every term must be $|V_{AB}\rangle\!\rangle\otimes|e(K_k)\rangle$. The Kraus operators $|i\rangle\langle j|/\sqrt d$ of $R$ span $M_d$, so by linearity $|w*K\rangle\!\rangle=|V_{AB}\rangle\!\rangle\otimes|e(K)\rangle$ for every $K\in M_d$. Trace preservation then gives $\sum_k\|e(K_k)\|^2=1$ for any channel $X$. $\square$
Consequence for §10.5: the cut-axis conditions are equivalent to $C(X,B;A,B)=S[A,B]$ and $C(A,Y;A,B)=S[A,B]$ for all channels $X,Y$ and all unitaries $A,B$.

**Proposition 10.4 (normal form for unitaries) [PROVED].** Let $\Omega(X,Y,Z,T)$ be the multilinear pure operator of a four-slot comb (stores $a,b$ get $X,Y$; fresh $A,B$ get $Z,T$). If the comb is axis-exact for unitaries, then
$$\Omega(X,Y,Z,T)=V_{Z,T}\otimes n(X,Y)+\Delta(X,Y,Z,T),$$
where $n$ is bilinear with $\|n(X,Y)\|=1$ for unitaries, and $\Delta$ is antisymmetric under $X\leftrightarrow Z$ and under $Y\leftrightarrow T$.
*Proof sketch.*
1. Lemma 10.3 gives $\Omega(X,B,Z,B)=V_{Z,B}\otimes e_{Z,B}(X)$ for unitary $Z$.
2. Along the unitary curve $Z=\cos\theta\,I+i\sin\theta\,\sigma_z$, linearity in $Z$ and the linear independence of $V_{I,B}$ and $V_{\sigma_z,B}$ force $e$ to be independent of $Z$.
3. As a function of $B$, the expression is a holomorphic quadratic of tensor rank one whose first factor $V_{Z,B}$ is linear. Unitaries are Zariski-dense, so the second factor is linear: $e_B(X)=\ell(X,B)$.
4. The same argument for $Y$ gives $m(A,Y)$. Agreement at $(A,B,A,B)$ gives $\ell=m=:n$.
5. Polarizing the two quadratic identities gives the symmetric parts of $\Omega$ in $(Y,T)$ and in $(X,Z)$. They agree with those of $V_{Z,T}\otimes n(X,Y)$. $\square$
So the whole difficulty sits in $\Delta$. $\Delta=0$ is the ideal switch on the fresh pair, which causality forbids (fresh A comes first). $\Delta$ has to remove the $T$-before-$Z$ part of the $|0\rangle$ branch while keeping $\Omega$ an isometry.

**Per-pair test is feasible [NUMERICAL, `cross_fo.py`].** Plug fixed unitaries $X,Y$ into the stores. The result is a fixed-order comb $Z\to T$ that would have to be exact on the cross $\{(Z,Y)\}\cup\{(X,T)\}$. For every pair tried (identity, Paulis, generic rotations), an exact such comb exists (residual $<10^{-7}$). So no impossibility proof can work one store-content at a time. It has to use the fact that $\Omega$ is linear in $X$ and $Y$. This refutes the routing heuristic of §10.6 as a proof strategy.

**The natural ansatz fails [NUMERICAL, `pairing_sdp.py`].**
- The ansatz: in each control branch, the target gets one A-type and one B-type slot, and the other two slots go into $n(\cdot,\cdot)$. The coefficients are forced by Prop. 10.4 up to one parameter $s$, with the causal term removed.
- $\Omega^\dagger\Omega$ depends linearly on $G=L^\dagger L$, so isometry is an SDP in $G$.
- With 300 random unitary 4-tuples (constraint rank 256, full), the best worst-case residual is about 0.19 for $s\in[0.5,0.7]$. It is larger elsewhere on the real line and for the complex $s$ tried.
- An earlier fit with 60 samples looked feasible, but those constraints were underdetermined. A fresh-sample check exposed this.
So any axis-exact comb, if one exists, must route three or more slots through the target in some term.

**Is $\mathbb D^2$ an unusually easy family? Mostly no [NUMERICAL, `tilted_fast.py`].**
- Concern: `xschur(a)` is an X-rotation composed with X-dephasing, and `zschur` likewise for Z. Their Kraus operators commute with a Pauli, close to the teleportation-covariant case, so the fast balanced decay might be special to $\mathbb D^2$.
- (Correction to an earlier draft: the branch's $\varepsilon^{-1/4}$ lower bounds are proved on 1-Pauli gate sets (ASB-38/58) and on Haar mixtures (ASB-28/83), not on $\mathbb D^2$ alone.)
- Test: the tilted bidisk $\mathbb D^2_\theta$. $A$ is a Schur channel in the X basis, and $B$ is a Schur channel about the Bloch axis $(\sin\theta,0,\cos\theta)$.
  - $\theta=0$ is the branch's family.
  - At $\theta=45^\circ$ the two axes share no Pauli symmetry.
  - Every slot is still a Schur channel in its own basis, so the branch's exact diagonal-slot compression (proofs/11, Prop. 1) applies unchanged. Only the target moves.
  - The compressed solver reproduces the branch's AB value 0.17324 and the known $\mathbb D^2$ ABAB level.
- Fixed-order values on the corner grid $\{0,\pm1,\pm i\}^2$:

| $\theta$ | AB ($q=2$) | BAB ($q=3$) | ABAB ($q=4$) |
|---|---|---|---|
| $0^\circ$ | 0.1732 | 0.0558 | 0.0237 |
| $45^\circ$ | 0.1214 | 0.0301 | 0.0122 |

- Successive ratios at $45^\circ$ are 4.03 and 2.46. The $(q+1)^{-4}$ law predicts 3.16 and 2.44, and a $q^{-2}$ law predicts 2.25 and 1.78. So the tilted family decays at least as fast as $\mathbb D^2$ and is easier in absolute terms.
- The balanced advantage is therefore not a Pauli-symmetry artefact. CONJECTURE B ($\mathrm{err}\ge c/\max(M,N)^2$) loses its main motivation for Schur-type families. The evidence now points more firmly to $\varepsilon^{-1/4}$ being the truth at fixed $d$, with the missing piece on the protocol side.

**Where a protocol has to come from [HEURISTIC].** Store-based constructions (one dPBT retrieval per store) appear stuck at first order (§10.6–10.7): independent unheralded failures cannot cancel physically. The numerically optimal combs are short fixed-order alternating schedules $(AB)^k$ with no PBT. In the branch's language they realize the corner rate $\delta=O(\lambda^2/m^\beta)$ with $\beta\ge2$. So the most promising route to a physical $\varepsilon^{-1/4}$ protocol is an explicit alternating circuit, the branch's own open problem 1 in proofs/11, not a PBT combination. In ABAB the two natural Kraus pairings (share $B_1$, or share $A_2$) are each hurt by disjoint single noise events, which is the same inclusion–exclusion pattern as §10.3. What the optimal combs seem to exploit beyond that is the $H_{XZ}^\perp$ leakage the branch recorded.

**Literature update.** arXiv:2611.16229 ("Infinite or indefinite", Nov 2026) proves exact simulation impossible for any finite number of calls, an $\Omega_\varepsilon(d^{1/4})$ approximate lower bound at fixed $\varepsilon$, and an $O(d^2/\varepsilon)$ dPBT upper bound. It cites Goldin's $\Omega(d^{1/3})$ and Cheng's exact no-go. The branch's $O(d^2/\sqrt\varepsilon)$ and $d^{23/18}\varepsilon^{-1/4}$ are stronger in $\varepsilon$ than anything stated there. That paper lists the dependence on noise strength and Kraus rank as open, which is exactly this gap.

### 10.8 Round 5: the corner problem reduces to one term, and routing protocols cannot reach it

**Lemma 10.5 (flip decomposition) [PROVED].** On $\mathbb D^2$, write $c_A=r_Ae^{i\phi_A}$. Then $A_{c_A}=\mathrm{Ad}_{U_X(\phi_A)}\circ\big((1-p_A)\,\mathrm{id}+p_A\,\mathrm{Ad}_X\big)$ with $p_A=(1-r_A)/2$, and likewise $B_{c_B}=\mathrm{Ad}_{U_Z(\phi_B)}\circ\big((1-p_B)\,\mathrm{id}+p_B\,\mathrm{Ad}_Z\big)$.
*Proof.* The X-Schur kernel of the right side is $\frac{1+r}{2}[[1,e^{i\phi}],[e^{-i\phi},1]]+\frac{1-r}{2}[[1,-e^{i\phi}],[-e^{-i\phi},1]]=[[1,c],[\bar c,1]]$. $\square$
- So each call is an unknown rotation followed by an independent Pauli flip (a "kick") with probability $p\le\lambda/2$ on the corner $\mathcal R(\lambda,\lambda)$.
- The switch is linear in each channel's Choi matrix, so $\mathcal S_2[A,B]=\mathbb E_{x,z}\,\mathcal S_2[U X^x,\,V Z^z]$ with a single kick pair. A comb with $M,N$ calls sees independent kicks on every call.

**What the known protocols get wrong, in this language [PROVED].**
- *ABA routing* (system through $A_1$ before $B$ in control branch 0, through $A_2$ after $B$ in branch 1, the unused $A$-call fed $|+\rangle$) is exact on all unitary pairs. Its only error comes from a kick on $A_1$ but not $A_2$ or the reverse: first order in $p_A$.
- *Fixed order with estimated commutator* (the branch's $\mathcal C_{\rm coh}$, Lemma 4.1) has no first-order kick error. It fails only when both online calls kick: the order is the same in both branches, so the anticommutation phase $Z_C$ never appears. That gives the exact $\frac14\eta_A\eta_B$ term.
- Hence on the corner, with $\lambda\asymp1/m$, Cor. 3.1 needs every error term to be $O(\lambda^a m^{-b})$ with $a+b\ge4$. The obstruction is exactly the **double-kick term**: a comb must produce the control phase $Z_C^{xz}$ correctly on average over its $MN$ pairs of calls (weight $1/(MN)$ per pair suffices), with first-order kick errors $O(m^{-3})$.
- Note that pure Pauli flips alone are easy: one call each on half of a Bell pair reveals both kicks, and the switch of known Paulis is then exact. The difficulty is only the mix: a kick is a rotation by $\pi$ about the same axis as the unknown rotation, so any measurement that reveals the kick also removes the rotation, at first order in $\phi$.

**Proposition 10.6 (routing protocols cannot beat $\beta=0$) [PROVED, sketch].** Take any comb in which a register (traced at the end, possibly prepared depending on the control) chooses which $A$-call and which $B$-call the system passes through in each control branch, every unused call receives an eigenstate of $X$ (for $A$) or of $Z$ (for $B$), and for each register value the two branches either use the same order or opposite orders. Then on $\mathcal R(\lambda,\lambda)^2$ its error is $\ge c\lambda^2$ for an absolute $c>0$ and all small $\lambda$, whatever $M,N$.
*Proof sketch.* Let $w$ be the register weight with opposite orders.
- *Opposite-order values.* Branch 0 needs the $A$-call before the $B$-call and branch 1 the reverse, so the two branches differ in their $A$-call or their $B$-call: $W_A+W_B\ge w$, where $W_S$ is the weight on which the $S$-calls differ. Coherence survives only between equal register values. A single kick on a call the system uses in one branch only multiplies that branch's operator by $X$ (or $Z$) and the other branch's by an eigenvalue $\pm1$. At $A=\mathrm{Xflip}(p_A)$, $B=\mathrm{id}$ the first-order off-diagonal error is $W_A\,p_A\,[-\rho-X\rho X+\bar\sigma X\rho+\bar\sigma'\rho X]$ with $|\bar\sigma|,|\bar\sigma'|\le1$, of trace norm $\ge W_Ap_A$ on $\rho=|0\rangle\langle0|$; same-order values and matched calls contribute nothing at this point. With the $B$ analogue, some axis point with $p=\lambda/2$ has error $\ge c_1 w\lambda$.
- *Same-order values.* At a unitary pair $(U_X(\lambda),U_Z(\lambda))$ the opposite-order part is exact, and the same-order part applies one fixed order in both branches, missing the commutator: error $\ge c_2(1-w)\lambda^2$.
- So the error is $\ge\max(c_1w\lambda,\,c_2(1-w)\lambda^2)\ge c\lambda^2$. $\square$
- So ABA-type routing, any superposition or mixture of routings, and the store-based protocols of §10.6–10.7 built from them never give $\beta>0$. Plain fixed order already reaches $O(\lambda^2)$.

**Exact unitaries plus first-order noise is impossible for two calls each [NUMERICAL, `first_order.py`].** Requiring a comb to be exact on all unitary pairs and also exact to first order in both noise radii (radial derivatives on $|c_A|=|c_B|=1$):
- ABA: exact on unitaries and first order in $B$ (violation $2\times10^{-9}$), but not in $A$ (0.149);
- every two-calls-each order is infeasible: ABAB 0.0506, BABA 0.0506, ABBA 0.0729;
- three calls each (BABAB) is running.
In polynomial terms, a feasible comb would have output $P\equiv T \bmod (u_A,u_B)^2$ with $u=z\bar z-1$; the SDP shows no such realisable $P$ exists at $q=4$.

**Neither unitary is exact either [NUMERICAL, `either_unitary.py`].** The best worst-case error over $\{A\text{ unitary}\}\cup\{B\text{ unitary}\}$ is AB 0.1356, BAB 0.0505, ABA 0.0505, ABAB 0.0220. It decays at about the full-disk rate (successive ratios 2.7 and 2.3), so the either-unitary boundary is not where the difficulty sits.

**Where this leaves the corner problem.** The branch's matched-corner data track $MN\cdot\mathrm{err}/\lambda^2\approx0.25$–$0.32$, i.e. $\varepsilon_{\rm cor}\approx\lambda^2/(4MN)$, the lower bound. So numerically optimal combs do suppress the double-kick term like $1/(MN)$, by a mechanism that is neither routing nor "estimate then fixed order". Identifying that mechanism is the single remaining step to an explicit $\tilde O(\varepsilon^{-1/4})$ protocol on $\mathbb D^2$.

### 10.9 Round 6: the local second-order problem

**Lemma 10.7 (a kick is half the second rotation derivative) [PROVED].** For a slot whose channel is $A_c$, write $D:=i[X,\cdot\,]$ acting at that slot. Then $\mathrm{Ad}_X=1+\tfrac12D^2$, $D^3=-4D$, and the slot acts as
$$A_c \;=\; 1+aD+bD^2,\qquad a=\tfrac12\operatorname{Im}c,\quad b=\tfrac14(1-\operatorname{Re}c).$$
In the compressed-slot kernel language this is $\mathrm{jdiag}(c)=J_1+a\,(2J_i)+b\,(-4J_r)$ with $J_1=\mathrm{jdiag}(1)$, $J_r=\begin{psmallmatrix}0&1\\1&0\end{psmallmatrix}$, $J_i=\begin{psmallmatrix}0&i\\-i&0\end{psmallmatrix}$.
*Proof.* $D$ has eigenvalues $0$ on the diagonal blocks of $X$ and $\pm2i$ on the off-diagonal blocks; $\mathrm{Ad}_X$ is $1$ and $-1$ there, and $A_c$ multiplies the two off-diagonal blocks by $c,\bar c$. Match the three eigenvalues. $\square$
Write $b=\tfrac12a^2+\nu$. Unitaries are exactly $\nu=0$, and $\nu\approx p/2=(1-r)/4$ is the noise.

**Consequence: the corner problem at small $\lambda$ is a second-order problem.** A comb with $M$ $A$-slots and $N$ $B$-slots outputs $L\prod_{j}(1+a D_j+bD_j^2)\prod_k(1+a'E_k+b'E_k^2)\,\omega$, multi-affine in the slots. The target is $(1+aD+bD^2)(1+a'E+b'E^2)\tau$.
- All terms of first order in $(a,\nu,a',\nu')$ involve one channel only. The switch with one identity channel is fixed order, so **plain AB is exact at first order**; first-order exactness costs nothing.
- Hence $\varepsilon_{\rm cor}(\lambda)=\kappa_2(M,N)\lambda^2+O(\lambda^3)$, where $\kappa_2$ is the best worst-case size of the second-order defect among first-order-exact combs. With $\mathfrak D=\sum_jD_j$, $C_D=\mathfrak D^2-\sum_jD_j^2$ (and the same for $B$), the second-order defect is
$$\tfrac12a^2\,LC_D\omega+\tfrac12a'^2\,LC_E\omega+aa'(L\mathfrak D\mathfrak E\omega-DE\tau)+(\text{the }a\nu',\ \nu a',\ \nu\nu'\text{ and same-channel }\nu^2,\ a\nu\text{ terms}),$$
and the double-kick term is $\nu\nu'\,(L\sum_jD_j^2\sum_kE_k^2\,\omega-D^2E^2\tau)$.
- A sufficient condition for $\beta=2$ on the corner is $\kappa_2=O(1/(MN))$ together with third-order coefficients $O(1/m)$. The branch's lower bound says $\kappa_2\ge\Omega(1/(MN))$, so the open question is only whether the matching scaling is reachable.

**What the optimal combs do at second order [NUMERICAL, `d_algebra.py` on the saved $\lambda=0.1$ corner combs].** Trace-norm defects (target double-kick coefficient has size 16):

| comb | $DE$ (order swap) | $\nu\nu'$ (double kick) | $C_E$ | first-order defects |
|---|---|---|---|---|
| AB | 2.51 | 8.09 | 0 | ≤ 0.14 |
| BAB | 0.52 | 4.27 | 1.20 | ≤ 0.07 |

So the optimal BAB comb is close to first-order exact, halves the double-kick defect, cuts the order-swap defect five-fold, and pays with a coherent cross-call term $C_E$ (an $a'^2$ error). It is not unitary-exact: it trades unitary second order against noise second order, all at order $\lambda^2$. That is why the "unitary-exact plus first-order" test of §10.8 is stricter than what $\beta=2$ needs.

**Pure flips are trivially exact [NUMERICAL, `dephase_only.py`].** Restricting the corner to $\phi=0$ (Pauli dephasing pairs), AB already has error $<10^{-9}$, as the Bell-pair argument predicts. The whole difficulty is the rotation sharing its generator with the kick.

**Lemma 10.8 (same-path combs with Clifford frames miss the double kick) [PROVED].** If both control branches send the system through the same $A$-call and the same $B$-call in the same order, with any control-dependent Clifford frames in between, then the relative phase between branches for kicks $(x,z)$ is $s_X^x s_Z^z$, linear in the kicks, or the branches decohere. The target phase is $(-1)^{xz}$, so the double-kick defect is the full $16$. *Proof.* Propagate the kick Paulis through the frames; both branches meet the kicks in the same order, so branch $b$ ends with $F_b(Z)^zF_b(X)^x$. Coherence needs $F_1(P)=\pm F_0(P)$, giving a linear phase. $\square$ This covers the branch's $\mathcal C_{\rm coh}$ and its variants.

**Where this leaves the corner problem.** Every proved class (routing, Prop. 10.6; same path with frames, Lemma 10.8; estimate then fixed order) stays at $\beta=0$, while the numerically optimal combs reach $\kappa_2\approx1/(4MN)$ for $MN\le6$. Closing the gap on $\mathbb D^2$ now means constructing first-order-exact combs with $\kappa_2=O(1/(MN))$ for all $M,N$. The trade seen in BAB (order-swap and double-kick defects shrink while a coherent cross-call term $C_E$ appears) is the pattern any such construction has to follow.

### 10.10 Round 7: a general-channel corner solver, the flip picture, and what an "either side succeeds" mechanism can and cannot be

**A sparse general-channel corner solver [NUMERICAL infrastructure, `gen_corner.py`].** It solves the corner minimax for any qubit channel family (comb on the full $4^q$ slot space, sparse link and partial-trace maps, SCS tolerance from `SCS_EPS`). Families: `d2` (Schur points $\{1,1-\lambda,e^{\pm i\lambda},(1-\lambda)e^{i\lambda}\}$ on both sides), `ad` (amplitude damping toward $|+\rangle$ composed with a rotation about the same axis), `gen<seed>` (random Lindbladians $e^{\lambda L}$). Validation: `d2` AB gives $\kappa_2=0.46147$ against $0.46134$ from the compressed solver.

$\kappa_2=\mathrm{err}/\lambda^2$ at $\lambda=0.1$ (and $0.05$):

| schedule | d2 | ad | gen1 |
|---|---|---|---|
| AB | 0.461 (0.496) | 0.423 (0.467) | 0.439 (0.501) |
| BAB | 0.119 (general solver), 0.140 (compressed) | 0.0325 | 0.0834 |

So at $q=2$ the three families are within 10% of each other, and at $q=3$ amplitude damping is four times easier than $\mathbb D^2$. The two $\mathbb D^2$ BAB values disagree by 15%. [CHECKED] The exact interior-point solver (Clarabel) reproduces the compressed value 0.14041, so the gap is real: the compressed (diagonal) reduction is lossy at $q=3$, which would make the branch's $\mathbb D^2$ values conservative (still valid upper bounds on the optimum).

**One $A$-call schedules on $\mathbb D^2$ [NUMERICAL, compressed solver, $10^{-5}$].** $\kappa_2$: AB 0.46, BAB 0.12–0.14, BBAB 0.081, BABB 0.103, ABBB 0.359; and ABAB 0.0294 at tolerance $10^{-5}$, which is wrong: a rerun at $10^{-8}$ gives 0.0528 (SCS stopped at its iteration cap, so this is still approximate). The loose-tolerance $q\ge4$ values (ABAB 0.0294, BABAB 0.0148) undershoot and are withdrawn; $MN\kappa_2$ on this set reads 0.46, 0.28, about 0.21 for AB, BAB, ABAB. Placement matters a lot (ABBB is four times worse than BBAB). The $M=1$ sequence 0.46, 0.13, 0.081 falls a little faster than $1/N$. Comparison with ASB-78 Thm. 3 [CHECKED]: my 5×5 corner set contains Thm. 3's 8 points, so the theorem applies to it. Its limit $(\sqrt{MN}+\sqrt{MN+4})^{-2}$ is a $\lambda\to0$ statement; at $\lambda=0.1$ the Taylor term $\tfrac23 MN(M^2+N^2)\lambda^2$ in inequality (2) weakens it to about 0.028 for ABAB and 0.008 for BABAB, so there is no conflict with either the corrected 0.0528 or the withdrawn values. The fixed-$\lambda$ values at $q\ge4$ already sit in the crossover regime ($\lambda\max(M,N)$ is not small) and should not be read as the $\lambda\to0$ constant.

**The flip picture [PROVED, from Lemma 10.5].** On $\mathbb D^2$ each $A$-call is $U_X(\phi+\pi a_k)$ with independent flips $a_k\sim\mathrm{Bern}(p)$, $p=(1-r)/2$, and each $B$-call is $U_Z(\psi+\pi b_l)$, $b_l\sim\mathrm{Bern}(p')$. The target uses one flip $a$ and one flip $b$, shared by both control branches. Equivalently $A=rU_X(\phi)+(1-r)\,\mathrm{Deph}_X$, and expanding every call this way writes any comb's output as $\sum_{S,S'}r^{|S|}(1-r)^{M-|S|}r'^{|S'|}(1-r')^{N-|S'|}\,\mathrm{Out}(S,S')$, where $\mathrm{Out}(S,S')$ is the comb run with rotations on the calls in $S,S'$ and the (known) dephasings elsewhere.

**Exact flip-parity checks [PROVED].** Since $U_X(\phi)^\dagger=ZU_X(\phi)Z$, two $A$-calls $i,j$ give $U_X(\phi_i)\,Z U_X(\phi_j)Z=X^{a_i\oplus a_j}$ (up to phase): applied to $|0\rangle$ this reads out $a_i\oplus a_j$ exactly, whatever $\phi$ is. The same holds for $B$ with $X$-conjugation. So flip parities are learnable, but only by consuming the two calls involved.

**Why the two-call trick fails at first order, exactly [PROVED].** In the order $A_1BA_2$ with ancilla $|0\rangle$ (branch 0: target $B$ then $A_2$, $A_1$ on the ancilla; branch 1: target $A_1$ then $B$, $A_2$ on the ancilla), the coherence term is $\sum_a p(a)^2K_a\rho K_a'^\dagger$ instead of $\sum_a p(a)K_a\rho K_a'^\dagger$. Splitting into $T_\pm=K_0\rho K_0'^\dagger\pm K_1\rho K_1'^\dagger$, the $T_-$ coefficient is exactly right ($r/2$) and the $T_+$ coefficient is $(1+r^2)/4$ instead of $1/2$. The defect $(1-r^2)/4\cdot T_+$ comes entirely from the events $a_1\neq a_2$. It would vanish if the comb knew $a_1\oplus a_2$ after $A_2$: then $X$ after $A_2$ in branch 0 and $X$ on the ancilla in branch 1 restore full coherence with flip $a_1$. But that parity is carried only by calls 1 and 2 themselves, which are in use on the target and the ancilla, so it cannot be learned. The same count holds for any fixed-order placement $A\ldots B\ldots A$: coherence holds iff the flip parities of the two target sets agree, because the ancilla parity difference equals the target parity difference.

**No pattern-wise OR from route superpositions [PROVED].** In ABAB one can route branch 1 through $(A_1,B_1)$ (coherent with branch 0 iff $a_1=a_2$) or through $(A_2,B_2)$ (coherent iff $b_1=b_2$). Superposing the two routes with a which-route register gives, per flip pattern, coherence equal to the average of the two overlaps, so $\tfrac12$ when only one condition holds, not 1. In $\pm1$ variables $s=(-1)^{a_1\oplus a_2}$, $t=(-1)^{b_1\oplus b_2}$ the OR function is $(3+s+t-st)/4$; its $-st$ coefficient is the negative weight of the quasi-comb (§10.3). This matches the numerics: the optimal ABAB comb (`pattern_probe.py`) is near-correct on the four "pure" patterns (all-rotation or all-dephasing per side: errors 0.022–0.024 against the grid optimum 0.0237) and far off on mixed patterns (0.17–0.67). In the $r$-picture (`rprofile.py`) its error is flat, 0.019–0.029, over the whole square $r,r'\in[0,1]$, while the AB comb's error grows linearly in $r$ from 0.046 to 0.173. So the optimal combs work by balanced polynomial cancellation across patterns (equioscillation in $(r,r')$), not by a physical "either side succeeds" event.

**Polynomial reading [HEURISTIC].** In the $r$-expansion, the linear coefficient on each side can only carry fixed-order-type terms unless the comb stores a call (see the next item), so the switch-type term $rr'$ must be approximated by other monomials. In one variable this is the Markov problem (error $\asymp 1/M^2$, extremal $(T_M(2x-1)-(-1)^M)/(2M^2)$); in two variables the product of the two one-variable extremals gives $\asymp1/(4M^2N^2)$, and restricting to small $r'$ shows that this is optimal for the linear relaxation. This reproduces the $q^{-4}$ law of §10.1 at $M=N$.

**A pattern LP that turned out too strict [REJECTED].** Imposing "zero switch coherence in every pattern with at most one rotation per side" and $|\text{coherence}|\le1$ per pattern gives, for $M=1$, error $\approx 1/(4N\ln N)$ (`bern_lp.py`, `bern_lp2.py`: $N\ln N\cdot$err $=0.246,0.251,0.254$ at $N=32,64,128$). That would contradict the PBT upper bound at $M=1$. The flaw: port-based teleportation stores a single rotation call and applies it at either time, so a pattern with exactly one rotation among $N$ $B$-calls does carry switch coherence (weight $1/N$). The "at most one call per side means fixed order" rule holds only for combs that use no other calls of that channel.

**Mechanisms checked and rejected this round.**
- Heralded (probabilistic) PBT with a fallback: on failure the input has already leaked into ports processed by $A$ (marginal argument), so the fallback cannot recover it.
- Magic-state injection or fan-out phase kickback of the rotation: leaves a Pauli frame ($Z^o$ for the $X$ family) that flips the rotation sign with probability $\tfrac12$, a first-order error.
- Heralding at the store level: a heralded Choi state is the same resource as a fresh call made in advance, so it adds nothing.
- "Corner protocol plus PBT correction": gives $\lambda\cdot p$, i.e. corner exponent $\beta=1$ only, because $A\circ R$ is far from $A$ even when $A\approx\mathrm{id}$.
- Verifying stores before use: PBT failures are not discrete events, so there is nothing to verify.

**Where this leaves the gap.** At fixed $d$ every piece of evidence (the $\mathbb D^2$ fit, flat equioscillating optimal combs, generic families matching $\mathbb D^2$ at $q=2$, the quasi-comb) points to $Q_\varepsilon=\Theta_d(\varepsilon^{-1/4})$, so the open step is an explicit physical comb whose error is a product of two one-sided polynomial errors. This round shows that such a comb cannot work pattern by pattern; it has to realise the product by averaging over flip patterns.

### 10.11 Round 8: where the hard channels can live, and why simple routing cannot reach $\varepsilon^{-1/4}$

**(a) Mixed-unitary channels [PROVED, one line].** If $A=\sum_a p_a\,\mathcal U_a$ and $B=\sum_b q_b\,\mathcal V_b$ with Kraus operators $\sqrt{p_a}U_a$, $\sqrt{q_b}V_b$, then $\mathcal S_+[A,B]=\sum_{a,b}p_aq_b\,\mathcal S_+[\mathcal U_a,\mathcal V_b]$, because the switch uses the same Kraus index in both branches. So on $\mathbb D^2$ (and every Pauli family) the target is an average of unitary switches, each exact with $2A+1B$; all error comes from different calls drawing independent flips.

**(b) Algebra of the three products [IDENTITY].** Write a channel in the doubled representation $\hat A=\sum_i K_i\otimes\bar K_i$. Then $A\circ B\leftrightarrow \hat A\hat B$ (product in $\mathrm{End}\otimes\mathrm{End}$), $B\circ A\leftrightarrow\hat B\hat A$, and the switch's coherent term $X\mapsto\sum_{ij}K_iL_jXK_i^\dagger L_j^\dagger$ is the product in $\mathrm{End}\otimes\mathrm{End}^{\mathrm{op}}$: the ket side multiplies in the order $AB$ and the bra side in the order $BA$. A fixed-order comb applies each call's ket and bra factor at the same time, so it can only produce this mixed product when some call's ket and bra halves are applied at different times relative to the other channel.

**(c) Corner reduction for every near-unitary channel, any $d$ [PROVED, sketch].** Let $A=\mathcal U\circ A'$, $B=\mathcal V\circ B'$ with $\hat U,\hat V$ known estimates of the unitary parts. Branch 0 is $\hat U A'\hat V B'=\hat U\hat V\,(\hat V^\dagger A'\hat V)\,B'$ and branch 1 is $\hat V B'\hat U A'=\hat V\hat U\,(\hat U^\dagger B'\hat U)\,A'$. Known unitaries can be inserted before and after each call under control of the switch qubit, and the final $\hat U\hat V$ versus $\hat V\hat U$ is a controlled known unitary. So $\mathcal S_+[A,B]$ equals a known controlled unitary composed with a *framed* switch of the near-identity channels $A',B'$ (each branch sees its own known conjugation of each channel). With one call each placed at fixed times and branch-dependent conjugations, every call is used in both branches, so this framed switch is exact to first order in the distance $\mu$ of $A',B'$ from the identity; its error is $\kappa_2^{\rm fr}(M,N)\mu^2+O(\mu^3)$. Estimating $\hat U$ to precision $\delta$ costs $O(1/\delta)$ calls when the dissipation is $\lesssim\delta$. Together with ASB-69 (full-rank interior channels cost only $O(\log 1/\varepsilon)$ at fixed $d$), the near-unitary part of $\mathrm{CPTP}_2^2$ reduces to the framed corner exactly as Cor. 3.1 of `proofs/16` does for $\mathbb D^2$.

**(d) The part of the boundary nobody has reduced [OBSERVATION].** For qubits the expensive channels are the rank-deficient ones (ASB-69 makes full-rank ones cheap). Rank one is (c). On $\mathbb D^2$ the rank-two points $|c|<1$ are cheap because of the Schur covariance (`proofs/16` Thm. 2). For general qubit channels, rank-two and rank-three boundary channels far from every unitary (for example amplitude damping $\gamma\approx\tfrac12$ in an unknown frame) are covered by neither reduction. This is the most concrete place left to look for a family harder than $\mathbb D^2$.

**(e) Routing combs are stuck at $\beta=0$ [SKETCH].** Call a comb *routing* if in each branch the target passes through exactly one $A$-call and one $B$-call and every other call acts on a register that is discarded (the ancilla trick, the "which-call" superpositions of Round 7). Expand near the identity, $A=\mathrm{id}+\lambda\mathcal L_A$ with jump operators $M_k$, $B$ with $N_l$. The $\lambda^2$ jump–jump part of the coherent term is $\sum_{kl}M_kN_l\,\rho\,M_k^\dagger N_l^\dagger$. The environment index of a jump is contracted only between the ket and bra halves of the *same* call. In a routing comb a call that acts on the target in both branches does so at one time, so it cannot sit after the $B$-call on the ket side and before it on the bra side. A call that acts on the target in one branch only meets the ancilla on the other side and contributes only the one-sided term $\langle a|M_k|a\rangle^{*}M_k$. So the crossed jump–jump term is never produced, with weight independent of $M,N$. The step still missing [OPEN] is to show that the one-sided substitutes and the other $\lambda^2$ terms cannot fit it for some fixed family; if that holds, the $\lambda^2$ error of routing combs stays bounded below by a constant. Consequence: any comb reaching corner error $o(\lambda^2)$ as $M,N$ grow, and hence any $\varepsilon^{-1/4}$ algorithm, must move a call's action in time relative to the other channel (teleportation, storage-and-retrieval or something new). The $\mathbb D^2$ optimal combs at $q\ge3$ must already do this.

**(f) Inclusion–exclusion restated [IDENTITY].** For any known reference pair $(A_0,B_0)$: $\mathcal S_+[A,B_0]+\mathcal S_+[A_0,B]-\mathcal S_+[A_0,B_0]=\mathcal S_+[A,B]-\mathcal S_+[A-A_0,B-B_0]$. With $B_0$ known, $\mathcal S_+[A,B_0]$ is exact from one $A$-call (we hold $B_0$'s environment). So any *physical* comb whose output equals this affine combination would give error quadratic in the distance to $(A_0,B_0)$. The PBT quasi-comb of Round 6 is the case where $A_0,B_0$ are the port-teleported versions. The whole question is whether the $-1$ weight can be absorbed physically.

**(g) Teleportation time-shift is exact for Pauli channels [PROVED; NUMERICAL check 0 to $10^{-10}$, family `pauliB`].** Let $B$ be a Pauli channel (Kraus $\sqrt{q_j}\sigma_j$). Call $B$ once at the start on half of a Bell pair. In branch 0 teleport the target into it first, apply the Pauli correction, then call $A$; in branch 1 call $A$ on the target, then teleport. Since $\sigma_m\sigma_j\sigma_m=(-1)^{\langle m,j\rangle}\sigma_j$, the coherently stored Bell outcome register ends in $|\chi_j\rangle=\tfrac12\sum_m(-1)^{\langle m,j\rangle}|m\rangle$, which depends only on $B$'s Kraus index $j$ and is therefore the same in both branches. So the coherent term is exactly $\sum_{ij}K_iL_j\rho(L_jK_i)^\dagger$: the fixed-order comb $B\to A$ with one call each implements $\mathcal S_+[A,B]$ exactly for every channel $A$ and every Pauli channel $B$ (also $\mathcal W_1\circ B\circ\mathcal W_2$ with known unitaries, and Weyl–Heisenberg channels in any $d$). `gen_corner.py pauliB BA` returns $-1.4\times10^{-10}$ on 4 random $A$ (Kraus rank 1 to 4) × 4 random Pauli $B$; the order $A\to B$ returns 0.044. This is a time-shift of the kind (e) says is needed; it is very likely known in the teleportation-covariance literature. For a general $B$ the same circuit implements the Pauli twirl of $B$, so the error is the non-Pauli part of $B$. Consequence for hard families: both channels must carry noise or unknown rotation that is not Pauli-covariant. $\mathbb D^2$ does (unknown rotations); so does amplitude damping in an unknown frame.

**(h) Frame-corrected teleportation [PROVED, sketch].** If the teleportation corrections are conjugated by a known unitary $\hat V$, the circuit of (g) is exact for every $B=\hat V\circ\mathcal P$ with $\mathcal P$ a Pauli channel. With $\hat V$ an unbiased estimate whose error $\Delta$ has a symmetric law, averaging over the estimate cancels the first-order term, and the implemented channel is $B$ followed by extra known-axis dephasing of strength $O(\mathbb E\Delta^2)$. Heisenberg estimation with $K$ calls gives $\mathbb E\Delta^2=O(K^{-2})$, so this route gives error $O(K^{-2})$: the same $\varepsilon^{-1/2}$ as PBT. Like PBT, it is exactly "the switch of a slightly noisier channel"; turning two such errors into their product still needs the $-1$ weight of (f).

**(i) Mixing noisier switches cannot give a product [PROVED].** Let each available exact primitive implement $\mathcal S_+[A\circ\mathcal N_k,B\circ\mathcal N'_k]$ with known noise $\mathcal N_k=\mathrm{id}+n_k$ (PBT gives depolarizing, (h) gives dephasing). For any weights $w_k\ge0$, $\sum_k w_k\mathcal S_+[A\mathcal N_k,B\mathcal N'_k]=\mathcal S_+[A,B]+\mathcal S_+[A\bar n,B]+\mathcal S_+[A,B\bar n']+O(n^2)$ with $\bar n=\sum_kw_kn_k$. Taking $B=\mathrm{id}$ gives $\mathcal S_+[A\bar n,\mathrm{id}]=|+\rangle\langle+|\otimes A\bar n$, which is nonzero unless $\bar n=0$; and for noise channels ($n_k=\eta_k(\mathcal P_k-\mathrm{id})$, $\eta_k\ge0$, $\mathcal P_k\neq\mathrm{id}$) $\bar n=0$ forces every $w_k\eta_k=0$, because each $n_k$ strictly lowers the entanglement fidelity. So the first-order error survives, and its size is the primitives' own error. A product error needs some ingredient that acts like *less* noise than a call, i.e. a form of channel purification, which none of the known primitives supplies.

**(j) A purification ingredient exists, but its weights need the unknown noise level [DIRECTION, not a result].** On $\mathbb D^2$ the Choi state of $\mathrm{Schur}(re^{i\varphi})$ has the two maximally entangled eigenvectors $(|00\rangle\pm e^{i\varphi}|11\rangle)/\sqrt2$ (in its own basis) with weights $(1\pm r)/2$. Projecting two Choi copies onto the symmetric subspace succeeds with probability $(1+\mathrm{Tr}\rho^2)/2\ge3/4$, uses only calls (a failure costs calls, never the target), and the kept copy is the Choi state of $\mathrm{Schur}(r'e^{i\varphi})$ with $r'=4r/(3+r^2)>r$ (eigenvalues map as $\lambda\mapsto(\lambda+\lambda^2)/(1+\mathrm{Tr}\rho^2)$): the same rotation, less dephasing, still trace preserving [NUMERICAL check at $c=0.7e^{0.4i}$: success 0.8725, $|c'|=0.8024=4r/(3+r^2)$, marginal $I/2$]. So, unlike (i), there is a primitive that moves noise the other way, and a positive mixture of "purer" and "noisier" virtual channels can cancel the first-order term of (i). The catch: the mixing weight that cancels it is (gain of purification)/(added noise), and the gain $r'-r=r(1-r^2)/(3+r^2)\approx(1-r)/2$ is unknown. Estimating it puts the first-order term back at the size (added noise) × (relative error of the estimate). With the frame-corrected teleportation of (h) (added noise $\sim K^{-2}$ near the boundary) this is at best a modest improvement, and only away from the corner. A fixed-weight version also fails: every purification level has gain factor $g(r)=r'/r\ge1$ with $g(1)=1$, so at the unitary end no positive mixture can offset the added noise. The gain vanishes exactly at the corner, which is where the exponent is decided (`proofs/16` Cor. 3.1). So this lead does not touch the crux.

**(k) Wider families at three calls [NUMERICAL, `gen_corner.py`, SCS qdldl, global grids at $\lambda=1$].** `sym` (D² points plus random frames on both sides): $AB=0.2079$, $BAB=0.0620$, a drop of ×3.35, against ×3.07 for $\mathbb D^2$ (0.173 → 0.0564, branch values). `adg` (amplitude damping $g=\tfrac12$ in four phase frames, plus full damping): $AB=0.0828$, $BAB=0.0096$, a drop of ×8.7. Neither decays more slowly than $\mathbb D^2$, so neither is a candidate for a harder family. `rax` at the corner (dephasing along four axes off the coordinate axes, the same set on both sides, $\lambda=0.1$, value divided by $\lambda^2$): $\kappa_2(AB)=0.198$, $\kappa_2(BAB)=0.0954$, so $MN\kappa_2=0.198,\,0.191$, flat, i.e. $\kappa_2\approx0.19/(MN)$. That is the same $1/(MN)$ law the $\mathbb D^2$ corner shows ($MN\kappa_2=0.46,0.28,0.21$ for $q=2,3,4$), which means $\beta=2$ and $\varepsilon^{-1/4}$ again, not a harder family. The same-solver $\mathbb D^2$ global $BAB$ run hit its time limit; the branch value 0.0564 stands. Caveat: these are finite grids, and a comb can partly identify which member it faces, which makes finite families look easier as $q$ grows; the comparison is suggestive, not a bound.

**Where this leaves the gap.** The $\mathbb D^2$ data (branch global values, ASB-61 continuous adversarial search) fit $\varepsilon\approx14/(q+1)^4$ for $q=2,\dots,7$, which points to $\Theta(\varepsilon^{-1/4})$ on $\mathbb D^2$, matching the lower bound there. So closing the $\varepsilon$-gap from below needs a family outside $\mathbb D^2$, and (d) says where to look; closing it from above needs a physical comb that time-shifts calls, by (e). Neither is done. After (k), every family tried (D², random frames, damping in several frames, dephasing along off-axis directions) decays at least like $1/(MN)$ at the corner, so the evidence now leans to the upper bound being the loose side at fixed $d$: the most likely truth is $\Theta_d(\varepsilon^{-1/4})$, and the missing piece is an explicit comb, with (e), (g), (i) and (j) as the constraints any such comb must meet: it must time-shift calls, and it must reduce noise rather than add it, with a gain that does not vanish at the unitary corner.


### 10.12 Round 9: the teleportation quasi-comb on $\mathbb D^2$ and what a physical version would need

**Context from the branch (`proofs/20` Lemma 4.1, Thm. 4a).** On $\mathbb D^2$ with sign-symmetrised offline phase estimates ($e_S=\sin^2(\delta_S/2)$, $\mathbb E e_S=O(m^{-2}+\eta_S^2)$), the coherent circuit $\mathcal C_{\rm coh}$ has error $\le\frac14\eta_A\eta_B+2\eta_Ae_B+2\eta_Be_A+4e_Ae_B$. Only the pure-noise term $\frac14\eta_A\eta_B$ keeps the symmetric diagonal $\eta_A\asymp\eta_B\in[\varepsilon^{1/2},\varepsilon^{1/3}]$ at $\varepsilon^{-1/2}$. That term is exactly the case §10.11(g) solves: with both frames known, $A,B$ are known-axis Pauli channels and the teleportation comb is exact. So the question is whether the two mechanisms can be combined.

**(a) Two exactness targets [PROVED, short].** Work in the estimated frames, $A''=U_X(\sigma_A\delta_A)\circ\mathrm{Deph}_X(p_A)$, $B''$ likewise, and write $T$ for the Pauli twirl. The framed switch $F[A'',B'']=\mathcal S_+[A,B]$ is bilinear in the Choi operators.
- If a comb is exact on {known-axis Pauli pairs} ∪ {(identity, any rotation)} ∪ {(any rotation, identity)}, its sign-averaged error on $\mathbb D^2$ is $O(\eta_Ae_A+\eta_Be_B+\eta_Ae_B+\eta_Be_A+e_Ae_B)$, which with Stage 0 of `proofs/16` gives $\tilde O(\varepsilon^{-1/3})$ on all of $\mathbb D^2$ (it removes the diagonal exception of Thm. 4a).
- If a comb is exact on {(Pauli $A''$, any $B''$)} ∪ {(any $A''$, Pauli $B''$)} (call this set $\mathcal R_X$), its sign-averaged error is $O(e_Ae_B)$ with no noise term at all, which gives $\tilde\Theta(\varepsilon^{-1/4})$ on $\mathbb D^2$.
Both follow from the multilinear expansion: the error vanishes on the stated sets, the coherent parts $A''-T(A'')$, $B''-T(B'')$ are exactly odd in $\delta$, and the frame-dependence of the error map changes by $O(\delta)$ between $\sigma=\pm1$.

**(b) The quasi-comb that meets the second target [PROVED].** Teleporting $B$ (§10.11g, in the frame $\hat V$) implements $F[A'',T(B'')]$ exactly for every $A''$; teleporting $A$ implements $F[T(A''),B'']$; teleporting one and twirling the other inline implements $F[T(A''),T(B'')]$. Each uses one call of each channel online. By bilinearity
$F[A'',T(B'')]+F[T(A''),B'']-F[T(A''),T(B'')]=F[A'',B'']-F[A''-T(A''),\,B''-T(B'')]$,
and after sign-averaging the remainder is $\mathcal S_+[A-\mathbb E_\sigma\hat U_\sigma T(\hat U_\sigma^\dagger A),\,B-\cdots]$ with each factor $O(e)$ (it is $U_X(\phi)[\mathrm{Deph}_X(p)-\mathrm{Deph}_X(p+2e(1-2p)(1-e))]$). So the weights $(1,1,-1)$ give error $O(e_Ae_B)=O(m^{-4})$ on all of $\mathbb D^2$, independent of $\eta$. This is a one-call-each, $\mathbb D^2$-specific version of the Round 6 PBT quasi-comb, and it again needs the $-1$ weight.

**(c) Is there a positive comb that does the same? Not with ≤ 4 calls [NUMERICAL].** The quasi-comb is exact on $\mathcal R_X$, so a physical version would be a positive comb exact on $\mathcal R_X$. Compressed $\mathbb D^2$ solver (`reqx.py`, 48 pairs: 4 real × 8 and 4 complex × 4 real points; compressed values are upper bounds on the true optimum): $AB=0.114$, $BAB=ABA=0.040$, $ABAB=0.0157$, $ABABA=0.0065$. General full-space solver on the weaker first target (`gen_corner.py req`, 15 pairs): $AB=BA=0.0854$, $BAB=0.0280$. None is zero, and the $\mathcal R_X$ values are about as large as the plain $\mathbb D^2$ global values ($\approx14/(q+1)^4$), so exactness on $\mathcal R_X$ looks as hard as the problem itself.

**(d) A purification repair of the teleportation comb is too weak on the diagonal [PROVED, sketch].** Teleporting $B$ adds dephasing $2e(1-2p)$ beyond $p$. Purifying two Choi copies first (§10.11j) maps noise $x\mapsto x/2+O(x^2)$, so a mixture with weight $w=4e/p_B$ on the purified version restores noise $p_B$ exactly. The weight needs $p_B$; with an estimate of relative error $\rho$ the residual error is $2e\rho$. On the diagonal, $m\sim\varepsilon^{-1/3}$ calls and $\eta\sim\varepsilon^{1/3}$ give $\rho=\Theta(1)$, so nothing is gained there.


### 10.13 Round 10: the reqX target is as hard as $\mathbb D^2$, one-sided corners saturate, and the d-direction literature

**(a) The exactness target of §10.12(c) decays at the full $\mathbb D^2$ rate [NUMERICAL].** reqX values (compressed solver, 48 pairs) times $(q+1)^4$: $9.2$ ($q=2$), $10.3$ ($q=3$), $9.8$ ($q=4$); the $\mathbb D^2$ global grid gives about $14/(q+1)^4$. The weaker target of §10.12(a) on the full slot space (`gen_corner.py req`): $AB=BA=0.0854$, $BAB=ABA=0.0280$, i.e. $6.9$ and $7.2$ after the same scaling. So asking a comb to be exact only where one channel is a known-axis Pauli channel (or the identity) is not easier in rate than the whole problem; the hard instances already live there. Reading: the quasi-comb's error structure $O(e_Ae_B)$ cannot be inherited from approximate exactness on $\mathcal R_X$ either, because the cross terms with two insertions of $A-T(A)$ and two of $B-T(B)$ carry up to $\binom M2\binom N2$ positions, and a comb at the $1/q^4$ rate is presumably Heisenberg-sensitive, so the bound becomes $O(q^4e_Ae_B)$ and the offline cost returns to $\varepsilon^{-1/2}$ [HEURISTIC].

**(b) One-sided corner $\mathbb D\times\mathcal R(\lambda,\lambda)$ saturates rather than scaling like $\lambda/N^2$ [NUMERICAL, `onesided.py`, compressed solver, $A$ at 7 disk points].** err$/\lambda$: BA $0.226$ ($\lambda=0.1$), $0.248$ ($0.03$); BBA $0.133$, $0.188$, $0.218$ ($\lambda=0.1,0.03,0.01$). As $\lambda\to0$ the first-order coefficient barely moves with $N$ (about $0.25\to0.23$), so the $N$-gain seen at $\lambda=0.1$ is the SAR-type saturation $\min(\lambda,1/N^2)$, not a rate. Consequence: treating the less noisy channel as a corner channel and the other as arbitrary cannot lift the symmetric diagonal of `proofs/20` Thm. 4(a) to $\varepsilon^{-1/3}$; the diagonal needs both channels near the corner at once.

**(c) No positive version of the PBT quasi-comb by splitting off the PBT error [PROVED, short].** If the PBT channels split as $\Lambda=(1-p)\mathrm{id}+p\Lambda'$ (and the same for $B$ with $p'$), then by multilinearity
$W_A+W_B-W_{AB}=(1-pp')\,W_S+pp'\big(W[A,B\Lambda']+W[A\Lambda',B]-W[A\Lambda',B\Lambda']\big)$,
so the negative term reappears with weight $pp'$ on the error parts, against a rank-deficient ideal switch part. This is the reason simple domination arguments fail; any positive version needs null directions of the comb space, and at $q=2$ the reqX test shows none exist on $\mathbb D^2$.

**(d) The d-direction at fixed ε: the most recent literature [READ].** Two recent results are exact no-go theorems without ε-dependence: Bavaresco, Kristjánsson, Murao, Odake, Quintino, Taranto, Yoshida (Nat. Commun. 16, 10216, 2025): no $(k_A+1)$-slot fixed or classically controlled simulation for $n$-qubit mixed-unitary $A$ and unitary $B$ when $k_A\le\max(2,2^n-1)$, i.e. a one-sided $\Omega(d)$ for exact simulation; and Cheng (arXiv:2611.10615): no exact QC-CC simulation with any finite $(M,N)$, already for qubits. Neither gives an approximate bound in $d$, so the constant-ε $d$-gap ($\delta^{3/2}d$ against $d^2$) is still open in the literature; the storage route of Conjecture 7.1 (an interleaved-retrieval converse, building on the $n/d^2$-type SAR bounds of Sedlák–Bisio–Ziman and Yoshida et al.) remains the natural attack.

**(e) The d-direction on Haar mixtures: what a pattern argument gives, and what it would need [PARTLY PROVED, partly CONJECTURE].** Family $A_r=(1-r)\,\mathrm{id}+r\,\mathrm{Ad}_U$, $B_s=(1-s)\,\mathrm{id}+s\,\mathrm{Ad}_V$, $U,V$ Haar on $\mathbb C^d$. By multilinearity a comb's output is $\sum_{S,T}r^{|S|}(1-r)^{M-|S|}s^{|T|}(1-s)^{N-|T|}\,\mathrm{Out}_{S,T}$, where $\mathrm{Out}_{S,T}$ is the comb run with the unitary $U$ on the $A$-calls in $S$, $V$ on the $B$-calls in $T$ and the identity elsewhere. Test with control $|+\rangle$ and the target half of $|\Phi\rangle$, and read the crossing functional $\chi(\omega)=2\,\mathrm{Re}\,\mathrm{Tr}[(|1\rangle\langle0|\otimes|\Psi_{UV}\rangle\langle\Psi_{VU}|)\,\omega]$, $\Psi_{XY}=(XY\otimes1)\Phi$. The target gives $\chi=rs+O(1/d^2)$ after the Haar average, and $|\chi|$ is at most twice the trace distance, so the polynomial $P(r,s):=\mathbb E\,\chi(\text{output})=\sum_{S,T}(\cdots)\,h(S,T)$, $h=\mathbb E\chi(\mathrm{Out}_{S,T})$, must be within $O(\varepsilon)$ of $rs$ on $[0,1]^2$.
- *Patterns with two fired calls of one channel cross for free.* ABA routing with both $A$-calls fired is exact, and so is BAB with both $B$-calls fired; this produces the monomials $r^2s$ and $rs^2$.
- *Single-single patterns need storage [PROVED, short].* For $|S|=|T|=1$, $\chi=2\,\mathrm{Re}\langle a_1|a_0\rangle$ with $\|a_0\|,\|a_1\|\le1$, and one of the two branches must apply $U$ (or $V$) on the other side of the other channel's only call, i.e. retrieve a once-used unitary. Its fidelity is at most the one-call storage-and-retrieval fidelity $O(1/d^2)$ (Bisio et al.; Sedlák–Bisio–Ziman), so $|h(S,T)|=O(1/d)$ by Cauchy–Schwarz.
- *Consequence via Markov only [PROVED].* $\partial_r\partial_sP(0,0)=\sum_{|S|=|T|=1}h(S,T)+O(MN/d^2)=O(MN/d)$, while the target has $1$. The bivariate Markov inequality for degrees $(M,N)$ gives $1-O(MN/d)\le 16M^2N^2\cdot O(\varepsilon)$, i.e. $q\gtrsim\min(\sqrt d,\varepsilon^{-1/4})$. This is weaker than the branch's $\delta^{3/2}d$, because Markov lets the many-fired patterns approximate $rs$ by a polynomial with large alternating coefficients (for instance $h_k=k/M$ on $k\ge2$ fired calls gives error about $1/(eM)$ with no storage at all).
- *What would give $\Omega(d^2)$ [CONJECTURE 10.13, "averaging principle"].* Without storage the comb cannot choose, after the fact, which call carried the target, so the crossing weight of a pattern should be an average over a fixed distribution of call pairs: $P(r,s)\le a\,r^2s+b\,rs^2+\kappa\,rs$ with $a+b\le1$ and $\kappa$ the storage share. Then $\max_{r=s}r^2(1-\kappa-r)=\tfrac4{27}(1-\kappa)^3$ forces $\kappa\ge\tfrac12$ for small ε. If, in addition, the crossing from storage is fidelity-level ($\kappa=O((M+N)/d^2)$, because the two branches' ancilla states must also overlap), this is $M+N=\Omega(d^2)$ at constant ε, matching PBT and closing the constant-ε $d$-gap. With only the amplitude-level bound $\kappa=O((M+N)/d)$ it gives $\Omega(d)$, which the branch already has. Both halves are open; the first is the substantive one (round 7's "average, not OR" computation proves it for routing combs only).

**(f) Why the routing part is believable and what the storage part must be [SKETCH + literature].**
- *Routing part, $d\to\infty$ [SKETCH].* The target enters entangled with an outside reference, so a fire on a call that acts on the target is invisible to the comb; fires are visible only on calls spent on the comb's own probes, and those are independent of the route calls' fires. Hence the amplitude with which the comb routes the target through a given pair of calls $(i,j)$ (call $i$ before the $V$-call in branch 0, call $j$ after it in branch 1) can depend on the probes' fires but not on $f_i,f_j$. At leading order in $1/d$ the Weingarten pairings of a crossing term are exactly such route plans (pair $i$ with the witness on the branch-0 side, $j$ on the branch-1 side, the remaining fired calls matched between the branches), and different plans leave the probes in orthogonal states. So the crossing weight is $\sum_k w_k\,\mathbf 1[i_k,j_k\text{ fired}]$ with $\sum_kw_k\le1$, which averages to $a\,r^2s+b\,rs^2+c\,r^2s^2$ with $a+b+c\le1$. That gives error at least $\tfrac4{27}$ (in crossing units) as $d\to\infty$ for every fixed $M,N$. This alone is not new (the branch's $\delta^{3/2}d$ already sends $Q_\varepsilon\to\infty$), and the crude subleading genus bound $O((M+N)^2/d^2)$ only returns $M+N=\Omega(d)$.
- *Storage part [literature].* The scale needed for $\Omega(d^2)$ is that of probabilistic storage and retrieval: with $N$ uses of an unknown unitary in dimension $d$ the optimal success probability is $N/(N-1+d^2)$, and under covariance parallel storage is optimal among sequential and adaptive strategies (Sedlák, Bisio, Ziman, PRL 122, 170502 (2019)); two-unitary storage is treated in arXiv:2410.23376. What is missing is a converse for *interleaved* retrieval, where the retrieval must reproduce the fire event of a call that the other branch used directly. The precise statement to prove: on the Haar-mixture family, the crossing weight beyond the route plans is at most $C\,(M+N)/d^2$ per unit $rs$. With it, Conjecture 10.13 and the $\Omega(d^2)$ bound at constant ε follow.

**Files.** `reqx.py` (+ `reqx.out`, `reqx5.out`), `gen_corner.py` families `upx` and `req` (+ `req_aba.out`), `onesided.py` (+ `onesided.out`).

### 10.14 Round 11: checks, one correction, and why the mixture family stalls near $d$

**(a) Correction to 10.13(e)/(f) [PROVED for the stated model].** A route plan may fire on a *set* of calls, not only on one pair. For the $r$-mixture the probability that some plan routes coherently is at most $(\max_m m\,r(1-r)^{m-1})^2$, which is $\tfrac14$ at $r=\tfrac12$ against the target $\tfrac12$. So the error floor survives, but the constant $\tfrac4{27}$ in (f) is replaced by the weaker gap $\tfrac12-\tfrac14$ per unit crossing, as $d\to\infty$.

**(b) Learning fidelity [CHECK of ASB-19].** `learnfid.py` computes $\lambda_{\max}$ of the add-box/remove-box matrix on partitions of $n$ with at most $d$ rows. It gives $F_{\rm learn}(n)=(n+1)/d^2$ exactly when $d\ge n+1$, and for $d=2$ it reproduces $\cos^2(\pi/(n+3))$. Nothing new; it confirms the branch's number.

**(c) PBT converse, elementary form [PROVED, folklore].** No-signalling ($\rho_i\le \tfrac1d I\otimes\sigma$) gives entanglement fidelity $\le N/d^2$ for $N$ ports; Christandl et al. (CMP 2021) Cor. 1.6 gives root fidelity $\le\sqrt N/d$ for $N\le d^2/2$.

**(d) One-sided combs [NOT NEW].** Bell-measuring the reference and choosing $V=W P_m^\dagger$ turns branch 0 of a comb with all $A$-calls before all $B$-calls into a learning protocol, so $M\ge(\tfrac12-\delta)^2d^2-1$. This is the branch's ASB-20 (Weyl–Heisenberg teleportation, $q_B\ge d^2(1-\varepsilon)-1$); I withdraw the claim of novelty made in the status line.

**(e) Easy families [PROVED].** (i) $B$ unitary: $B,A,B$ with a probe gives the switch exactly with $N=2$, $M=1$; symmetrically for $A$ unitary (Bavaresco et al., Thm 1). (ii) $A$ measure-and-prepare in a known basis, preparing $U|i\rangle$: fill a stash with $U|i\rangle$ using $d$ calls, then a free coherent simulation of $A$; exact. (iii) Commuting Kraus sets ($L_jK_i=K_iL_j$): sequential $A$ then $B$ is exact with one call each. So a hard family needs both channels non-unitary, non-commuting, and with unknown structure in both bases.

**(f) Unknown-basis measure-and-prepare pairs [COMPUTED].** For $K_i=|u_i\rangle\langle v_i|$, $L_j=|x_j\rangle\langle y_j|$ with four independent Haar bases, the Choi cross term is $\frac1d\sum_{ij}\langle y_j|u_i\rangle\langle x_j|v_i\rangle\,|x_j\bar v_i\rangle\langle u_i\bar y_j|$, an orthonormal expansion, so its trace norm is $\frac1d\sum_{ij}|\langle y_j|u_i\rangle||\langle x_j|v_i\rangle|\to\pi/4$. These entanglement-breaking pairs keep an $\Theta(1)$ crossing at Kraus rank $d$; their simulation cost is open (candidate for route B).

**(g) The branch's unflagged polar simulator, recomputed [COMPUTED, matches ASB-13].** `unflag_mu.py` evaluates $\mu_{\rm unflag}(r,q)=\frac{r^{-2q}}{q}\sum_{\lambda\vdash 2q-1}\frac{f^\lambda}{n!}\big|\prod_{\square}(r+c(\square))\big|\,\|G_\lambda\|_1$ with Young's orthogonal form (the block $G_\lambda$ needs the transposed permutation; the untransposed version gives exactly $1/r$, a useful sanity check). Output (`unflag_mu.out` for $q=4,5$):

| $q$ | $r=2$ | $r=3$ | $r=4$ | $r=8$ | $r=16$ | $c_q=\lim r\mu$ |
|---|---|---|---|---|---|---|
| 1 | 0.500 | 0.333 | 0.250 | 0.125 | 0.063 | 1.000 |
| 2 | 0.592 | 0.406 | 0.307 | 0.155 | 0.078 | 1.244 |
| 3 | 0.683 | 0.480 | 0.366 | 0.186 | 0.094 | 1.499 |
| 4 | 0.758 | 0.541 | 0.415 | 0.212 | 0.107 | 1.712 |
| 5 | 0.813 | 0.592 | 0.458 | 0.236 | 0.119 | 1.904 |

$\mu(2,2)=(3+\sqrt3)/8$ and $\mu(2,3)\approx0.683$ agree with the branch. For $q\ll r$, $\mu\approx c_q/r$ with $c_q\approx0.85\sqrt q$, which matches the branch converse $(\sqrt q/r)e^{q^2/r^2}$; the flagged simulator gives $\approx q/r$ there. So unflagged coherence tends to 1 only once $q$ is a little above $r$, consistent with $q=\Theta(r\sqrt{\ln r})$.

**(h) Consequence for the plan [ARGUMENT].** Diamond-norm crossing of $\Theta(1)$ for unitary mixtures forces $r_Ar_B\lesssim d^2/\varepsilon^2$ (the Choi cross term has rank $\le d^2$ and Frobenius norm $\approx(r_Ar_B)^{-1/2}$), and the polar simulator then needs about $\min$-rank $\times$ polylog calls, i.e. $\tilde O(d)$ at constant $\varepsilon$. So **no orthonormal mixed-unitary family can certify $\Omega(d^2)$ at constant $\varepsilon$**; Round 10's $K$-mixture route is closed. Two routes remain:
- *Route A (new algorithm):* a universal unflagged simulator with $\tilde O(d)$ calls at constant $\varepsilon$, which would close the gap at $\tilde\Theta(d)$ against the branch's $\Omega(\delta^{3/2}d)$. The obstacle is that general Kraus operators are not invertible, so the polar relabelling (which permutes calls through $U_i$) has no direct analogue.
- *Route B (new hard family):* channels outside mixed unitaries, e.g. (f), where relabelling cannot be done coherently. A lower bound there must beat the learning-type ceiling.

**Files.** `learnfid.py`, `unflag_mu.py` (+ `unflag_mu.out`). Final small-$d$ values from Round 10 (the jobs ended with the container): BBA $\lambda=0.03$: 0.0056537, $\lambda=0.01$: 0.0021821; BBBA $\lambda=0.1$: 0.0075996, $0.03$: 0.0043311, $0.01$: 0.0019208 ($\text{val}/\lambda$ does not fall like $1/N^2$); ABABA: 0.0065113. BBBBA and BABAB did not finish.

### 10.15 Round 12: split-and-relabel for arbitrary channels, and a hard-family candidate that escapes it

**(a) The branch's split-and-relabel simulator does not need unitary Kraus operators [PROVED in the flagged model; unflagged see (c)].** Let $A$ be any channel with canonical Kraus operators $K_i$ (orthogonal Choi vectors), $p_i:=\mathrm{Tr}K_i^\dagger K_i/d$ the normalized Choi spectrum, and $B$ arbitrary with Kraus $L_j$. Run ASB-13's circuit ($q$ calls of $A$ before $B$, $q$ after, Choi dummies). By Kraus linearity every call contributes $K_{s}$ with the same index string $\mathbf s$ in both control branches, and a dummy holds $|K_s\rangle\!\rangle/\sqrt d$. On a matched term ($s_a=s'_{a'}=i$) the two branches' dummy multisets coincide after the swap, *including the weights* $\prod\sqrt{p}$ (each side has the same multiset minus one copy of $i$). So:
- the diagonal blocks are exactly $B\circ A$ and $A\circ B$ (tracing the dummies sums $\prod p=1$);
- non-matching terms still vanish by the symbol-multiplicity argument of Thm 7.2 (it never used unitarity);
- label $i$'s cross term $\sum_j L_jK_i\rho(K_iL_j)^\dagger$ is reproduced with a coefficient $c_i$ that depends only on $q p_i$; in the flagged count $c_i=\mathbb E[\min(X+1,Y)]/(\text{normaliser})$ with $X\sim\mathrm{Bin}(q-1,p_i)$, $Y\sim\mathrm{Bin}(q,p_i)$, so $c_i\to1$ once $qp_i\gg1$ ($1-c_i\approx(\pi qp_i)^{-1/2}$) and $c_i\approx qp_i$ when $qp_i\ll1$.

**Error bound [PROVED].** Writing $X_i(\psi)=\sum_jL_jK_i\psi(K_iL_j)^\dagger$, Cauchy–Schwarz over $(i,j)$ gives
$$\Big\|\sum_i(1-c_i)X_i(\psi)\Big\|_1\le\Big\|\sum_i(1-c_i)K_i^\dagger K_i\Big\|_\infty^{1/2},$$
uniformly in $B$ and including a reference system. So with $q$ calls the half-diamond error is at most $\tfrac12\|\sum_i\min\{1,(qp_i)^{-1/2}\}K_i^\dagger K_i\|_\infty^{1/2}$ (flagged), for **every** $B$. The quantity that matters is the *tail operator* $T_A(q):=\sum_{p_i\lesssim 1/q}K_i^\dagger K_i$, not the Kraus rank.

**(b) Consequences.**
- Mixed unitaries: $K_i^\dagger K_i=p_iI$, so $\|T_A(q)\|\le$ tail mass, recovering ASB-13.
- Dephasing in an unknown basis and measure-and-prepare between two unknown bases are orthonormal mixed unitaries of rank $d$ ($D_v=\frac1d\sum_kZ_v^k\cdot Z_v^{-k}$, and $W\circ D_v$ with $W=\sum_i|u_i\rangle\langle v_i|$). So the 10.14(f) candidate is **simulable with $\tilde O(d)$ calls**; I withdraw it as a route-B candidate.
- Any family that is hard at $\gg d$ calls must have *both* $\|T_A(q)\|$ and $\|T_B(q)\|$ of order 1 at $q=d\cdot\mathrm{polylog}$, and $\Theta(1)$ crossing on the tail×tail label pairs. This is the branch's "Type (1,1)" bottleneck (ASB-32), now stated for arbitrary channels.
- For flat Choi spectra of ranks $R_A,R_B$ and generic (Haar-like) structure the crossing is $\lesssim d/\sqrt{R_AR_B}$ (check: $A$ depolarizing gives exactly $\|X\|_2^2=1/(d^2R_B)$, so crossing $\le R_B^{-1/2}$), so generic channels cannot be hard. The one known high-rank-on-both-sides family with $\Theta(1)$ crossing is rotated Werner–Holevo (ASB-26: Choi rank $d(d+1)/2$, coherence $1/2$), and it is cheap for a different reason (Sym-PBT, ASB-35, $O(1/\varepsilon)$ calls).

**(c) Unflagged caveat [OPEN].** ASB-13's polar unitary is built from $r$ and $q$ only. For a non-flat spectrum the matching combinatorics is weighted by $p$, so the polar factor depends on $p$, which the simulator does not know. It is proved here only when the Choi matrix of $A$ is proportional to a projector (flat spectrum), which covers every example above.

**(d) New hard-family candidate: hidden tensor products [CONJECTURE].** Write $d=d_1d_2$ with $d_2=O(1)$, and let $G$ be a Haar-random unitary on $\mathbb C^d$, shared by both boxes:
$$A=\mathrm{Ad}_G\circ\big(\mathcal A^{+}_{W}\otimes \mathcal M_A\big)\circ\mathrm{Ad}_{G^\dagger},\qquad B=\mathrm{Ad}_G\circ\big(\mathcal A^{+}_{W^{\top}}\otimes \mathcal M_B\big)\circ\mathrm{Ad}_{G^\dagger},$$
with $\mathcal A^+_W$ the rotated Werner–Holevo channel on $\mathbb C^{d_1}$ and $\mathcal M_{A},\mathcal M_B$ uniform mixtures of two Haar unitaries on $\mathbb C^{d_2}$. Facts [PROVED]: $G$ commutes through the switch, the cross term of a tensor product is the tensor product of cross terms, so the crossing is $\tfrac12 c_2=\Theta(1)$; both Choi matrices are flat of rank $\tfrac{d_1(d_1+1)}2\cdot2\approx d^2/d_2^2$, so (a) needs $q\gtrsim d^2$. The two known cheap mechanisms each need the hidden factorization: Sym-PBT acts on copies of the $d_1$ factor, and a product of factor-wise simulators applies a polar unitary to the $d_2$ factor only. The factorization ($G$ modulo $U(d_1)\times U(d_2)$) has $\Theta(d^2)$ real parameters. **Conjecture:** every QC-CC simulator of this family at constant $\varepsilon$ needs $\Omega(d^2)$ calls (up to polylog). A proof would close the gap from below at constant $\varepsilon$.

Next steps: (i) check that no $G$-covariant comb reproduces the Werner–Holevo crossing on a hidden factor with $o(d^2)$ calls (the obvious covariant tools, Sym-PBT on the full space and generic relabel, fail: the full-space channel is not Werner–Holevo, and its Choi rank exceeds $d^2/d_2^2$); (ii) attempt the lower bound by reduction from learning the hidden factorization, or by a storage-type argument on the $d_1$ factor.

**(e) Where this leaves Werner–Holevo itself [ARGUMENT + branch facts].** Correction to (b): the branch's cheap Werner–Holevo results are *programming* results. ASB-35 simulates the WH channel from copies of the program state $|W\rangle$, and ASB-75 simulates $\mathcal S_d[A,\Psi_{W,+}]$ exactly from $d-1$ calls to the **unitary $W$**. With calls to the channel $\Psi_{W,+}$ only, no sub-$d^2$ switch simulator is known, and the branch proves $\Omega(d^2)$ for restricted architectures (offline parallel and depth-2 adaptive, ASB-73; measure-and-operate, ASB-26). By (a), relabelling on a flat Choi spectrum of rank $d(d+1)/2$ also needs $\Omega(d^2)$ calls. So Werner–Holevo pairs are the strongest existing route-B candidate, and the obstacle the branch records is ASB-34: any lower bound built only from information about $W$ (mutual information, Rényi or $f$-divergences, Casimir QFI) is capped at $O(\log d)$, because one copy of $|W\rangle$ ($2\log_2d$ qubits) retrieves $\Psi_{W,\pm}$ exactly.

The point of the hidden product (d) is to remove that cap. ASB-34's cap rests on an exact one-copy retrieval map from a $2\log_2 d$-qubit program. For $A=\mathrm{Ad}_G(\Psi_{W,+}\otimes\mathcal M_A)\mathrm{Ad}_{G^\dagger}$ the channel also depends on the hidden factorization $G$, and an exact or near-exact retrieval needs to apply $G$ and $G^\dagger$ to a later state, i.e. to store a unitary; by Sedlák–Bisio–Ziman this needs $\Theta(d^2)$ program uses for constant fidelity. **Claim to prove next [OPEN]:** every program from which the hidden-product channel can be retrieved to constant diamond error has $\Omega(d^2)$ copies' worth of information about $G$; if true, the information-type lower-bound tools that ASB-34 rules out for Werner–Holevo become available again.

### 10.16 Round 13: Werner–Holevo conversion, an exact symmetry-reduced SDP, and what a linear test can show

**(a) Reduction [DERIVED].** For the pair $A=\Psi_{W,+}$, $B=\Psi_{W^\top,+}$ the switch cross term is $\approx\frac1{d+1}W^\top\rho^{T_S}W^\dagger$, so the switch output is $\approx\tfrac12[\,|+\rangle\langle+|\otimes\tfrac{d+1}d\Psi_{W,+}+|-\rangle\langle-|\otimes\tfrac{d-1}d\Psi_{W,-}]$. Simulating the switch to constant error therefore needs a comb that turns calls of $\Psi_{W,\pm}$-type channels into one use of $\Psi_{W,-}=\mathrm{Ad}_W\circ\Psi_{I,-}$ on the $|-\rangle$ branch. Below we study the clean sub-problem: $q$ calls of $\Psi_{W,+}$, Haar $W$, target $\Psi_{W,-}$.

**(b) The test functional [PROVED].** $f(\Lambda)=\mathbb E_W\langle J_{T_W},J_{\Lambda_W}\rangle/d^2$ with $J_{T_W}=(I\otimes W)F(I\otimes W^\dagger)$. Values: $f(\Psi_{W,+})=1/d$, $f(\Psi_{W,-})=-1/d$, every $W$-independent channel $1/d^2$; diamond error $\varepsilon$ moves $f$ by at most $\varepsilon/d$. Identity: $f=(2a-1)/d$ with $a=\mathbb E_W\mathrm{Tr}[\Pi^W_{\rm sym}J_\Lambda]/d$, the weight of the Choi state in the $W$-rotated symmetric subspace (equivalently the symmetric part of the Kraus operators of $\mathrm{Ad}_{W^\dagger}\circ\Lambda_W$: $\sum_k\mathrm{Tr}[A_k\bar A_k]=\|A_s\|_F^2-\|A_a\|_F^2$). Since each call of $\Psi_{W,+}$ is entanglement-breaking ($\Psi_{W,+}(\rho)=d\int\langle\bar\phi|\rho|\bar\phi\rangle\,W|\phi\rangle\langle\phi|W^\dagger d\phi$), any comb is dominated by one that asks a classical $\phi$ and gets the fresh state $W|\phi\rangle$ ("sample model").

**(c) Exact symmetry reduction [PROVED + code].** $\Omega=\mathbb E_W J_{T_W}\otimes(J^\top_{\Psi_{W,+}})^{\otimes q}$ is invariant under $W\mapsto XWY$, which acts as $Y^\dagger\otimes(Y^\top)^{\otimes q}$ on the input-type systems $(P,A_{1i},\dots,A_{qi})$ and $X\otimes\bar X^{\otimes q}$ on the output-type systems $(F,A_{1o},\dots,A_{qo})$. So the optimal comb lies in $\mathcal B_{1,q}(d)\otimes\mathcal B_{1,q}(d)$ (walled Brauer algebras), and $\mathrm{Tr}[C\Omega]=\mathrm{Tr}[C\Omega_{W=I}]$. All traces are $d^{\#\text{loops}}$ of diagrams, so the SDP has $(q+1)!^2$ variables for every $d\ge q+1$; positivity is imposed in the trace-form (GNS) regular representation split into irreps. File `wb_sdp.py`. Checks: $q=1$ gives exactly $1/(d(d+1))$ for $d=2..8$ (matches the dense SDP), $q=2,d=3$ matches the dense value class.

**(d) Results [NUMERICAL, exact SDP].** $D_q(d):=d^2(1/d^2-f_{\min})$, i.e. how far the best $q$-call comb pushes $f$ below the trivial value, in units of $1/d^2$:

| $q$ | $d=4$ | $8$ | $16$ | $32$ | $64$ |
|---|---|---|---|---|---|
| 1 | 0.200 | 0.111 | 0.059 | 0.030 | 0.015 (exactly $1/(d+1)$) |
| 2 | 0.583 | 0.550 | 0.528 | 0.515 | 0.508 |
| 3 | 0.817 | 0.796 | 0.776 | 0.765 | (solver failed) |

Dense SDP at $d=2$: $f_{\min}=0.25,\ 0.1667,\ 0.1006,\ 0.0418$ for $q=0..3$ (target $-0.5$).

**(e) Reading [ARGUMENT].** At fixed $q$ and large $d$, $D_q\to 1-2^{1-q}$ (0, ½, ¾), with corrections $\approx 0.5/d$. So a constant number of calls cannot even make $f$ negative at leading order, while the target needs $D\approx d+1$. This rules out any $O(1)$-call trick, but it cannot by itself separate "$\Theta(d)$ calls" from "$\Theta(d^2)$ calls": the leading term saturates and the subleading term is too small at $q\le3$ to extrapolate. Also, the earlier heuristic "each call removes $\approx1/(2d^2)$ of $a$" (status line of Round 13) is wrong as stated: the drop is front-loaded and geometric at leading order.

**(f) Literature on the sample model [CHECKED].** The task in (b) is "emulate an unknown unitary from input–output samples". Marvian–Lloyd's universal quantum emulator (arXiv:1606.02734; PRX Quantum 6, 030346) uses $\tilde O(d^2\varepsilon^{-1}/\mathrm{gap}^2)$ sample copies and proves no sample lower bound. So $O(d^2)$ conversion is known (it also follows from tomography at $d^2/\varepsilon^2$); an $\Omega(d^2)$ lower bound for sample-based emulation would be new and is exactly what the Werner–Holevo route needs.

**(g) Next.** (i) Push the exact SDP to larger $q$ at small $d$ (for $d=2$ the commutant is Temperley–Lieb, dimension Catalan$(q+1)$, so $q\le5$ is reachable) and read off $q^*(d,\varepsilon)$ for $d=2,3$. (ii) Look for a structured dual certificate in $\mathcal B_{1,q}$ (Young-projector form). (iii) Lower-bound route via reflections: emulating $W$ needs about $d$ reflections about sample states, each with error $\lesssim1/d$, and a reflection about an unknown pure state with error $\delta$ needs $\Omega(1/\delta)$ copies (Kimmel–Lin–Low–Ozols–Yoder); the missing piece is a direct-sum argument.

**(h) What adaptivity buys with these calls [ARGUMENT].** Each call of $\Psi_{W,+}$ is the covariant POVM $\{d|\bar\phi\rangle\langle\bar\phi|d\phi\}$ followed by preparing the exact state $W|\phi\rangle$. Giving the comb the outcome $\phi$ classically only helps, so a call is "a fresh exact sample $W|\phi\rangle$ whose label $\phi$ is drawn from a law the comb steers, with density at most $d$ against Haar" (density $d\langle\bar\phi|\rho_A|\bar\phi\rangle\le d$). So the comb can never ask for $W|\chi\rangle$ at a point it chooses; the most it can do is bias $\phi$ into a cap of Haar measure $1/d$, where $|\langle\phi|\chi\rangle|^2\approx\ln d/d$. An offline call on half of $|\Phi\rangle$, teleported in later, gives the same sample but with the label hit by a uniformly random known Weyl operator. So the only gap between offline-parallel (where the branch has $\Omega(d^2)$, ASB-73) and fully adaptive combs is this factor-$d$ steering. Two reductions I checked both lose too much: rejection sampling costs about $d$ offline calls per adaptive call (it needs exact samples on a whole random basis, which offline calls do not give), and post-selecting the trivial Weyl byproduct costs $d^2$. Both only give $\Omega(d)$, which the general bound $\Omega(\delta^{3/2}d)$ already has.

**(i) The $\chi^2$ route for full adaptivity [ARGUMENT].** In the branch's $\chi^2_m$ framework the per-call kernel is the superoperator $K_V(Y)=\frac d{(d+1)^2}\big[(d+2)\,\mathrm{Tr}(Y)\,I+\bar VYV^\top\big]$ (derived here from $\mathrm{Ad}_{W^\dagger}\Psi_{WV,+}=\mathrm{Ad}_V\Psi_{I,+}$). With inputs entangled with memory the total $\chi^2$ grows like $2^q$ (one Choi state already has $\chi^2=(d-1)/(d+1)$), so only the adjoint-truncated $\chi^2_1$ can work. For one call $\chi^2_1=(d^2-1)/(d+1)^2\approx1$. In an adaptive chain the adjoint part of the final autocorrelation $G_q(V)$ gets contributions from paths where several calls' $\bar V\otimes V^\top$ factors fuse back into the adjoint ($\mathrm{ad}\otimes\mathrm{ad}\supset\mathrm{ad}$); bounding those fused paths by operator norms loses a factor $d$ per call and gives only $q=\Omega(\delta^2 d)$. Showing the fused paths are $O(1/d)$ each is the same missing estimate as the branch's open Lemma A (proofs/19 §6.1). If it held, $\chi^2_1\le e^{O(q/d^2)}$-type control would give $\Omega(d^2)$; even the weaker unentangled-style $1+\chi^2\le e^{O(q/d)}$ with the $1/(2(d^2-1))$ variance of Thm 2a would give $\Omega(d\ln d)$ at constant $\varepsilon$, already above the current $\Omega(d)$.

**(j) Adaptive versus parallel, exact SDP [NUMERICAL].** `wb_sdp.py` now also solves the parallel version (one slot holding all $q$ calls). Solver Clarabel (SCS gave false "unbounded" on the parallel problem).

| | $d=3$ | $4$ | $5$ | $8$ | $16$ |
|---|---|---|---|---|---|
| $q=2$ sequential $f_{\min}$ | 0.04449567 | 0.02605087 | | 0.00703137 | 0.00184462 |
| $q=2$ parallel | 0.04449567 | 0.02605087 | | 0.00703137 | 0.00184462 |
| $q=3$ sequential | | 0.01142288 | 0.00757460 | 0.00319088 | 0.00087231 |
| $q=3$ parallel | | 0.01149592 | 0.00759385 | 0.00319150 | 0.00087352 |

At $q=2$ adaptivity gives nothing, to all printed digits, at every $d$. At $q=3$ it gives a real but tiny gain: in units of $1/d^2$, about $1.2\times10^{-3}$ at $d=4$, $5\times10^{-4}$ at $d=5$, $4\times10^{-5}$ at $d=8$, i.e. roughly $\propto d^{-4}$ (the $d=16$ difference is at solver accuracy). So adaptivity enters only at high order in $1/d$ for this test. This is the first direct evidence for the missing step in (i): if the adaptive advantage on the switch witness of ASB-73 is $O(\mathrm{poly}(q)\,d^{-m})$ with $m$ large enough, Thm 2a's offline $\Omega(d^2)$ transfers to fully adaptive combs at constant $\varepsilon$. "Parallel is always optimal" is false (q = 3), so a proof must bound the advantage, not rule it out.

Files: `wh_func.py` (one call, dense), `wh_func2.py` (two calls, dense), `wh_func3.py` ($q$ calls, dense; partial-trace dimension bug fixed), `wb_sdp.py` (walled Brauer reduction), outputs `wh_func3_d2q2.out`, `wh_func3_d2q3.out`, `wb_q3_d*.out`.

### 10.17 Round 14: the switch itself, exactly, for every d (small numbers of calls)

**(a) Symmetry reduction with the control qubit [PROVED + code].** For the branch's pair $A=\Psi_{W,+}$, $B=\Psi_{W^\top,+}$ (convention $|0\rangle_C\mapsto A\circ B$) one checks $A_{XWY^\dagger}=\mathrm{Ad}_X\circ A_W\circ\mathrm{Ad}_{Y^\top}$, $B_{XWY^\dagger}=\mathrm{Ad}_{\bar Y}\circ B_W\circ\mathrm{Ad}_{X^\dagger}$, hence
$$\mathcal S_{XWY^\dagger}=\mathrm{Ad}_V\circ\mathcal S_W\circ\mathrm{Ad}_{V^\dagger},\qquad V=|0\rangle\langle0|\otimes X+|1\rangle\langle1|\otimes\bar Y .$$
So the target is covariant, but under a *controlled* representation: in control block 0 the input/output wires carry the $X$-group, in block 1 the $Y$-group. By convexity a simulating comb may be taken covariant, and then its error is the same for every $W$. Covariant combs form a typed Brauer category algebra: objects are the control values $(c_{\rm in},c_{\rm out})$; on object $c$ the wire $P$ is of type $\bar X$ ($c_{\rm in}=0$) or $Y$ ($c_{\rm in}=1$), $F$ is $X$ or $\bar Y$; call wires are fixed ($A_i:\bar Y$, $A_o:\bar X$, $B_i:X$, $B_o:Y$ in the transposed-Choi frame). Diagrams pair endpoints of the same group with the walled-Brauer orientation rule; traces are $d^{\#\rm loops}$. Positivity is imposed through the irreps of the $X$-category and $Y$-category algebras (GNS, valid for $d\ge$ the largest number of same-group wires on one object). Files `sw_sdp.py`, `sw_dia.py`. Check: restricting to one object reproduces the Round-13 conversion SDP exactly ($q=1,2$, $d=3,4,8$).

Two quantities are computed: (i) the **exact smallest half-diamond error** $\varepsilon^*_q(d)$ of a comb with a given call order (Watrous SDP; the slack $Z$ lives in the commutant of the stabiliser $\{(X,X)\}$, again a typed Brauer algebra; at $W=I$ the target Choi blocks are $J_{00}=J_{11}=((d+2)\mathbb 1+|\Phi\rangle\langle\Phi|)/(d+1)^2$ and $J_{01}=(|\Phi\rangle\langle\Phi|+(d+2)\mathrm{SWAP})/(d+1)^2$, checked against Kraus operators); (ii) the **exact maximum of the branch's coherence witness** $O_{01}(W)$ of proofs/19 (2.1) over covariant combs. For covariant combs $\mathbb E_W\mathrm{Tr}[O_{01}(W)J_C(W)]=\mathrm{Tr}[\bar O\,J_C(I)]$ with $\bar O=-\tfrac14\big(|00\rangle\langle11|+|11\rangle\langle00|\big)_{C_{\rm in}C_{\rm out}}\otimes\Pi^I_{\rm asym}$ (all other blocks average to zero). Since any comb can be twirled without increasing its error, $\varepsilon\ge p_-/2-\max$ is a valid lower bound for all combs of that shape.

**(b) Results [NUMERICAL, exact SDP; closed forms fitted to 8 digits].**

Smallest error: no calls $\varepsilon^*_0=\frac{(d+2)(d-1)}{2d(d+1)}$; one call (A or B) $\varepsilon^*_1=p_-=\frac{(d-1)(d+2)}{2(d+1)^2}$; both $\to\tfrac12$. Two calls at $d=8$: A then B $0.3965$, B then A $0.3965$, A then A $0.4250$; parallel A,B $0.4283$, parallel A,A $0.4292$.

Witness maximum, reported as $h=d\times$(normalised value) so that the target is $h^*=d\,p_-/2\approx d/4$:

| calls | $d=5$ | 6 | 7 | 8 | 16 |
|---|---|---|---|---|---|
| 1 (A or B) | 0.1701 | 0.1811 | 0.1894 | 0.1960 | 0.2210 |
| A,B parallel | 0.1924 | | | 0.2109 | 0.2287 |
| A,A sequential | 0.2043 | | | 0.2207 | 0.2350 |
| A then B | 0.2697 | 0.2922 | 0.3093 | 0.3227 | 0.3741 |
| A,B,A parallel | | 0.2173 | | | |
| A then B then A | 0.3196 | 0.3431 | 0.3610 | | |
| A then A then B | 0.3328 | 0.3570 | 0.3758 | | |

One call: exactly $h_1=\frac{d\sqrt{d^2-1}}{4(d+1)^2}$, i.e. normalised value $\frac{\sqrt{d^2-1}}{4(d+1)^2}\approx\frac1{4d}$, four times below the branch's Prop. 2.1 bound $\frac d{d^2-1}$. (Three calls fail in the solver at $d\ge8$; four calls would need 92,160 unknowns.)

**(c) Reading [ARGUMENT].**
1. For the switch, unlike the conversion test of §10.16(j), *adaptivity matters a lot*: parallel calls add almost nothing to the witness beyond one call (at $d=16$, $0.229$ against $0.221$), while one A followed by one B gives about $1.7\times$ one call. So the hoped-for route "adaptive ≈ parallel, then use Thm 2a" is dead for the switch, and Lemma A (proofs/19 §6.1) cannot be proved in the form "the adaptive gain is small".
2. Both diagonal blocks of this switch are $W$-independent ($A\circ B=B\circ A=\rho\mapsto((d+2)\mathrm{Tr}\rho\,\mathbb 1+\rho)/(d+1)^2$), so all of its $W$-dependence is the control coherence $J_{01}(W)=(\bar W\otimes W)J_{01}(I)$.
3. Extrapolating in $1/d$: $h_1\to0.25$, $h_{AB}\to\approx0.43$, $h_{AAB}\to\approx0.51$, so per-call gains at $d=\infty$ are about $0.25,0.18,0.08$: shrinking, but the second-call gain itself grows with $d$. With $q\le3$ this cannot decide between "the witness saturates at fixed $q$ and grows only through $q/d$-type corrections" (which would give $\Omega(d^2)$) and "about $d$ alternating calls saturate it" (which would cap this instance at $\Omega(d)$ against adaptive combs). The decisive next object is the $d\to\infty$ limit of this SDP for all $q$ (diagrams become orthogonal at leading order, so the limit should be a combinatorial problem).
4. Mechanism of the one-call value: with a single call, the comb can run its input through $A$ on control branch 0 and leave it alone on branch 1 while feeding $A$ a fixed state; since $A$'s output is $\frac{d}{d+1}\frac{\mathbb 1}{d}+\frac1{d+1}(\cdot)$, it barely records which branch used it, so coherence survives; the $W$-dependent signal is the $\frac1{d+1}$ part, hence $\approx\frac1{4d}$. For unitary calls the same ancilla-routing trick simulates the switch exactly with calls $U,V,U$; the WH calls' environments record too much for that, which is where the cost comes from.

### 10.18 Round 15: the large-d values of the exact switch test, and what they say about d versus d²

**(a) Solver fix [NUMERICAL infrastructure].** `sw_sdp2.py` is `sw_sdp.py` with three changes: every diagram variable is scaled by $d^{-k}$ ($k$ = number of cup pairs on one side), the equality rows and the level columns are normalised, and the irreps are built in the norm-1 diagram basis (Gram diagonal set to 1, eigenvalue clustering with a relative tolerance). It reproduces every earlier value (for example AB, $d=5$: 0.269691 against 0.2697). `runlast.sh` prints Clarabel's last iterate when Clarabel stops with a numerical error; I only use those values when the primal–dual gap is below $10^{-4}$.

**(b) Values of $h_q(d)=d\cdot$(normalised witness) [NUMERICAL].**

| calls | d=5 | 6 | 7 | 8 | 10 | 12 | 16 | 20 | fit $h(\infty)$ |
|---|---|---|---|---|---|---|---|---|---|
| A (1 call, exact $d\sqrt{d^2-1}/(4(d+1)^2)$) | .1701 | .1811 | .1894 | .1960 | | | .2210 | | 1/4 |
| AB seq | .2697 | .2922 | .3093 | .3227 | .3424 | .3561 | .3740 | .3850 | 0.428 |
| AAB seq | .3328 | .3570 | .3758 | .3889 | | | | | ≈0.48 |
| ABA seq (= BAB) | | .3431 | .3610 | .3748 | | | | | ≈0.47 |
| BAA seq | | .3045 | .3190 | | | | | | |
| AAA seq | | .2331 | | | | | | | |

The AB fit $h_\infty-a/d$ is stable: pairs (10,20) and (12,16) both give $h_\infty=0.4277$, $a=0.86$. The three-call fits use $d\le 8$ only, so they are less certain (±0.01). Larger $d$ at three calls does not converge in double precision.

**(c) Reading.** The large-$d$ gain per call is 0.25, then about 0.18, then about 0.05. The coherent tricks that work at $d=\infty$ seem to saturate near 1/2, while the target is $h\approx d/4$. This fits a two-mechanism picture:
- coherent "swap with half of a Bell pair" tricks, whose value is $O(1)$ in $h$ (so $O(1/d)$ normalised) and stops growing after a few calls;
- learning $W$, which gives normalised value about $q/d^2$ (the unitary-estimation and time-reversal scale $(n+1)/d^2$), so $h\approx q/(4d)$.

If that picture is right, the instance needs $q=\Theta(d^2)$ calls at constant $\varepsilon$, which would close the $d$-gap at constant $\varepsilon$ from below. **Conjecture 15.1:** $h_q(d)\le C\,(\sqrt q+q/d)$ for the Werner–Holevo pair. This would give $Q_\varepsilon\ge c\,d^2$ for $\varepsilon\le\varepsilon_0$. It is consistent with every value in (b) (it needs $C\ge0.13$). It is **not proved**, and three calls are too few to separate a plateau from slow $q^{\beta}$ growth.

**(d) A tool from the literature that fits the second mechanism.** The paper [Approximation does not help in quantum unitary time-reversal](https://arxiv.org/abs/2507.05736) proves the following for any adaptive comb $X$ with $n+1$ calls to a Haar-random unitary: $X\star\mathbb E_U[|U\rangle\rangle\langle\langle U|^{\otimes(n+1)}]\sqsubseteq\frac{n+1}{d}I\otimes I$. The proof uses "stair" operators in a mixed Schur–Weyl basis. This is the only adaptive-comb bound I know that reaches the $q/d^2$ scale. Proving Conjecture 15.1 needs an analogue for calls to $\mathrm{Ad}_W\circ\Psi_+$ with the switch witness in place of $|I\rangle\rangle$, plus a separate bound for the coherent part. The paper's own transposition bound is only $\Omega(d)$, so a reduction from transposition would not be enough. A reduction from unitary inversion would need an instance whose branch-coherence relation is inversion-type. The garbage-alignment calculation (e) shows that the Werner–Holevo pair is conjugation-type instead.

**(e) Garbage alignment for the Werner–Holevo pair [DERIVED].** Write $\Psi=\Psi_{I,+}$ with Stinespring isometry $S$, so that $SV=(\bar V\otimes R(V))S$, where $R$ is a $d(d+1)/2$-dimensional representation. Then $A=\mathrm{Ad}_W\circ\Psi=\Psi\circ\mathrm{Ad}_{\bar W}$ and $B=\mathrm{Ad}_{W^T}\circ\Psi=\Psi\circ\mathrm{Ad}_{W^\dagger}$. The two orders give the same system output, with environments $R(W^T)_{E_A}$ in one order and $R(W)_{E_B}$ in the other, plus an exchange of which environment is written first. A causal simulator has to make these garbage registers agree, which needs $R(W)$ against $R(\bar W)^\dagger$: a complex-conjugation-type relation. Unitary conjugation costs $\Theta(d)$ for unitary oracles. But here each call is entanglement-breaking (a covariant measurement followed by preparing $W|\phi\rangle$), so no clean $W$ oracle is available. This is why the $\Omega(d)$ steering argument (§10.16(h)) does not obviously extend.

Files: `sw_sdp2.py`, `runlast.sh`, `q3_AAB.out`, `q3_ABA.out`.

**(f) Correction to §10.16(a) [CHECKED numerically, `/tmp/whcoh.py`].** With $A=\Psi_{W,+}=\mathrm{Ad}_W\circ\Psi_{I,+}$, $B=\Psi_{W^T,+}$ and branch 0 $=A\circ B$, the switch cross term is exactly
$$K(\rho)=\sum_{ij}A_iB_j\,\rho\,(B_jA_i)^\dagger=\frac{\rho+(d+2)\,W\rho^{T}\bar W}{(d+1)^2}$$
(checked to $10^{-16}$ at $d=3$, random $W$). The twist is $W\rho^T\bar W=W\rho^T(W^T)^\dagger$, not $W^T\rho^TW^\dagger$. So the $|-\rangle$ branch is *not* a clean use of $\Psi_{W,-}$, and the conversion functional of §10.16 is not a necessary condition for the switch. This explains Round 14's finding that conversion and the switch witness rank call orders differently. The conversion numbers remain correct for their own task, which is emulating $\Psi_{W,-}$ from samples.

**(g) A sharper reading of the two-call limit [NUMERICAL].** Using only the reliable values ($d\le16$; at $d\ge18$ the solver returns values that are not monotone in $d$), polynomial fits in $1/d$ of degree 2–3 give $h_{AB}(\infty)=0.432$–$0.434$. This is consistent with $\sqrt3/4=0.4330$. Write $R_q=16\,h_q(\infty)^2$, so that $R_1=1$ exactly. Then $R_2\approx3.0$, and from the AAB data at $d=5..9$, $R_3\approx4.2$ (fit of $16h_q(d)^2/16h_1(d)^2$ linear in $1/d$). So $h^2$ grows *at most linearly* in $q$ (increments 2, then about 1.2). Only quadratic growth of $R_q$ ($h$ linear in $q$) would allow $\Theta(d)$ calls, because the target is $h\approx d/4$, i.e. $R\approx d^2$.

**Conjecture 15.2 (amplitude-type growth).** For every adaptive (QC-FO or QC-CC) comb with $q$ calls of the Werner–Holevo pair, $h_q(d)\le\sqrt{C\,(q+1)}$ with $C\approx1/15$. This is consistent with all values in (b) and (g). Since the switch needs $h\ge(\tfrac14-O(\varepsilon))d$, it would give $q\ge c\,d^2$ for $\varepsilon\le\varepsilon_0$, which is $\Omega(d^2)$ at constant $\varepsilon$ and matches the dPBT upper bound in $d$. The form $w^2\lesssim(q+1)/d^2$ for the normalised witness $w=h/d$ is exactly the unitary-estimation and time-reversal fidelity scale $(n+1)/d^2$ ([YKSQM 2408.11902](https://arxiv.org/abs/2408.11902), [2507.05736](https://arxiv.org/abs/2507.05736)). So the natural proof is: (i) bound the witness by the square root of a Haar-averaged comb fidelity, by Cauchy–Schwarz on the purified branches; (ii) bound that fidelity by stair operators. Step (i) is the missing idea. Cauchy–Schwarz with a *fixed* projector loses everything, because the diagonal blocks are $W$-independent. The bound has to see the relative frame between the two branches.

### 10.19 Round 16 (Dec 11): reductions tried after Conjecture 15.2

(a) Correlation-testing reduction does not work. Idea: the switch distinguishes the correlated pair
(Psi_{W,+}, Psi_{W^T,+}) from an independent pair (Psi_{W,+}, Psi_{V^T,+}), so a comb simulating the switch
would give a tester. It fails because the tester does not know W: averaged over Haar W, the switch's
cross term is E_W K(rho) = 2 rho/(d(d+1)) (also with a reference: E_W (I(x)W)SWAP(I(x)Wbar) = |Phi><Phi|).
The W-dependent coherence is visible only to a verifier who knows W, which is why the witness of 10.17
is W-dependent. Side remark: as states, testing Choi(B) = conj(Choi(A)) vs independent needs the estimator
D|Phi><Phi| of Tr(rho sigma^T), whose variance is O(1) while the gap is O(1/d^2); Frobenius closeness
testing is Theta(1/eps_2^2) = Theta(d^2) copies, consistent with d^2 but not usable here.
(b) Non-adaptive (parallel) AB, exact SDP: h = .2003 (d=6), .2109 (d=8), .2225 (d=12), just under
(d-1)(d+2)/(4(d+1)^2) and tending to 1/4, the one-call value. Sequential AB is .29/.32/.36 at the same d,
so the gain from two calls needs adaptivity.
(c) Reduction to unitary queries. A = Ad_W o Psi uses one query to W. B = Psi o Ad_{W^dag}: an SDP over
one-slot superchannels (bsim.py) shows B is exactly realizable from ONE query to W at d=2 (error 1.8e-12;
sanity check: exact W^T from one query fails, error .93) but NOT at d=3 (best Frobenius error .157).
Even where it works, this route cannot give d^2: with W-only queries the witness asks for "W on branch 0,
W^T on branch 1" coherently, i.e. a transposition-type task, whose known lower bound is only Omega(d)
(and exact qutrit transposition uses d+1 = 4 queries, arXiv 2610.12664). So any d^2 proof for this
instance must use that A and B are entanglement-breaking: in the ideal switch the two branches leave the
same measurement records (chi_A, chi_B); a definite-order comb must reproduce, before calling B, the state
W^T|chi_B-bar> that B would have output, which needs W^T to fidelity (q+1)/d^2, and the coherence is then
bounded by the square root of that fidelity. This record-matching picture predicts exactly
h_q <= C sqrt(q+1) (Conjecture 15.2) but is not yet a proof.
(d) Proof plan via Kraus-gauge AM-GM (not yet carried out). The off-diagonal part of the performance
operator is Omega_01 = E_W[ M_W (x) C_W ], with C_W = (x)_calls sum_k |K_k>><<K_k|. For any Kraus-index
gauge G (possibly W- and record-dependent) and any factorization M_W = X Y^dag,
  Omega_01 + h.c. <= t * E_W[XX^dag (x) C'_W] + (1/t) * E_W[YY^dag (x) C''_W],
where C' = sum (GG^dag)_{kl}|K_k>><<K_l| and C'' uses (GG^dag)^{-1}. Hence
  h_q/d <= 2 sqrt(v_P v_Q), with v_P, v_Q optimal values of two POSITIVE comb tasks.
With G = I both tasks are W-free and the bound is trivial (this is the "fixed projector" failure of
10.18). The record-matching picture says the right G reweights the measurement records (chi_A, chi_B)
so that v_P becomes a "guess the record / align with W^T" task of estimation type, where the
stair-operator method of arXiv 2507.05736 (Thm 3.6: X * E[C_U] <= (n+1)/d I(x)I) should give
v_P <= c (q+1)/d^2, while v_Q = O(1). That would prove Conjecture 15.2 and Omega(d^2) at constant eps.
The obstacle: Thm 3.6 is for unitary queries; the reweighted C' are not unitary-query Choi operators.
(e) Dec 11, 18:30 UTC refresh: first check of the plan in (d), analytic rather than numerical.
- Any W-independent, covariant reweighting of a single call's records is trivial: the Choi operator of
  Psi_{W,+} is supported on a W-rotated symmetric subspace, and a covariant CP map with that support
  is a multiple of Psi_{W,+} itself. So the gauge G in (d) must couple records with W, with other
  calls or with the output. A per-call product gauge cannot give a nontrivial bound.
- The optimal version of (d) is an SDP: minimise the comb value of P (+) Q over pairs P, Q with
  [[P, -Omega_01], [-Omega_10, Q]] >= 0. This is the dual of the original witness SDP with its slack
  forced to be block-diagonal in the control. The next computation is to solve this restricted dual in
  the sw_sdp2 diagram basis for 1-2 calls. If it stays at about the true value h_q, the two
  separate positive tasks v_P and v_Q are the objects to bound analytically, by stair operators.
  If it is much larger, the control coherence of the slack is essential and this route fails.
(f) Dec 11 late: the restricted dual of (e) gives nothing new. In sw_sdp2 the witness lives on the
control block (00)-(11), and the comb's trace conditions never touch blocks whose output control
differs, so that block is already limited only by J >= 0. Dropping the coupling to the (01),(10)
objects changes little. So "record matching" at its best IS the original SDP; the content of a proof
has to be an analytic choice of the AM-GM split. Recorded as a negative result for this route.

(g) Where a sqrt(q+1) naturally comes from [SKETCH, the most promising route now]. Write the witness
as 2 Re Tr[M Y_10], where Y = E_W[ comb * (calls) (x) (one verifier copy of W) ] is PSD. If the
W-aligned diagonal block obeys an operator-norm bound ||Y_00|| <= (q+1)/d (the shape of Thm 3.6 in
arXiv 2507.05736) and the other block only a trace bound Tr Y_11 <= T, then Cauchy-Schwarz with
A = alpha I gives |Tr[M Y_10]| <= sqrt( (q+1)/d * D * ||M||^2 * T ), i.e. h_q <= c sqrt(q+1),
exactly Conjecture 15.2. The ingredient this needs is a stair-operator bound for combs whose calls
are A = Ad_W o Psi and B = Ad_{W^T} o Psi. Facts that bear on it:
 - Choi(A) = (I + |W>><<W|^{T_1})/(d+1): a unitary query with transposed input, plus white noise.
   Choi(B) contains W^dag behind a transpose: B = T o Ad_{W^dag} on its non-trivial part.
 - The bound must use entanglement breaking: for unitary queries to W and W^T it is false, since
   W^dag = conj(W^T) costs only O(d) queries, which makes inversion fidelity 1 at q ~ d.
 - The verifier's W-dependence (W on branch 0, W^T on branch 1, or W-bar on the reference) is itself
   inversion-type, which is why a time-reversal-type operator-norm bound is the right shape.
Next step: compute, for 1-2 calls at several d, the largest eigenvalue of the W-aligned block of Y
over all combs (a max-eigenvalue SDP in the sw_sdp2 basis), and check whether it scales like (q+1)/d.
(h) The operator-norm split of (g) fails as stated, and an exact reformulation [NUMERICAL CHECK].
- Why (g) fails: any bound that uses only properties of the diagonal (per-branch) blocks also holds
  for the ideal switch, whose two branches are both Psi o Psi and carry no W at all. The ideal switch
  reaches the maximal value, so such a bound cannot go below it. What a definite-order comb cannot do
  is have BOTH branches be combs of the SAME call order while the coherence is large.
- Reformulation: restricting sw_sdp2 to the two control objects (0,0),(1,1) (sw_sdp3.py, DIAGOBJ=1)
  reproduces the full values: AB seq h = .292207 (d=6), .322722 (d=8), .356147 (d=12), the same as
  sw_sdp2. Hence
     h_q / d = max over same-order combs J0, J1 of || sqrt(J0) Omega_01 sqrt(J1) ||_1,
  with Omega_01 = E_W[ M_W (x) C_W ] (calls' Choi, appropriately transposed). This is a "twisted
  fidelity" between two runs of the same comb that share the call slots.
- Polynomial structure: each call is an isometry polynomial in W alone (A puts W after Psi; B puts
  W^T after Psi, still W-entries). So the witness is a degree-(q+1, q+1) Haar moment, the same
  degree as the time-reversal problem with n = q queries plus one check copy. The difference from
  2507.05736 is orientation: W^T is W used with in/out swapped, and Psi = (Tr + T)/(d+1) inserts a
  transpose on one leg of every call. Ignoring the noise part, A ~ W o T and B ~ T o W^dag. In the
  switch the two transposes meet (A o B, B o A) and cancel; in a definite-order comb they cannot be
  paired that way, which is where a proof has to find the 1/d per unpaired transpose.
- One-call check: the restricted problem gives h_1 = .195982 (d=8), .221020 (d=16), equal to the exact
  formula d sqrt(d^2-1)/(4(d+1)^2). The three-call restricted run (AAB, d=6) did not finish in 25 min.
(i) Target lemma for a proof (the U (x) U* route the coordinator suggested). After expanding
  Psi = (D + T)/(d+1), every call is a query to W whose input or output leg may carry a transpose.
  Under partial transposition a transposed leg turns a W-copy into a W-bar-copy, so the relevant
  Haar moments live in mixed tensor powers W^{(x)a} (x) W-bar^{(x)b}, whose commutant is the walled
  Brauer algebra. The 2507.05736 proof uses stair operators built from Pieri rules (adding one box to
  a Young diagram) for U^{(x)n}. The needed generalization: stair operators on mixed (rational)
  irreps of U(d), indexed by pairs of diagrams (lambda, mu), with Pieri steps that add a box to
  lambda (W-copy) or to mu (W-bar-copy, from an unpaired transpose), and a bound of the form
     X * E[C] <= (q+1)/d * (I (x) I)  on the block where the check copy is W-aligned,
  valid for combs whose calls are A and B. Combined with the twisted-fidelity form of (h), this
  would bound the coherence by sqrt((q+1)/d^2) and prove Conjecture 15.2.
(j) First attempt at the target lemma of (i), Dec 11 evening. Negative findings.
- Check-copy Cauchy-Schwarz. Writing M_W = Tr_V[ M~ (|W>><<W|_V (x) I) ] and splitting Z = E_W[|W>><<W| (x) C_W]
  symmetrically as Z^{1/2} Z^{1/2} gives (h/d)^2 <= Tr[J1 Z] * max_{J0} Tr[J0 G], with
  G = Tr_V(M~ Z M~^dag). For the switch's M~ (a Brauer diagram with one cup and one cap) this gives
  G_W = kappa^2 d I(x)I, W-free, so the bound is trivial. Any useful split must weight Z^{1/2} by a
  W-structured operator on V, which is again the gauge freedom of (d).
- Transpose bookkeeping. Splitting each call as (D + T-part)/(d+1), the T-parts are A_T = Ad_W o T and
  B_T = T o Ad_{W^dag}, and A_T o B_T = B_T o A_T = id. So in the T-part picture both branches of the
  switch act as the identity. The W-dependent cross term (d+2) W rho^T W-bar /(d+1)^2 comes from
  pairing a D-part of one branch with a T-part of the other at the Kraus level. A stair-operator lemma
  therefore cannot be stated per call; it has to track which D/T parts are paired across the two
  branches. This is why the naive "mixed Pieri" lemma of (i) is not yet well posed.
- Reduction from unitary inversion through the ideal switch: if the ideal switch (two W-queries in
  superposition of orders) gave O(1)-query inversion, any general supermap bound for inversion would
  forbid it. The differential lower bounds of arXiv 2405.07625 are stated for sequential black-box
  protocols; the abstract does not say whether they cover indefinite order. Either way the switch
  itself uses O(1) queries, so this reduction can only give Q >= Omega(d^2)/O(#switch uses), i.e.
  nothing, unless the switch is used ~d^2 times; not useful.
Status of the d-side: Theta(d^2) at constant eps is the best-supported answer (numerics to q=3), but
every proof route tried so far needs a new inequality that separates definite from indefinite order
by a factor d, and no existing technique (stair operators, polynomial/Bernstein, record matching,
testing reductions) supplies it as stated.
(k) Structure of the optimal combs, and why 4 calls stay out of reach (Dec 11, late). [NUMERICAL]
- Permutation-only combs (no cups or caps in any diagram) give witness value exactly 0 for A, AB
  (d = 6, 8, 12, 16, 64). All of the signal sits in diagrams with cups.
- Through-line cut. Let t(D) be the number of strands of a diagram that run from top to bottom.
  Keeping only diagrams with t <= t_min + 2 reproduces the full optimum:
    AB  (t_min = 0, cut at 2): 88 of 168 two-object variables; d=8 .322722, d=16 .374052 (= full).
    AAB (t_min = 2, cut at 4): 1,872 of 2,592; d=6 .356649 against .356605 for the full problem
        (both "optimal_inaccurate"; the earlier full value was .3570).
  The cut at t_min alone (all 576 AAB diagrams have t = 2) is infeasible: the comb's trace
  conditions need the extra through-lines. Diagrams with at most t through-lines form a two-sided
  ideal of the walled Brauer category, so the cut is a restriction to that ideal plus one level.
- Note for the scripts: call orders must use distinct labels (A1,A2,B1), not A,A,B; with repeated
  labels the strand bookkeeping loops forever. q3 files already used distinct labels.
- 4 calls with the cut (ABAB or AABB): 7,776 variables, X-algebra of 620 diagrams. The positivity
  blocks are Kronecker products of X- and Y-irreps whose coefficients are dense in all 7,776
  variables, about 3*10^9 nonzeros in total, and the irrep construction itself (620^3 arrays) runs
  out of the 15 GB here. So the exact 4-call value is not computable with this formulation and
  machine. A d = infinity formulation would make the coefficients sparse (each normalised diagram
  acts as one matrix unit on the cup-configuration modules), but the optimal coefficients scale
  with different powers of d per diagram (AB: d^1, d^2, ~d^3 between d = 8 and 16), so the limit
  problem needs a per-diagram scaling that I have not derived.
- What the q <= 3 data say once more: AAB - AB = .063, .065, .066, .066 and ABA - AB = .051, .052,
  .052 for d = 5..8, nearly constant in d. So h_AAB(inf) ~ .50 and h_ABA(inf) ~ .485, R_3 ~ 3.8-4.0
  (R_q = 16 h_q(inf)^2; R_1 = 1, R_2 ~ 3). The third call adds far less than the second.
(l) A sharper conjecture with an explicit constant, and the mechanism behind it (Dec 11, late). [NUMERICAL + HEURISTIC]
- Reading the optimal AB comb (d = 16, `/tmp/ab16.pkl`, printed with `/tmp/show.py`): branch 1
  (control 1 = B after A) is the plain routing P -> A -> B -> F with weight O(1). Branch 0 is the
  causal comb "send P into B, feed A maximally mixed junk, output A's output, discard B's output",
  with weight 1/d. At large d this already reproduces A o B on the diagonal (A o B is depolarising up
  to O(1/d)). The cross block is carried by the acausal full routing P -> B -> A -> F with
  coefficient ~0.55/d. So branch 0 is a causal process that contains the reverse-order routing with
  probability ~1/d^2, and the coherence is ~ sqrt(1/d^2 * 1) = 1/d, i.e. h = O(1). This is the
  probabilistic "guess the time-reversed wiring" mechanism of port-based teleportation and
  probabilistic inversion, whose success probability with n resources is n/(n + d^2 - 1).
- With R_q = 16 h_q(inf)^2: R_1 = 1 (exact), R_AB = 3.00 (fit .432-.434 against sqrt(3)/4 = .4330),
  R_AAB ~ 4.0 (AAB - AB = .063, .065, .066, .066 for d = 5..8, so h_AAB(inf) ~ .433 + .067 = .50),
  R_ABA ~ 3.8, R_AA ~ 1.1. With both call types present, R_q = q + 1 for q = 2, 3.
- Conjecture 15.3. For every comb with q calls (any fixed order) and every d,
      h_q(d) <= sqrt(q + 1) / 4,
  with equality as d -> infinity for q = 2, 3 in the best order. All values in 10.17-10.18 satisfy it.
  Consequence: the witness gives eps >= p_-/2 - h_q/d, so any comb with error eps < 1/4 needs
      q + 1 >= (1 - 4 eps)^2 d^2 - O(d),
  i.e. Q_eps >= Omega(d^2) at every constant eps < 1/4, matching dPBT's d^2 in the d-direction.
  (The witness cannot say anything about the eps-exponent; that remains the separate fixed-d gap.)
- Proof architecture this suggests. Cauchy-Schwarz across the two control blocks,
      |cross| <= sqrt(w_0 * w_1),
  where w_1 <= 1 is branch 1's weight on the forward wirings and w_0 is the weight a causal comb with
  q slots (plus the free pair P, F) can put on the span of the (q+1)! unitary wirings. That weight is
  exactly what Theorem 3.6 of 2507.05736 bounds: X * E_U[|U>><<U|^{(x)(q+1)}] <= (q+1)/d I(x)I, so
  w_0 <= (q+1)/d^2 and h <= (d/4) sqrt((q+1)/d^2) = sqrt(q+1)/4, the conjectured constant on the nose.
  The gap in this argument: the switch witness averaged over W pairs the comb with
  E_W[(twisted SWAP)^{(x)(|S|+1)}], the *partial transpose* (on the slot inputs and P) of the unitary
  twirl projector, not the projector itself, because each Werner-Holevo call is
  (d Dep + Ad_W o T)/(d+1). So the Cauchy-Schwarz must be done in a frame where the transposes are
  absorbed, and that is where every earlier attempt (g, h, j) lost the factor. The data say the
  constant survives, so a frame that absorbs the transposes should exist.
- Update (Dec 11, after 19:30 UTC). AAB with the through-line cut t <= 4 (exact, see (k)) at larger d:
  d = 6 .356649, 8 .388544, 10 .408835, 12 .422867, 16 .441033 (Clarabel "optimal_inaccurate", tol 1e-9).
  Least-squares fit a + b/d + c/d^2 on all five: a = .4992, so R_AAB = 16 a^2 = 3.987; on d = 10, 12, 16
  alone: a = .4997, R_AAB = 3.995. So h_AAB(inf) = 1/2 = sqrt(4)/4 to three digits, and R_q = q + 1 holds
  at q = 3 as well. This is strong support for Conjecture 15.3 with its exact constant.
(m) Reformulations that a proof can start from (Dec 11, evening). [PROVED identities + HEURISTIC]
- The witness in vector form. Use G_W = (W^T (x) I) SWAP_{FR} (W^dag (x) I) on (output F, reference R).
  It maps the switch's branch A o B (B first) onto the branch B o A record by record. With records r
  (each call's measured vector) shared between the branches,
      Lambda = E_W int dr < Phi_1(r,W) | G_W | Phi_0(r,W) >,
  and the switch value is p_-/2 up to the identity piece of Pi_asym.
- Branch-1 rewriting. G_W^dag Phi_1 cancels the W^T of branch 1's last B sample (W-bar W^T = I).
  It moves the reference into F with a fresh W, which by the transpose trick is W^T on the input at
  time 0. So Lambda = < Theta_1 | Phi_0 >, where Theta_1 is branch 1's forward process with ONE W^T
  query moved from its last call to the very front. Both Theta_1 and Phi_0 are holomorphic of degree
  q in W. A definite-order branch 0 has to reproduce a process in which a query acts before the
  call that carries it. Records pin every query to its time slot, and that is the whole difficulty.
  With clean unitary calls nothing is recorded, and the switch costs O(1) calls (the known
  2-copies-of-U trick), so any proof must use the records.
- Branch-0 rewriting. Equivalently Lambda = E_W < Phi_1 | SWAP_{FR} | (W^dag o comb_0 o W) Phi >: branch 1
  must overlap the TRANSPOSE (time reversal) of branch 0 conjugated by W.
- Purified calls carry no transposes. Each B call is (W (x) W)_{E1E2} V W^dag_in, with V the W-free
  dilation in the summary. The env factor cancels in the overlap, so in Lambda every A call is
  "V, then W on the output" and every B call is "W^dag on the input, then V". The partial transposes
  of (l) reappear only when the shared env of V is traced out, i.e. when V's two copies (one per
  branch) are contracted into Psi acting on the cross operator.
- Why the constant matches time reversal. Conjecture 15.3 says (4 h_q / d)^2 <= (q+1)/d^2, which is
  exactly the optimal fidelity of approximate unitary inversion with q queries. arXiv 2507.05736
  proves that bound for EVERY q (adaptive, coherent): X * E_U[|U>><<U|^{(x)(n+1)}] <= (n+1)/d I (x) I,
  via stair operators A_k with tr A_k <= (k+1)/k I (x) A_{k-1} and tr A_1 = (2/d) I (x) I.
  So inversion needs Omega((1-eps) d^2) queries even at constant error, and the conjecture is
  "the switch witness is no easier than time reversal". A direct reduction is blocked: B calls
  contain W^dag, so the instance gives access to both W and W^dag, and inversion is free for the
  unitary parts. The hardness has to come through V's records. The route left: generalise the stair
  operators from U^{(x)(n+1)} (permutations) to the typed setting here, where A outputs carry W,
  B inputs carry W-bar and each slot carries the fixed twist (I + SWAP)/(d+1). The base case would
  be tr A_1 = (2/d) I (x) I with the twist inserted, and the step would contract one EB slot at a time.
(n) One-sided Cauchy-Schwarz is tight for the orders A^n B; closed forms; what a general proof needs (Dec 11, night). [NUMERICAL + PROVED reductions]
- Cauchy-Schwarz with the uniform tester on branch 1 only (`cs2.py`, objective twirled first):
      h <= 2 sqrt(v_P),  v_P = d^{q+1} max_{J0 comb} Tr[J0 Q],  Q = Obar_01 Obar_10 (on object (0,0)).
  This is a single-comb problem. Values (h-bound vs exact h):
      A1: exact for every d; 64 v_P = d^2 (d-1)/(d+1)^3 (checked d = 3..256), so h_1 = 1/4 at d = inf.
      AB: .247871/.238759 (d=4), .297247/.292206 (6), .325909/.322722 (8), .357750/.356149 (12),
          .375008/.374052 (16); gap = 0.65/d^2. Closed form (fits d = 4..32 to 6 digits):
          64 v_P(AB) = d^3 (d-1)(3d+4)/(d+1)^5  -> 3.
      AAB: .363651/.356650 (d=6), .392988/~.3885 (8); same 0.6-0.7/d^2 gap. 64 v_P(AAB) -> 4.
      BA: the bound is trivial (~ d/4); for orders where branch 1 needs the reversed wire the
      uniform tester must go on branch 0 instead. Mixed orders (ABA) need both sides.
- Structure of Q at large d (`/tmp/showP.py`, contributions at the optimum via CONTRIB=):
      Q ~ (1/64) [ E_B + sum_j E_{A_j} + sum_j R_j + small cross terms ],
  E_B = Phi(P->B i) (x) I, E_{A_j} = Phi(A_j o -> F) (x) I, R_j = Phi(P->B i) Phi(B o->A_j i)
  Phi(A_j o->F) (x) I (the reversed routing). At the optimum E_B and the E_A group each give 1/64 (the
  A_j compete for F), and each R_j gives 1/64: AB = 1+1+1, AAB = 1+1+2, A1 = 1 (E_A only).
- Single-comb tester ansatz (`ans1.py`): T0 = a N + sum_j b_j L_j, N uniform, L_j = Phi(A_j i, B o) (x) I
  (prepare Phi, send half into A_j, project B's output onto it); cost a + sum b_j/d.
      AB: .256000 (d=4), .328486 (8), .375745 (16), .402970 (32): within 0.1% at d=32;
          a -> 2/64, b/d -> 1/64 (noise pays for E_A and E_B, the loop pays for R).
      AAB: .388819 (6), .409246 (8), .433815 (12) against exact ~.3637/.3930/~.4229: 2.6% at d=12.
  The exact single tester for AAB (`sdual.py` SPARSE) adds loop (x) Phi(P, B i) terms with a traceless
  correction sum_j Phi(A_j i, B o) - c I on B o, i.e. a port-based-teleportation measurement with the
  A inputs as ports. This is the "PBT success N/(N+d^2-1)" mechanism of (l) made explicit.
- Reduction of all orders to alternating ones [PROVED]. An unused call (fixed input, output discarded,
  the same in both branches) leaves the coherence unchanged, so h is monotone under inserting calls.
  Every order with q calls is a subsequence of (AB)^q, hence h_q(any order) <= h_{(AB)^q}. So a bound
  for the alternating family alone suffices, but there both branches have natural pairs (B_k before
  A_{k+1}, A_k before B_k), and the one-sided reduction does not apply.
- What a uniform proof must deliver: h_q <= C sqrt(q+1) for q <= c d^2 (any constant C), which with
  monotonicity gives Q_eps = Omega(d^2) at every constant eps < p_-/2. A bound of the form C(1 + q/d)
  is not true (h_q ~ sqrt(q)/4 exceeds it near q ~ d), so the sqrt must come from a monogamy/PBT-type
  inequality, not from a call-by-call hybrid argument.

(o) Dec 11 evening: a factored one-sided solver reaches 4 calls [NUMERICAL].
- rgroup.py (single comb, maximize a chosen routing diagram) cannot test monogamy: in the typed
  frame the "reversed" routing P:Bi, Bo:Ai, Ao:F is simply the invariant pairing (value d = a
  probability 1/d^2 per unnormalized Phi), while the "forward" routing is not invariant. 3-call runs
  also fail in Clarabel. Dropped.
- The exact 4-call two-sided SDP is out of reach here: N = 63360 diagrams and a dense positivity map
  of about 6e10 entries. cs2's Gram twirl also does not fit (63360^2).
- cs4.py: same bound as cs2 (h <= 2 sqrt(v_P)), but every diagram is factored as X part x Y part, so
  the twirl is GX^{-1} Ob GY^{-T}, O01*O10 uses product tables, and positivity uses one intermediate
  variable per X irrep. Checks: AB d=4,8 gives .247871, .325909 (= cs2); AAB d=8 .038595 (cs2 .038610).
- A,A,B,B at d=8: vP = .043679, 64 vP = 2.795 (AB 1.699, AAB 2.470 at the same d).
  Limits known so far: 64 vP -> 3 (AB), about 4 (AAB). Linear growth predicts 5 for AABB, pairwise-
  additive reversed pairs predict 6. At d=8 AB and AAB sit at .57 and .62 of their limits; the same
  factor puts AABB near 4.5-4.9, i.e. on the linear side. d=12, 16 running (aabb_cs4.out).
- A,A,B,B more points [NUMERICAL, Clarabel "optimal_inaccurate"; d>=10 fails]: vP = .039092 (d=6),
  .041642 (7), .043679 (8). A,A,B with the same code: .033062, .036108, .038595.
  Ratio AABB/AAB = 1.1824, 1.1532, 1.1317. A fit r(d) = r_inf + a/d + b/d^2 through the three points
  gives r_inf = 0.99. The same fit on AAB/AB (AB from its closed form) gives 1.330, against the known
  limit 4/3, so the method is calibrated. Reading: at d = infinity the second B adds essentially
  nothing to the one-sided bound, 64 vP(AABB) -> about 4, below q+1 = 5 and far below the 6 that
  pairwise-additive reversed pairs would give. B calls compete (only one can take the input), as the
  port-teleportation picture predicts. This is evidence against quadratic growth, not a proof, and
  it is for the one-sided bound on A^2 B^2, not for alternating orders.
- Control A,A,A,B: vP = .044452 (d=6), .048186 (7); d=8 fails in the solver. Ratio to AAB 1.3445,
  1.3345; a two-point 1/d fit gives about 1.27 (the same fit gives 1.322 for AAB/AB, true 4/3), so
  64 vP(AAAB) -> about 5 = q+1. Together: in the one-sided bound each extra A (a port before B) adds
  one unit and an extra B adds none.
- A,B,A,B one-sided: vP = .3865 at d=6 (h-bound 1.24), trivial as for B,A. Alternating orders need
  testers on both branches; the 4-call two-sided problem does not fit here.

### §10.19(p) Candidate route for alternating orders: split by which B receives the input (Dec 13, CONJECTURAL; corrected)
- Correction to the first version of this note (Dec 13 07:15): splitting h over "the call of first reversal" with one
  unit c = 1/16 per call gives R_q <= q, which the exact data already violate (R_AB = 3 > 2). The bookkeeping must
  follow the unit structure of §10.19(n): Q ~ (1/64)[E_B + sum_j E_Aj + sum_j R_j], with E_B one unit, the E_A group one unit
  in total (the A outputs compete for F), and one unit per reversed pair R_j = Phi(P,B i)Phi(B o,A_j i)Phi(A_j o,F).
- Unit model that fits every 1- to 4-call number we have (one-sided bound, d -> inf):
      R = 1 + [a B call is present] + #(A calls that precede the B call that receives P).
  A: 1. AB: 3. AAB: 4. AAAB: 5 (fit ~5). AABB: 4 (fit ~4; the second B adds nothing). ABA exact two-sided 3.8:
  one side gives 3, the second side adds 0.8. So: B calls compete for the single input P (monogamy), and A calls add
  like the ports of port-based teleportation (each earlier A is one more port the reversed wire can exit through).
- Proof route this suggests (replaces the time split):
  (L1) Classical receiver: without loss, which B receives P can be taken as a classical choice k with weights
       p_k, sum p_k <= 1. Then h is a convex combination over k, so h^2 <= max_k R_k / 16, not a sum over k.
       Numerical support: AABB ~ AAB. This is the monogamy step; a coherent superposition over receivers must be
       shown not to help (sender-side analogue of PBT's port monogamy).
  (L2) Port additivity: for a fixed receiver B_k with n_k earlier A ports, the reversed-wire weight is at most the
       probabilistic-PBT / probabilistic-inversion success n/(n + d^2 - 1) <= n/d^2 (proved for unitary queries:
       Ishizaka-Hiroshima / Studzinski et al. for parallel PBT, Thm 3.6 of 2507.05736 for adaptive inversion).
       Needed: the same bound when the ports are Werner-Holevo calls, i.e. with the transposes of Psi absorbed.
  (L1)+(L2) give R <= 2 + max_k n_k <= q + 1 on every order, alternating ones included, i.e. Conjecture 15.3:
  h_q <= sqrt(q+1)/4 and Omega(d^2) at constant eps < 1/4. The PBT form also explains the saturation point:
  n/(n+d^2-1) reaches a constant exactly at n ~ d^2.
- Status: neither lemma is proved. (L2) is the same missing transposed stair-operator bound as §10.19(i)/(l).
  (L1) is new and is the specific obstacle for alternating orders, where both branches have reversed pairs.
  For alternating orders the two-sided version of (L1) is needed (receiver of P on branch 0, receiver of the
  reference on branch 1); the ABA excess 0.8 over the one-sided 3 is the size of that second-side term at q = 3.

### §10.19(q) Exact test of the "one receiver" lemma (L1): A,B,B (Dec 13) [NUMERICAL, exact two-sided SDP]
sw_sdp3.py, DIAGOBJ=1, TMAX=4 (the through-line cut that is exact for AAB, §10.19(k)); Clarabel "optimal_inaccurate".
| d | 6 | 7 | 8 |
|---|---|---|---|
| h_ABB | .304507 | .318737 | .330124 |
| h_AB (exact, §10.18) | .2922 | .3093 | .3227 |
| difference | .0123 | .0094 | .0074 |
The difference times d^2 is .44, .46, .47: ABB - AB ~ 0.46/d^2 -> 0. So at d = inf the second B adds nothing to the
two-sided coherence, R_ABB = R_AB = 3, while a second A placed before B adds a full unit (R_AAB = 4). Also h_ABB(6)
equals h_BAA(6) = .3045 (§10.18), a time-reversal symmetry. This is the first exact two-sided evidence for (L1).

Unit formula consistent with every value we have (exact or one-sided, d -> inf):
    R(order) = 2 + max_k #{A calls before B_k} + max_j #{B calls before A_j}     (R = 1 if only one call type occurs)
  A 1, AA ~1.1, AB 3, AAB 4, ABB 3, BAA 3, ABA = BAB 4 (data 3.8-4.0), AAAB 5 (one-sided ~5), AABB 4 (one-sided ~4).
  Reading: forward pairs (A before B) count once per A for the single B that receives the input; reversed pairs
  (B before A) count once per B for the single A that delivers the output. Repeating the receiving letter adds nothing.
Consequence: for every order R <= q + 1, with equality exactly on the alternating family (AB)^m, where the formula gives
2 + m + (m - 1) = 2m + 1 = q + 1. So the formula, if true, is precisely Conjecture 15.3 (h_q <= sqrt(q+1)/4) and gives
Omega(d^2) at every constant eps < 1/4. The two lemmas needed are (L1) for each side (a classical receiver of the
input and a classical deliverer of the output) and (L2) port additivity with Werner-Holevo ports.
