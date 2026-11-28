# The ordinary cost of detecting an isolated temporal correlation

With a fixed correlation order \(r\), an ordinary receiver needs order \(d^{2\lceil r/2\rceil}/\theta^2\) independent blocks to tell a parity correlation of strength \(\theta\) from zero. A fixed-order receiver attains that rate. The dimension exponent is \(r\) for even order and \(r+1\) for odd order. Each block consumes \(r\) freshly scrambled two-port specimens. A switch can instead measure a single noisy sign on each specimen and multiply the \(r\) classical results.

For example, at \(d=64,\ r=3,\ \theta=1\), an ideal ordinary receiver needs **at least 245,258 complete blocks** for equal-prior success \(2/3\) under the information bound below. At 90% visibility a switched receiver uses **two blocks** when the starting boundary is known. It reports a signal if both observed parity products are positive, succeeding with probability \(0.75\) under the null and \(0.74736025\) under the alternative. These are paired-port predictions for a deliberately isolated third-order correlation. Direct observation of the source signs would give the conventional receiver the same parity samples.

## Source and allowed interactions

A block of signs has law \(2^{-r}(1+\theta\prod_i s_i)\), with \(|\theta|\le1\). Each sign selects a Weyl commutation phase \(+i\) or \(-i\). The first moments and all lower-order sign moments agree exactly under the null and alternative. The two unitary gates in one specimen share a hidden conjugating frame. Each new specimen has a fresh independent frame conditional on its sign. Both sides get one forward encounter with each gate. An ordinary receiver may keep arbitrary memory, interleave ports across specimens, and use earlier classical outcomes to choose which untouched port to enter first. The receiver has no inverse, third encounter in the same frame, access to the sign record, or coherent superposition of the two orders.

We first grant knowledge of the block boundaries to ordinary receivers. This strengthens the converse. A uniformly random fixed boundary offset makes the signal stationary. To attain the same dimension exponent when the offset is unknown, allocate separate segments of the record to the \(r\) candidate alignments and control false alarms under the null. This costs a factor depending on \(r\). Quoted finite counts assume known boundaries. The asymptotic equivalence is in \(d\) at **fixed** \(r\), not a claim about constants uniform in \(r\).

## The sign of a strategy and interleaved experiments

Let \(W_\pm\) be the two sign-conditioned, unnormalized channel Choi operators including the Haar average. Define \(W=(W_++W_-)/2\) and \(\Delta=(W_+-W_-)/2\). A complete block is \(W^{\otimes r}+\theta\Delta^{\otimes r}\). In either chosen local order \(o\), suppose the operational strategy norm of \(\Delta\) is bounded by \(q_d\). The dual characterization supplies positive two-outcome combs \(R_+^o,R_-^o\) with deterministic sum such that \(\Delta=q_d(R_+^o-R_-^o)\). When the order first becomes known, the simulator can start this instrument in that order, retain its private outcome and continue through arbitrarily interleaved calls. Summing signed outcomes is bounded in trace norm by summing all their positive, unsigned outputs, whose total trace is one. Thus a product of \(r\) contrasts has trace norm at most \(q_d^r\) for any allowed schedule. No conditional success event is free in this replacement. Gutoski's Theorems 3 and 4 respectively establish the signed representation and positive domination used below. [Strategy-norm theorem](https://arxiv.org/abs/1008.4636)

The conjugate-phase Weyl bound gives
\[
 q_d\le \min\!\left(1,\frac{4d(d+1)+d^2\sqrt{d^2-1}}
 {(d^2-1)(d^2-4)}\right).
\]
A hybrid over \(n\) independent complete blocks then gives trace distance at most \(n|\theta|q_d^r/2\). The lower bound \(n\ge 2/(3|\theta|q_d^r)\) is sometimes numerically stronger than the information bound below. At \(d=16\), for example, it requires 15,838 blocks at \(r=4,\theta=1\). [Single-specimen Weyl calculation](../supporting/phase-precision/twirl.tex)

## An information bound that distinguishes odd and even orders

Use the paired Kraus arrays \(V_+,V_-\) from the single-specimen calculation. They reconstruct \(W_\pm=V_\pm V_\pm^\dagger\). Set
\[
 C=(V_++V_-)/2,\qquad E=(V_+-V_-)/2.
\]
Then \(W=CC^\dagger+EE^\dagger\) and \(\Delta=EC^\dagger+CE^\dagger\). The single-specimen proof chooses the relative Kraus basis so that tracing either port output in \(EC^\dagger\) gives zero, as it does in \(CE^\dagger\). In the chosen entry order every normalized ordinary tester assigns mass at most \(\Gamma_d\) to the positive tensor \(EE^\dagger\), where for \(d\ge4\) divisible by four,
\[
 \Gamma_d=\frac{d-1}{(d-2)^2(d+1)}
 +\frac{1-\sqrt{1-\lambda_d^2}}{2},\qquad
 \lambda_d=\frac{2}{(d-2)^2-2}.
\]
In particular \(\Gamma_d=O(d^{-2})\). These identities refer to a purification used for the converse. Its Kraus flags are inaccessible to the receiver. [Single-specimen purification and tester estimate](../supporting/phase-precision/phase_mixture.tex)

For \(b\in\{0,1\}^r\), let \(K_b\) be the tensor product with \(E\) in the positions where \(b_i=1\) and \(C\) elsewhere. Pair every string with its complement. Call the member with greater Hamming weight \(h\), and call its partner \(\ell\). Use a predetermined tie rule at equal weights. For each pair the two Kraus arrays
\[
 L_1=K_\ell+\theta K_h,\qquad L_2=\sqrt{1-\theta^2}K_h
\]
give the correct block Choi operator when their outer products are summed over all pairs. Differentiating these arrays at \(|\theta|<1\) gives
\[
 G=\sum_j\dot L_j\dot L_j^\dagger
   =\frac{\sum_h K_hK_h^\dagger}{1-\theta^2},
 \qquad
 B=\sum_j\dot L_j L_j^\dagger=\sum_h K_hK_\ell^\dagger.
\]

Each positive \(EE^\dagger\) is bounded above in operator order by \(\Gamma_d\) times a deterministic local comb. This follows from the single-specimen bound and positive strategy-norm duality. Each \(CC^\dagger\) is bounded by \(W\). Substitute these positive majorants in a complete interleaved tester. A term with \(j\) occurrences of \(E\) therefore has tester mass at most \(\Gamma_d^j\). For adaptive classical entry orders, the deterministic majorant for each specimen is selected **at its first visit**. The replacements are physical combs, so their summed continuation probability is one even if earlier local outcomes changed later scheduling decisions. The argument does not select a majorant after seeing future outcomes.

Every factor of \(K_hK_\ell^\dagger\) is \(EC^\dagger\) or its adjoint. For distinct differentiated blocks, a cross term in the squared derivative of the purified experiment places \(B\) on one block and \(B^\dagger\) on the other. Sum all undifferentiated later continuations, embedding the other independent blocks in the tester. At the last port of the two differentiated blocks, the tester has identity on the output because its continuation is trace preserving. The corresponding local cross factor has zero output partial trace, so the contribution vanishes. For a classical adaptive schedule, condition just before selecting that last call and sum its continuations. The local gauge has already been fixed at the first visit. Recording the classical schedule and its purification does not grant coherent choice of orders. This establishes the cancellation even when different blocks are interleaved.

The quantum Fisher information of any ordinary output after \(n\) independent blocks is bounded by four times that purification's derivative norm squared. Only the \(n\) diagonal terms remain. With
\[
 A_r=\sum_{j>r/2}\binom rj\Gamma_d^j+
 {\bf1}_{r\ {\rm even}}\tfrac12\binom r{r/2}\Gamma_d^{r/2},
 \qquad F_{\theta}^{\rm ord}\le\frac{4n A_r}{1-\theta^2},
\]
integration from zero to \(\theta\) bounds the Bures angle by \(\sqrt{nA_r}\arcsin|\theta|\). The endpoint \(|\theta|=1\) follows by a limit. Equal-prior success \(2/3\) requires an angle of at least \(\arcsin(1/3)\), hence
\[
 n\ \ge\ \left\lceil
 \frac{\arcsin(1/3)^2}{A_r\,\arcsin(|\theta|)^2}
 \right\rceil.
\]
At fixed \(r\) this gives the stated lower bound. The exponent changes in pairs because every term in \(G\) has at least \(\lceil r/2\rceil\) small positive factors.

## An ordinary receiver attains the exponent

A forward-only routing and Bell test produces a qubit from each sign \(s\) with diagonal \((1-\tau,\tau)\) and real off-diagonal entries \(s c\), where \(\tau=1/(2d^2)\) and \(c=1/(2d)\). It resets on unsuccessful heralds and counts every attempt. Let \(D=\operatorname{diag}(1-\tau,\tau)\). The block of output qubits is \(D^{\otimes r}+\theta c^r X^{\otimes r}\). [Ordinary routing circuit](../supporting/ordered-spectrum/ordered-spectrum.tex)

Accept the middle Hamming weight for even \(r\), or the two neighboring middle weights for odd \(r\), **without learning which of the two weights occurred**. The latter condition preserves the coherence that carries the odd-order signal. In the accepted subspace measure \(X^{\otimes r}\). Put \(m=\lfloor r/2\rfloor\), \(p_j=(1-\tau)^{r-j}\tau^j\). For even \(r\) the acceptance probability and conditional signed mean are
\[
 P=\binom rm p_m,\qquad u=\theta c^r/p_m .
\]
For odd \(r\) they are
\[
 P=\binom rm(p_m+p_{m+1}),\qquad u=2\theta c^r/(p_m+p_{m+1}).
\]
The null has the same \(P\) and signed mean zero. Use \(O(u^{-2})\) accepted signs for a constant-error decision. With a fixed cap of \(O(1/(P u^2))\) raw blocks the probability of too few accepted signs is also small. At fixed \(r\), \(P u^2=\Theta_r(\theta^2d^{-2\lceil r/2\rceil})\), proving attainability for both parities. The odd-order accepted outcome is itself noisy, with contrast \(\Theta_r(|\theta|/d)\).

At \(\theta=0\) the exact Fisher information of the ordinary program state has a useful check. Write \(\{z,\bar z\}\) for unordered complementary pairs of strings. The symmetric logarithmic derivative on each pair is \(2c^r X/(p_{|z|}+p_{|\bar z|})\). Hence
\[
 F_0^{\rm program}=\sum_{\{z,\bar z\}}
 \frac{4c^{2r}}{p_{|z|}+p_{|\bar z|}} .
\]
The middle-weight receiver keeps the leading dimension power in this expression. The dependence on small correlation strength also matches on both sides because \(|\theta|\le\arcsin|\theta|\le\pi|\theta|/2\).

The comparison assumes exact vanishing of all lower-order sign moments, genuinely fresh hidden frames, and matched time and loss accounting. A direct field sensor or a controller revealing its sign is a different experimental interface. The checker enumerates the complementary Kraus factors, verifies the zero partial traces in a finite model and evaluates the displayed constants. [Reproduction script](check_parity_information.py)

## When several temporal correlations change together

The same dimension law applies to a general weak perturbation of independent fair signs. Fix a bounded real function \(f(s)\) on \(r\) signs with uniform mean zero, and take
\[
 P_\theta(s)=2^{-r}[1+\theta f(s)].
\]
Expand \(f=\sum_{S\ne\varnothing}\widehat f_S\prod_{i\in S}s_i\). Let \(k\) be the smallest \(|S|\) with \(\widehat f_S\ne0\), and let \(L=\sum_S|\widehat f_S|\). For \(0<|\theta|L\le1\), the ordinary cost is
\[
 \Theta_{r,f}\!\left(d^{2\lceil k/2\rceil}/\theta^2\right)
\]
complete blocks at fixed confidence. In this regime it is the **lowest correlation order that changes** which determines the exponent. The baseline is the independent fair-sign law; arbitrary changes to another correlated baseline would require their own bound.

To see the converse, choose a subset \(S\) independently for each block with probability \(w_S=|\widehat f_S|/L\). Conditional on \(S\), place an isolated parity correlation of strength \(\theta L\,\mathrm{sgn}(\widehat f_S)\) on its chips, leaving the other chips independently fair. Averaging over \(S\) reproduces \(P_\theta\) exactly. Giving each subset label to the ordinary receiver only helps. Its distribution is independent of \(\theta\), and the remaining nuisance chips can be supplied as ordinary, independent processes. The flagged version of the information proof bounds the squared Bures angle after \(n\) blocks by
\[
 n\Big(\sum_S w_S A_{|S|}\Big)\arcsin^2(L|\theta|).
\]
Some component probabilities vanish at \(|\theta|L=1\); the bound follows by taking the endpoint limit since the Bures line element is integrable there. For fixed \(f,r\) the sum is \(O_{r,f}(d^{-2\lceil k/2\rceil})\).

For attainability, retain any one subset \(S\) of size \(k\) with a nonzero coefficient. Its marginal contains only its own parity deviation, of strength \(\theta\widehat f_S\), because every proper subset has degree below \(k\). Apply the ordinary middle-weight measurement to these chips. The switch instead multiplies their \(k\) fresh noisy signs and obtains mean \(\theta\widehat f_S v^k\). Ignoring the other measurements does not shorten the source's \(r\)-chip block. No lower-order signal may be silently ignored when claiming a stronger dimension exponent.
