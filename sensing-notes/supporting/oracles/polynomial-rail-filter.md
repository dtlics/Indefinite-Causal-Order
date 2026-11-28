# A cubic filter for a noisy spatial phase gate

In the 64-location angular example, a heralded cubic filter gives **0.04669% conditional gate error at 13.0682% success** using 50 fresh query slots. A one-pass-per-path filter at the same slot budget gives 0.98903% error at 67.0152% success. The cubic circuit cancels the leading fluctuation of the empirical phase. It requires phase coherence between paths with different numbers of active visits. [Physical angular transducer and linear filter](../../05-oracles/spatial-phase-filtration.md) · [Black-box error filtration](https://doi.org/10.1103/PhysRevLett.131.190601)

## Circuit and exact accepted gate

The desired operation is \(O_f|j,b\rangle=(-1)^{b f(j)}|j,b\rangle\). The \(D=M+1\) sectors comprise the entire inactive response \(b=0\) and one active sector for each address \(j\). Let \(\mathcal D\) remove coherence between sectors. On a selected visit to an active location the physical block contributes the ideal sign times a unit phase \(X_{i,j}\), with real calibrated mean \(c\in(0,1)\). These phases are independent across locations and the \(K\) fresh slots. On a selected visit to the inactive sector, apply a synthetic sign of the same mean, common to all inactive addresses and independent of the physical errors. An unselected visit uses the coherent bypass.

Choose a real odd polynomial \(P(z)=\sum_{\ell}a_\ell z^\ell\) of degree at most \(K\), normalized by \(\sum_\ell |a_\ell|=1\). Prepare a coherent selector labeled by subsets \(S\subseteq\{1,\ldots,K\}\), with amplitude \(\sqrt{|a_\ell|/\binom K\ell}\) on each subset of size \(\ell\). Activate precisely the selected visits. Project onto the same selector with the additional sign \(\operatorname{sgn}a_\ell\) on that size. Each path uses the ideal gate an odd number of times. The accepted amplitude in each sector, after removing its ideal sign, is

\[
 g=\sum_\ell a_\ell U_\ell,\qquad
 U_\ell=\binom K\ell^{-1}\sum_{|S|=\ell}\prod_{i\in S}X_i .
\]

Write \(\mu=P(c)\) and \(V=\mathbb E|g-\mu|^2\). Independent sectors have cross moment \(\mu^2\). The accepted operation, its probability \(s\), and its exact conditional half-diamond distance from the ideal gate are

\[
 \mathcal S(\rho)=\mu^2 O_f\rho O_f^\dagger+V\mathcal D(\rho),\qquad
 s=\mu^2+V,\qquad \epsilon=(1-1/D)V/s .
\]

The probability also holds for data entangled with a reference. The distance uses the full-pinching formula in the [single-visit derivation](../../05-oracles/spatial-phase-filtration.md). A phase with the same mean can replace a random sign even in the controlled subset circuit. In evaluating any two path amplitudes each slot supplies \(1,X,\overline X\), or \(X\overline X=1\) at a given sector. Only the first moment and the sector independence enter. The physical bypass, path phases, and independence across fresh slots must be calibrated. Reusing a single realization twice in the same slot would require additional moments.

## Cancellation to any fixed order

Define \(W_r\) as the average over size-\(r\) subsets of the products of \(X_i-c\), with \(W_0=1\). Centering each factor gives \(U_\ell=\sum_{r=0}^\ell\binom{\ell}{r}c^{\ell-r}W_r\). Two distinct centered subsets have zero cross moment because some independent centered factor appears only once. Equal subsets have second moment \((1-c^2)^r\). Consequently

\[
 \boxed{\displaystyle
 V=\sum_{r=1}^{\deg P}
 \left|\frac{P^{(r)}(c)}{r!}\right|^2
 \frac{(1-c^2)^r}{\binom Kr}.}
\]

For design visibility \(c_0>0\), set

\[
 P_m(z)=\frac{\int_0^z(c_0^2-u^2)^{m-1}\,du}
                   {\int_0^1(c_0^2+u^2)^{m-1}\,du},\qquad K\ge 2m-1 .
\]

The denominator is the sum of the absolute monomial coefficients of the numerator. At \(c=c_0\) the first \(m-1\) derivatives vanish, while \(P_m(c_0)>0\). The same cancellation holds at \(-c_0\). At fixed \(m,c_0\), the exact formula gives \(V=O(K^{-m})\), accepted error \(O(K^{-m})\), and limiting success \(P_m(c_0)^2\). The success and the required maximum number \(2m-1\) of active visits on a path both depend on the chosen order.

## The cubic filter and calibration error

For \(m=2\), put \(Z=1+3c_0^2\). The paths have one or three active visits and opposite selector signs. At actual visibility \(c\),

\[
 \mu=(3c_0^2c-c^3)/Z,\qquad
 Z^2V=
 \frac{9(c_0^2-c^2)^2(1-c^2)}{K}
 +\frac{9c^2(1-c^2)^2}{\binom K2}
 +\frac{(1-c^2)^3}{\binom K3}.
\]

A fixed visibility mismatch restores a term proportional to \(K^{-1}\). A mismatch \(O(K^{-1/2})\) preserves the cubic filter's \(O(K^{-2})\) variance. The following values use \(M=64,\ c_0=c=0.95^4\) and four captured director pairs per raw query block.

| Filter | Fresh slots per attempt | Captured pairs per attempt | Success | Conditional error | Mean captured pairs per accepted, re-preparable input |
|---|---:|---:|---:|---:|---:|
| Linear | 50 | 200 | 67.0152% | 0.98903% | 298.44 |
| Cubic | 12 | 48 | 13.1785% | 0.87082% | 364.23 |
| Cubic | 50 | 200 | 13.0682% | 0.04669% | 1,530.44 |

For an active input the mean number of selected visits per cubic attempt is \(\sum_\ell\ell |a_\ell|=(3c_0^2+3)/Z=1.66884\). The hardware must supply all \(K\) fresh slots and support paths with three signal visits. Translating selected visits into damage also requires the sample occupation and absorption at each visit.

For a finite calibration test, hold the design at \(c_0=0.95^4\) and let the actual common visibility lie in \(c_0\pm0.02\). At \(K=50\), **success is at least 13.0381% and conditional half-diamond error is at most 0.06504%** when the inactive reference has the same actual mean as the active sectors. To bound the entire interval, take \(\mu_{\min}\) as the smaller endpoint value of \(P_2(c)\), whose maximum on this interval is at \(c_0\). Upper-bound \(c^2\), \(1-c^2\), and \(|c^2-c_0^2|\) in the three nonnegative variance terms by their separate endpoint maxima. This gives \(V_{\max}<0.000086171\).

If the inactive synthetic rail instead uses the nominal \(c_0\), its accepted amplitude mean differs from the active mean. The flag probability can then depend on the input. The same success lower bound holds, and the conditional trace distance for **every input, including a reference**, is at most 0.11173%. To see this, the coherent term multiplies the sectors by their respective means through a positive diagonal operator \(G\), and the incoherent terms have total weight at most \(V_{\max}\). On any pure input the normalized coherent term alone changes its state by at most \((\mu_{\max}-\mu_{\min})/(2\mu_{\min})\), from the variance bound for the two possible eigenvalues of \(G\). Add \(V_{\max}/\mu_{\min}^2\) for the incoherent part. Purifying a mixed input gives the same bound.

The rejected branch can retain partial coherence. For calibrated matched sectors, write \(H=\sum_\ell |a_\ell|c^{2\ell}\). Tracing out the selector before reading the flag leaves coherence \(H\), so the complete failure operation is \((H-\mu^2)O_f\rho O_f^\dagger+(1-H-V)\mathcal D(\rho)\). A rejected arbitrary input generally suffers irreversible dephasing. The last table column assumes the input can be prepared anew. Independent attempts on successive unknown inputs have probability \(s^q\) of accepting all \(q\) gates. [Deterministic compilation bounds](online-distillation-limit.md) · [Exact verification and finite calibration check](check_polynomial_rail_filter.py)
