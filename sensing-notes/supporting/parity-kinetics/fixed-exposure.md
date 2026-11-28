# Resolving isolated flips at a fixed exposure time

For a ring of 12 spins, four ideal switched exposures distinguish zero isolated flips per unit time from a specified nonzero rate with **91.55% equal-prior success**. Any ordinary receiver given every bit of the final spin configuration needs **at least 7,734 independent exposures** to reach 90% at this same dwell. The calculation retains incomplete mixing by neighboring pair flips. The ordinary receiver may also learn the initial polarization and pair-flip rate. [Physical access and comparison over all dwell times](../../02-open-systems/parity-changing-events.md)

Each site flips at rate \(\gamma/K\), so \(\gamma\) denotes the **total** isolated-flip rate. Each neighboring bond independently flips its two spins at rate \(\kappa\). Let \(\beta\) be the initial mean spin sign, \(u=e^{-2\kappa t}\), \(b=\beta e^{-2\gamma t/K}\), and \(p_\gamma(y)\) the probability of the final string. Test \(\gamma=0\) against \(\gamma=\Gamma\). The examples take \(\beta=3/4,\ u=1/16,\ e^{-2\Gamma t/K}=9/10\). This specifies a different value of \(\Gamma t\) for each ring size.

| Spins | Switch success, four exposures | Ordinary exposures necessary for 90%, analytic bound | Ordinary exposures necessary for 90%, direct sum |
|---:|---:|---:|---:|
| 12 | 91.5475% | 6,647 | 7,734 |
| 16 | 93.8317% | 40,270 | 48,988 |

The switch reports the alternative upon any odd parity change. Under the null it always answers correctly. Under the alternative each readout has mean \(e^{-2\Gamma t}\). Six exposures give over 93% correct under **each** hypothesis in both rows. The table compares samples at fixed dwell. The elapsed-time comparison when the ordinary receiver may change its dwell is derived separately. [Optimized exposure analysis](../../02-open-systems/parity-changing-events.md)

## Endpoint distribution with finite mixing

For a subset \(U\) of \(w\) sites let \(\chi_U(y)=(-1)^{\sum_{i\in U}y_i}\). A bond flip changes this sign only when the bond crosses the boundary of \(U\). A nonempty proper subset with \(r\) cyclic runs has \(2r\) boundary bonds. Independence of the clocks gives

\[
\mathbb E_\gamma\chi_U=b^w u^{2r},\qquad
M_{w,r}=\frac{K}{r}\binom{w-1}{r-1}\binom{K-w-1}{r-1}.
\]

Here \(M_{w,r}\) counts the subsets by composing the occupied and empty run lengths, choosing a starting site and dividing by the number of equivalent starts. The empty and full subsets have coefficients 1 and \(b^K\). Write \(p^*(y)=2^{-K}(1+b^K\chi_{\rm all}(y))\) for the distribution uniform within each parity sector. Parseval and Cauchy–Schwarz give \(\mathrm{TV}(p_\gamma,p^*)\le\frac12\sqrt{\sum_{w,r}M_{w,r}b^{2w}u^{4r}}\). Single-site endpoint signals survive at finite \(\kappa t\).

For the two hypotheses take \(b_0=\beta\), \(b_1=\beta e^{-2\Gamma t/K}\). Define

\[
a_h=1-b_h^K-\sum_{w,r}M_{w,r} b_h^wu^{2r},\qquad
A=(b_0^K-b_1^K)^2+\sum_{w,r}M_{w,r}u^{4r}(b_0^w-b_1^w)^2 .
\]

The quantities \(a_h\) bound \(2^Kp_h(y)\) from below, and \(A=2^K\sum_y(p_0(y)-p_1(y))^2\). Both \(a_h\) are positive in the table. The affinity \(h=\sum_y\sqrt{p_0(y)p_1(y)}\) therefore satisfies \(h\ge 1-A/[2(\sqrt{a_0}+\sqrt{a_1})^2]\). For \(N\) independent strings, total variation is at most \(\sqrt{1-h^{2N}}\). Reaching 90% equal-prior success requires this upper bound to reach 0.8. The direct sum uses an inverse Walsh transform to calculate every endpoint probability as a rational number, then lower-bounds each square root in the affinity with integer arithmetic.

For local estimation at \(\gamma=\Gamma\), the same expansion yields

\[
F_{\rm ordinary}\le\frac{4t^2}{K^2a_1}
\left[K^2 b_1^{2K}+\sum_{w,r}M_{w,r}w^2 b_1^{2w}u^{4r}\right].
\]

The ideal switched readout gives \(F_{\rm sw}=4t^2 e^{-4\Gamma t}/(1-e^{-4\Gamma t})\), at least **908.09×** and **4,168.74×** the respective ordinary ceilings. These local ratios and the finite binary sample bounds concern different performance measures. The checker also validates the endpoint transform against direct stochastic evolution on four spins. [Reproduce both rows with standard Python](check_fixed_exposure.py)
