# Linewidth advantage across a range of real oscillating fields

Let a stationary, real Gaussian magnetic signal have covariance proportional to \(e^{-\Gamma|t|}\cos(\omega t)\). For **every** carrier-to-width ratio \(\omega/\Gamma\ge22\), there is a physical sampling lag for which the switched spin measurement beats the upper bound for an ordinary receiver choosing any lags. The switch only needs to sample the real signal at two times. The gain grows over the range of narrow lines quantified below. The observable is the width of the noise line, a parameter shared by all packets. The [spin model](../../02-open-systems/correlated-pulse-areas.md) assumes equal calibrated pulse-area variance \(2\ln2\), two coupling directions separated by 60° in a fresh hidden common frame per independent capture, and one use of each stored spin contact. Width estimates are local about a nominal \(\Gamma\), with the carrier known well enough to set the sampling delays.

| Carrier-to-width ratio | Choose an odd half-period with \(\Gamma\tau\) in | Guaranteed gain per pair over arbitrary chronological lags |
|---|---|---:|
| Every \(\omega/\Gamma\ge22\) | [0.327, 0.614] | >0.26% |
| Every \(\omega/\Gamma\ge32\) | [0.360, 0.560] | >3.78% |
| Every \(\omega/\Gamma\ge64\) | [0.405, 0.505] | >6.63% |
| Every \(\omega/\Gamma\ge128\) | [0.430, 0.480] | >7.37% |

A second resource counts total separation of the two sampling windows, \(\sum_i\tau_i\). It describes serial capture when the delay dominates the cycle. At \(\omega/\Gamma\ge64\) the next table guarantees **over 9.24% more information per unit of accumulated delay**. At that ratio the two tables use different lags. Storage, reset, routing, readout and time between statistically independent excitations require their own time budget.

| Carrier-to-width ratio | Choose an odd half-period with \(\Gamma\tau\) in | Guaranteed gain per unit delay over arbitrary chronological lags |
|---|---|---:|
| Every \(\omega/\Gamma\ge32\) | [0.097, 0.294] | >0.34% |
| Every \(\omega/\Gamma\ge40\) | [0.110, 0.270] | >4.04% |
| Every \(\omega/\Gamma\ge64\) | [0.130, 0.230] | >9.24% |
| Every \(\omega/\Gamma\ge128\) | [0.150, 0.200] | >11.86% |

## Why every sufficiently narrow line is covered

At any odd half-period the two samples have their largest negative carrier-phase factor. Set \(R=\omega/\Gamma\), \(u=\Gamma\tau\), \(z=2\ln(2)e^{-u}\). The available antinodes are at \(u=(2j+1)\pi/R\), \(j=0,1,\ldots\). Every interval of positive \(u\) with width at least \(2\pi/R\) contains at least one. An experiment can use the smallest odd half-period at or above the tabulated lower endpoint. This gives an ordinary choice of clock times without quadrature sampling or modulation.

At these times \(c=-z\) and the derivative in \(\ln\Gamma\) at fixed physical \(\tau,\omega\) is \(uz\). Write \(C=\cosh z, S=\sinh z\). The three-outcome readout has covariance information

\[
 F_c=\frac1{16}\left[\frac{(5S/4+C)^2}{8+5C/4+S}+\frac{(2S+C)^2}{8-2C-S}+\frac{3S^2}{4C}\right].
\]

The information in a pair is \(u^2z^2 F_c\). Dividing by \(u\) gives information per unit delay in linewidth lifetimes. For the ordinary receiver, [the all-lag certificate](adjustable-lag.md) bounds these quantities by 0.036789 and 0.118995, respectively, even when it chooses the carrier quadrature and retains quantum memory. The [integer and rational verifier](check_real_carriers.py) splits each tabulated interval into cells of width 0.0005. It encloses \(z,C,S\) by Taylor series with outward rounding, places lower bounds in each positive numerator and upper bounds in the denominators, and verifies the two tables on each entire interval. The percentages are rounded down. If the positive-frequency spectral peak has angular half-width \(\Gamma\), the conventional isolated-line quality factor is \(Q=\omega/(2\Gamma)\), so the per-pair rows begin at \(Q=11\).
