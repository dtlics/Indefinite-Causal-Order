# Linewidth information per second with a fixed time cost per pulse pair

Consider a receiver that takes two samples of a real narrowband noise field, waits their chosen separation \(\tau\), and spends a further \(t_c\) preparing and reading out the pair. At a carrier-to-linewidth ratio \(\omega/\Gamma=9.07998\), repeatedly sampling one **fixed half-period** with the switch gives **at least 6.16% more local information per elapsed time** than every chronological choice of sample separations. The result holds for every common \(t_c\ge0\). At equal local precision this corresponds to at least 5.8% less time, before rounding to whole packets. [Spin-rotation and readout model](../../02-open-systems/correlated-pulse-areas.md) · [All-delay matrix certificate](adjustable-lag.md)

Each independent packet holds two Gaussian pulse areas with common known variance \(v=\ln4\) and covariance \(c=v e^{-\Gamma\tau}\cos(\omega\tau)\). Their spin-rotation axes have known inner product \(1/2\) and a fresh random common orientation. Both complete contacts are available once. The chronological receiver may use entangled probes, quantum memory, either contact order or polarity, collective readout, and unequal delays chosen from previously completed records. It commits to each delay before inspecting the packet. The native real-field comparison allows neither receiver a programmable relative quadrature in the acquisition.

## One physical lag suffices across all preparation times

Use \(u=\Gamma\tau,\ h=\Gamma t_c\), and measure information about \(\log\Gamma\), so \(J=\Gamma^2F_\Gamma\). The physical carrier and the programmed delays stay fixed on differentiating \(\Gamma\). Choose the nominal ratio by setting the first half-period to \(u_*=\ln[\ln 4/\ln(8/3)]=0.34599115\). At that half-period \(c=-\ln(8/3)\). The three switched flags give \(J_s>0.0377840\) and \(J_s/u_*>0.1092052\). A continuum bound on every chronological lag gives

\[
J_{\rm ord}(\text{one contribution})\le A=0.0355895,\qquad
J_{\rm ord}(\text{one contribution})\le Bu,\quad B=0.1006491 .
\]

These are bounds on the derivative term added by a packet, even when its outputs enter later coherent operations. The zero-overlap purification from the [adjustable-delay proof](adjustable-lag.md) makes these terms additive upper bounds. To check the constants, partition \(u/u_*\) into cells of width \(1/1024\) up to 11 half-periods. Bound the exponential and \(|\cos(\pi u/u_*)|\) on each cell, then look up the certified covariance information. For later times, \(u^ke^{-2u}\) decreases for both \(k=1,2\). This also covers nearly coincident samples. Since the covariance information stays bounded at \(u=0\) and \(\partial_{\log\Gamma}c=-uc\), their information per unit lag tends to zero.

For \(n\) serial packets with total dimensionless dwell \(U=\sum_i u_i\), the ordinary information is at most \(\min(An,BU)\). Maximizing its ratio to \(nh+U\) gives \(A/(h+A/B)\), since the two bounds cross at \(U/n=A/B\). For classically adaptive lag choices use the expected total dwell, or charge the full preassigned budget. The repeated switch gives \(J_s/(h+u_*)\). Their ratio is bounded below by

\[
\min\left(\frac{J_s}{A},\frac{J_s}{u_* B}\right)>1.0616 .
\]

**Unequal instrument times.** If the switch takes an extra \(\Delta t\) per acquisition, it still beats the ideal chronological ceiling whenever
\(\Delta t<0.0294/\Gamma+0.0616\,t_c\). For instance, at \(\Gamma=1000\ {\rm s}^{-1}\), the lag is approximately \(346\ \mu{\rm s}\) and the extra-time allowance is \(29.4\ \mu{\rm s}\) plus 6.16% of the common preparation and readout time. This is a design tolerance. It assumes serial acquisitions with independent waveforms, negligible capture width and calibrated pulse variance. Parallel recording, finite integration windows, or correlations between successive packets change the time or information model. [Finite capture and reset](finite-capture-and-reset.md)

## If both receivers can program the acquisition phase

A phase-sensitive capture can put a negative covariance antinode at a chosen delay. On the switch it suffices to choose the best of four preset values \(q=e^{|c|}\) for the measured overhead. Each preset is an alternative to repeat on all attempts. In increasing order of dimensionless lag the choices are

| \(q\) | \(u=\ln(v/\ln q)\) | Information per pair | Information per unit \(u\) |
|---:|---:|---:|---:|
| 2.84 | 0.28376 | 0.034491 | 0.12155 |
| 2.78 | 0.30443 | 0.035799 | 0.11759 |
| 2.69 | 0.33715 | 0.037430 | 0.11102 |
| 2.60 | 0.37214 | 0.038635 | 0.10382 |

Even if the ordinary receiver programs every lag and phase freely, these four settings guarantee **over 2.09% more information per elapsed time** at every common overhead. For each of the 129 covariance intervals in the matrix certificate, take its caps \(A_i,B_i\) on information per pair and per unit lag. The verifier finds a switched setting \(j\) with both \(J_j/A_i>1.0209\) and \((J_j/u_j)/B_i>1.0209\) in every interval. The same elapsed-time inequality applies separately to each interval. The largest of the four switched rates therefore exceeds every ordinary rate, including any weighted average across unequal delays. [Rational scalar checks](check_wall_clock.py) · [Underlying matrix certificates](lag-cover.json)
