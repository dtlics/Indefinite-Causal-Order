# Finite capture windows and reset costs for linewidth sensing

The spin-rotation linewidth result survives finite capture windows and a fixed oscillator power. At the example below, a two-lobe filter yields **0.0719634** Fisher information about the dimensionless linewidth \(\Gamma\tau\) per independent pair. The coherent ordinary upper bound is **0.0665415**. For a single continuous oscillator, finite waiting leaves correlations between pairs. Its one-pair discrimination result still holds, and its achieved score-estimator variance can be bounded directly. The many-pair ordinary information bound currently requires independent preparations. [Spin measurement and certificate](../../02-open-systems/correlated-pulse-areas.md)

## Capture a stationary field before routing

Model the source by two real Ornstein–Uhlenbeck quadratures with drift \(-\Gamma I+\omega J\), where \(J\) generates a planar rotation. Independent white drives of equal strength \(\sqrt{2\Gamma}\sigma\) keep each stationary variance at \(\sigma^2\) as the linewidth varies. A linear readout of one quadrature has covariance \(\sigma^2e^{-\Gamma|t|}\cos(\omega t)\). The spectrum has Lorentzian components at \(\pm\omega\), each with half-width \(\Gamma\). Fixed equilibrium power, known carrier and unknown damping are physical assumptions.

Let \(\tau\) be the time between the starts of the two captures, use \(s=t/\tau\), and write \(r=\Gamma\tau,\ z=-r+i\omega\tau\). An integrator multiplies the standardized scalar field by \(1\) for \(0\le s<h\) and by \(k\) for \(h\le s<2h\). The second identical capture begins at \(s=1\). A fixed gain \(g\) converts both integrals to angular pulse areas. Each value is stored and drives its own complete spin contact, along one of two axes with fixed relative orientation. Storage allows both routes to see the same pair. Applying two live fields at fixed laboratory times cannot exchange the two previously sampled field values.

For a unit-weight lobe define its variance \(V\) and the covariance \(D(t)\) between two disjoint lobes with start separation \(t\ge h\):

\[
 V=2\,\mathrm{Re}\frac{e^{zh}-1-zh}{z^2},\qquad
 D(t)=\mathrm{Re}\!\left[e^{z(t-h)}
       \left(\frac{e^{zh}-1}{z}\right)^2\right].
\]

These follow by integrating the field covariance over the two intervals. The stored area variance \(v\) and covariance \(c\) are

\[
 v/g^2=(1+k^2)V+2kD(h),\qquad
 c/g^2=(1+k^2)D(1)+k[D(1-h)+D(1+h)] .
\]

An ordinary rectangular capture tuned to \(c/v=-1/2\) at \(h=0.05,\ \omega\tau=\pi\) has \(dv/dr=-0.04536\) when scaled to \(v=2\ln2\). The derivative of this additional source of information must enter any local ordinary comparison.

## Two finite designs with fixed gain

For local estimation, choose \(k,r_*\) to solve \(dv/dr=0\) and \(c/v=-1/2\). Then choose \(g\) once to set \(v=2\ln2\). The filter and source power stay fixed as the true linewidth changes.

| Carrier and capture width | \(k\) | \(r_*\) | \(g\) | \(dc/dr\) |
|---|---:|---:|---:|---:|
| \(\omega\tau=\pi,\ 2h=0.1\) | −0.178613 | 0.692737 | 28.6024 | 0.693567 |
| \(\omega\tau=9\pi,\ 2h=0.1/9\) | −0.174782 | 0.693142 | 256.277 | 0.693152 |

At the first setting the one-pair ordinary cap is 0.0505134. For independent pairs the switched and coherent ordinary figures in the opening paragraph follow by multiplying their covariance-information values by \((dc/dr)^2\). The second setting has component quality factor \(\omega/(2\Gamma)=20.40\). At \(\tau=90\,\mu\mathrm{s}\), this corresponds to a 50 kHz carrier, 1.226 kHz half-width, two 0.5 μs lobes per capture, and an effective first-lobe RMS angular rate \(g/(2\pi\tau)=453.2\) kHz in cycles per second. With independent 4% packet loss and 98% order visibility, the main result's covariance information 0.1390685 still exceeds the ideal ordinary cap 0.13833; both numbers acquire the same finite-filter slope factor. None of these bandwidths or visibility figures are measurements of the proposed router.

The local comparison also survives smooth edges. Replace each rectangular lobe by \(f(s)=\sin^2(\pi s/h)\) on \(0\le s\le h\), with the second lobe multiplied by \(k\). The value and first derivative vanish at each join. At \(h=0.05,\ \omega\tau=\pi\), the corresponding solution is \(k=-0.108741,\ r_*=0.692907,\ g=52.7718\), giving \(dc/dr=0.693391\) and \(dv/dr=0\). The larger peak transduction compensates for the shorter effective integration. For reproducibility the within-lobe variance is \(2\int_0^h C_f(t)e^{-rt}\cos(\omega\tau t)\,dt\), where \(C_f(t)=[(h-t)(1+\tfrac12\cos\nu t)+\tfrac{3}{2\nu}\sin\nu t]/4\) and \(\nu=2\pi/h\). Disjoint-lobe integrals use the same field covariance and the two known envelopes.

For a **finite binary decision**, use rectangular lobes with \(h=0.05,\ \omega\tau=\pi,\ k=-0.17948924,\ g=28.6327384\). This is a separate receiver, chosen for the two hypotheses. At \(r_-=0.28747852\) and \(r_+=1.38527996\) the same gain produces equal variance \(2\ln2\) and respective correlations \(-3/4,-1/4\). The settings are defined by those two correlations and the equality of the two variances. The displayed decimals are rounded. The single-pair result therefore applies unchanged, giving **56.0767% switched versus at most 55.7285% ordinary**. A stationary trajectory gives these one-pair marginals without any reset.

Discrete storage can also preserve this finite decision. Round each stored angle modulo \(2\pi\) to the nearest of \(2^b\) phases. A \(2\pi\) wrap adds only an overall sign to a full spin contact, and every route uses that contact exactly once. A rounding error of magnitude \(\epsilon\) changes the output probability of any one-call test by at most \(\sin(|\epsilon|/2)\le|\epsilon|/2\). Changing the contacts one at a time bounds each receiver's probability change by \(\pi/2^b\) per pair. Charging that error to *both* receivers leaves a success gap of at least **0.000414** with 11 bits, from the ideal certified gap 0.003482. Alternatively clip both records to \(\pm4\sqrt v\) and use a 12-bit uniform linear store including its endpoints. The probability of any clipping is at most \(2\,\mathrm{erfc}(4/\sqrt2)\) under either hypothesis. Charging clipping and half-step rounding to both sides leaves at least **0.000928**. These guarantees concern storage precision at the given linewidths. Noise, phase-reference drift and route loss require separate specifications.

## Independent preparations and a continuously running source

Fresh stationary quadratures and fresh noise increments on every shot give exactly independent packets. Synthetic waveforms with independent seeds and independent initial stationary Gaussian draws implement this model. A physical reset would have to discard the old mode and prepare the same stationary distribution. Setting the quadratures to zero produces a transient. The hidden axes must also be independently refreshed. Composite-pulse NV magnetometry has used engineered OU microwave noise and a 1.2 GS/s waveform generator. Conventional two-qubit spectroscopy has measured cross spectra in a shared engineered environment. Coherent two-order access to sealed stored values, inaccessible directional calibration, and the one-use interface remain separate requirements. A receiver with both raw Gaussian areas has \(F_c=(v^2+c^2)/(v^2-c^2)^2=1.15632\), compared with the switched \(0.14960\). [Engineered OU drive](https://web.mit.edu/pcappell/www/pubs/Aiello13.pdf) · [Two-qubit cross spectroscopy](https://doi.org/10.1103/PRXQuantum.1.010305)

For one persistent source, fix a guard \(G\) between the end of a pair and the start of the next. The two stationary quadratures across the guard have two canonical correlations \(e^{-\Gamma G}\). The Markov transition density factors across the cuts. For \(N\) *whole* observed path segments, the KL divergence from independent stationary segments is exactly \(-(N-1)\log(1-e^{-2\Gamma G})\). If both receivers see only the \(2N\) stored scalar areas, their actual Gaussian covariance matrix \(\Sigma\) gives the tighter divergence \(\tfrac12\log[\det\Sigma_{\rm iid}/\det\Sigma]\), where \(\Sigma_{\rm iid}\) deletes cross-pair blocks. The trace term cancels because the diagonal blocks match. Pinsker's inequality bounds total variation by \(\sqrt{D_{\rm KL}/2}\). Independent random axes and subsequent adaptive quantum processing cannot increase it. This requires a fixed sampling schedule and an exogenous field.

| 100 pairs, first local setting | Stored-area TV upper bound | Complete-path TV upper bound | Switched score variance multiplier, upper bound |
|---|---:|---:|---:|
| \(G=4/\Gamma\) | 0.07851 | 0.12888 | 1.0006710 |
| \(G=6/\Gamma\) | 0.00844 | 0.01744 | 1.0000123 |

Total variation controls a specified bounded decision loss under each hypothesis. A success difference between two receivers can change by twice the prior-weighted bound. Such a bound gives no derivative control for Fisher information.

The last column uses the explicit switched estimator. Let \(S\) be one outcome's local score, with variance \(F\). Its conditional mean given the segment is centered and even under simultaneous inversion of both field quadratures, since every outcome probability is unchanged when both areas change sign. The OU transition on centered even functions contracts their Gaussian \(L^2\) norm by at most \(e^{-2\Gamma G}\): the first allowed Hermite degree is two, and rotation preserves each degree. Conditioning on the two segment endpoints and applying the Markov property therefore bounds the absolute score covariance at separation \(m\) by \(F e^{-2\Gamma[G+(m-1)T]}\), with \(T=(1+2h)\tau+G\). Independent preparation and measurement of the spin on each pair are assumed here. Summing the geometric series bounds the variance of the local score estimator by

\[
 \frac{1}{NF}\left(1+\frac{2e^{-2\Gamma G}}{1-e^{-2\Gamma T}}\right).
\]

The guard trades wall time for this guarantee. For the first setting at \(\tau=10\,\mu\mathrm{s}\), \(G=6/\Gamma\) yields about \(97.6\,\mu\mathrm{s}\) per pair before routing and readout. An ordinary receiver can also use information in cross-pair correlations. Its fully adaptive Fisher bound for a persistent source remains open.

At a calibrated carrier, selecting the **packet period** can reduce the wait. For identical disjoint captures the cross-covariance at lag \(t\), in units of \(\tau\), is \(\operatorname{Re}(e^{zt}L)\) for a fixed complex filter factor \(L\). Neighbor-pair entries occur at \(T/\tau,T/\tau\pm1\). Since \(\omega\tau=\pi\), the two offset entries multiply the same real covariance by negative real factors. Choosing \(T/\tau=5.499381\) puts all three at a zero of the carrier-filter correlation at the local working point. The Gaussian *neighboring* stored pairs are then independent at that one linewidth, while pairs two periods apart remain correlated. For 100 pairs, \(\Gamma G=3.04761\) now gives stored-area TV at most **0.004856**. Omitting the vanishing nearest-neighbor score covariance bounds the variance multiplier by **1.00000222**. This timing result concerns a stationary oscillator with calibrated carrier and filter. It supplies neither independence of all the pairs nor a uniform bound over a range of unknown linewidths.

The standard-library check solves both fixed-filter designs, integrates the continuous field covariance independently by midpoint quadrature, checks derivatives, and evaluates the 200-dimensional Gaussian covariance determinants. [Finite capture check](check_finite_capture.py)
