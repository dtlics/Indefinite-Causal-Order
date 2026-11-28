# Measuring the linewidth of a running classical field with two spin couplings

At a real carrier frequency \(\omega=10\Gamma\), one spin visiting two sites in a coherent superposition of the two routes gives **at least 74.85% more local linewidth information per unit acquisition time** than the chronological upper bound below. At **90% interference visibility and 90% packet survival**, the guaranteed gain is **34.45%**. The ordinary receiver can choose any precommitted delay for each pair, including different delays based on all preceding completed pairs. Both receivers pay the same fixed preparation and readout time per attempted pair. The result holds for any value of that common overhead.

The observable is the linewidth of an unbiased stationary classical Gaussian field with two Lorentzian spectral peaks and time correlation \(e^{-\Gamma|t|}\cos(\omega t)\). The scalar field illuminates both sites at once. Each site rotates the spin about its own axis, the two axes are 60° apart, and their common orientation is hidden, Haar random, and fresh on every independent shot. Both receivers have one visit per site, fixed equal coupling strengths, one spin-½ per contact, calibrated single-sample area variance \(v=2\ln2\), and no other field access. Independent shots can come from independent field realizations or stationary resets. A single indefinitely running record still has inter-shot correlations. Short consecutive interactions themselves require **no waveform storage or reset between the two visits**. Shared noise spectra have been measured with quantum probes. The randomized pair of coupling axes and the coherent router are additional resources of this theoretical model. [Two-qubit noise spectroscopy experiment](https://doi.org/10.1103/PRXQuantum.1.010305)

## What the two paths measure

The spin encounters the same field value \(\alpha\) on both routes at the first clock time and the same value \(\beta\) on both routes at the second. Route 0 visits sites \(A,B\) and route 1 visits \(B,A\). The field keeps evolving chronologically on both. This implements coherent spatial selection at two definite clock times. A circuit with such selectors can reproduce the experiment. Comparisons to the abstract switch applied to two independently supplied channels concern a different physical interface. An ordinary receiver choosing a definite site at each time has the same *ordered* process as it would for two captured, jointly Gaussian areas. It may prepare entangled inputs, act adaptively on the spin between contacts at a fixed scheduled delay, and retain quantum memory between shots. Consequently the [chronological bounds for arbitrary delays](adjustable-lag.md) apply. A delay chosen after observing the current shot's **first** rotation is an additional form of feedback.

Send half of a Bell pair through the two routes and measure Bell return and the route sign at recombination. Let \(u=\Gamma\tau, z=v e^{-u}\). At an odd carrier half-period the two areas have covariance \(c=-z\). Multiplication of the two spin rotations shows that “Bell changes and route returns \(+\)” occurs with probability

\[
 p_+=\frac{1+x}{4}(1-e^{-v-c}),\qquad x=\cos(60^\circ)=\tfrac12.
\]

When the field reverses almost perfectly at the half-period, \(\alpha+\beta\) almost vanishes. This event measures departures from that cancellation. With \(C=\cosh z,S=\sinh z\), the Bell-return probability is \(p_0=1/2+(5C/4+S)/16\), and \(p_-=1-p_0-p_+\). The derivatives in \(c\) are \(-(5S/4+C)/16,\ (3/8)e^{-v+z}\), and their negative sum. A commuting-quadrature thermal oscillator realizes the same readout at an exact half-period. The all-delay ordinary comparison here is for an exogenous **classical** field, so an earlier spin pulse cannot drive the source. [Live spin and oscillator derivation](live-oscillator.md)

## Acquisition time, visibility and losses

Use the first half-period at \(u=\pi/10\). These are local linewidth calculations with the carrier frequency, coupling, physical sampling delay and clock held fixed under differentiation. The linewidth score scale is \(\partial c/\partial\ln\Gamma=uz\). A visibility \(V\) mixes \(p_+,p_-\) with crossover probability \((1-V)/2\), and an independent, flagged survival \(\eta\) multiplies the information by \(\eta\). Bell discrimination is ideal. For a fixed number of attempts put \(h=\Gamma t_c\), where \(t_c\) is the common per-attempt overhead. The fully scheduled chronological information is bounded both by \(A n\) and by \(B\sum_i u_i\), with \(A=0.036789,B=0.118995\). Thus its information per unit of total dimensionless clock time is at most \(1/(h/A+1/B)\), including classical selection of future pairs' lags. For the switch, with information \(I\) per launched attempt, the corresponding rate is \(I/(h+u)\). The guaranteed ratio for every \(h\ge0\) is at least \(\min(I/A,(I/u)/B)\).

| Visibility | Survival | Information per launched pair | Information per unit delay | Guaranteed time-rate gain for every common overhead |
|---:|---:|---:|---:|---:|
| 100% | 100% | 0.0653672 | 0.2080703 | >74.85% |
| 90% | 90% | 0.0502629 | 0.1599919 | >34.45% |
| 80% | 90% | 0.0427479 | 0.1360708 | >14.34% |
| 75% | 90% | 0.0393680 | 0.1253124 | >5.30% |

At 90% visibility and survival there is also room for extra time required only by the router. The switch still wins if this extra time is below \(0.1082/\Gamma+0.3662\,t_c\) per attempt. For example, at \(\Gamma=1000\;\mathrm{s}^{-1}\), this is more than 108 μs even with zero common overhead. Pulse widths are neglected in this timing model. Finite gates can be modelled by integrating a running classical field within each visit if that site's coupling axis stays fixed; arbitrary optimized waveforms on each visit would require another comparator. For the fixed-lag case, [finite two-lobe window designs](finite-capture-and-reset.md) give the required variance, covariance and their derivatives without a delta-function pulse.

## Feedback and repeated visits

There is a stronger two-site receiver that measures the first spin *before deciding the delay*, and can abort a shot immediately. A separate bound for this receiver still gives **over 33.76% more local information per launched pair** at \(V=\eta=0.9\), even with arbitrary quantum memory. The finite-overhead time advantage for this extended class is certified at \(\Gamma t_c\ge0.4931\). At very short dead times early abortion can favor a chronological receiver. [First-contact feedback and its clock cost](feedback-delay.md)

The same scalar field illuminates both sites, so the choice of which two contacts are allowed has a measurable consequence. Suppose the ordinary receiver may visit the *same* site twice. It sends half a Bell pair on both visits and measures Bell return. The spin accumulates the sum angle about one fixed, possibly unknown, axis. The return probability is \([1+e^{-(v-z)}]/2\). Thus its per-pair information in \(\ln\Gamma\) is \((uz)^2/[e^{2(v-z)}-1]\). At the clock-table setting this is **0.0910242**, higher than the ideal two-site routed result of **0.0653672**. A device enforcing one exposure at each site therefore has a different sensing advantage from an ordinary magnetometer permitted to take both samples at one site. The measured quantity and allowable revisits matter in transferring the prediction to a particular experiment.

## A lower bound across all narrow real lines

In an ideal interferometer, one bit suffices at high carrier-to-width ratio. Use just \(p_+=K(1-e^{-a})\) with \(K=3/8\), \(a=v(1-e^{-u})\). Its Fisher information about \(\ln\Gamma\) per unit \(u\) is

\[
 \frac{u z^2 K e^{-2a}}{(1-e^{-a})[1-K(1-e^{-a})]}\ \ge\ Kv e^{-2(1+v)u}.
\]

The inequality follows from \(1-e^{-a}\le a\le vu\). For every \(R=\omega/\Gamma\) take the first negative antinode \(u=\pi/R\). Relative to the unrestricted chronological per-delay upper bound \(B\), this gives factors exceeding **1.71** for every \(R\ge16\), **2.73** for every \(R\ge32\), and **3.45** for every \(R\ge64\). As \(R\to\infty\), the one-bit rate tends to \((3/8) v\), over 4.36 times the ceiling. This last comparison prices accumulated field-sampling delay. Fixed electronic dead time, finite gate bandwidth and a finite probability of spurious order counts matter especially as the chosen delay shrinks. The clock table at \(R=10\) includes common dead time and explicit readout errors. [Numerical and interval verifier](check_live_clock.py)
