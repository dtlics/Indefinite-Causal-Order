# Four-angle correlations in moving colloids

An evolving pair of directors lets an optical switch measure whether their relative angle persists or reverses. Both quadratures of this four-angle signal are also accessible to a **single photon traversing the same two sites in fixed order**, provided both contacts fit within the early or late time bin. If the apparatus permits only one contact per bin, two time-bin-entangled probes, each permanently assigned to one site, reproduce the signal with one contact per site in every history. Existing colloid experiments establish the material dynamics and a strong microscope benchmark.

## What the fringe measures

Let \(\delta_t=\phi_A(t)-\phi_B(t)\) for two tagged particles or registered sites. With integer \(j\) and \(m=2j\), the harmonic \(u_t=e^{im\delta_t}\) is well defined for head-tail-symmetric directors. Define

\[
F_-(\tau)=\mathbb E[u_0u_\tau^*],\qquad F_+(\tau)=\mathbb E[u_0u_\tau].
\]

\(F_-\) measures the change of relative angle, with a complex phase sensitive to directed relative rotation. \(F_+\) measures the sum of the early and late offsets. A narrow distribution about a locked relative angle \(\mu\) gives \(F_+\) a phase near \(2m\mu\). If the joint two-time law is invariant under adding any constant to both relative angles, \(F_+=0\) even when \(F_-\) is large. Rotating the whole specimen adds the same angle to \(\phi_A\) and \(\phi_B\) and leaves *both* observables invariant.

One useful model is a stationary Gaussian fluctuation of the relative angle around \(\mu\), with variance \(V\) and covariance \(C(\tau)\). Its wrapped harmonic moments obey

\[
F_-=e^{-m^2[V-C(\tau)]},\qquad F_+=e^{2im\mu}e^{-m^2[V+C(\tau)]}.
\]

Thus \(\log(|F_-|/|F_+|)/(2m^2)\) recovers the covariance, even with a multiplicative readout visibility common to both magnitudes. For \(12^\circ\) rms relative twist, \(C(\tau)=V/2\), and \(m=2\), the predicted magnitudes are \(0.9160\) and \(0.7686\), respectively. This is a model example. A jump process or a broad distribution of locked orientations can have different harmonic statistics.

## What experiments already resolve

| Experiment | Published observable | Relation to this proposal |
|---|---|---|
| Phase locking of pairs of optically driven spheroids | Brzobohatý et al. observed locking of the relative rotation phase. A subsequent model reproduced the locking with an orientation-dependent optical torque. | A concrete system where the relative offset carries physical information. The trapping light itself changes the torques, so an extra sensing beam needs a backaction measurement. [Experiment](https://doi.org/10.1364/OE.23.007273) · [Torque model](https://doi.org/10.1103/PhysRevA.93.023842) |
| Glassy monolayers of colloidal ellipsoids and rods | Zheng et al. tracked particle orientations at about \(1^\circ\) angular resolution over hours and computed the spatial correlation of an indicator for small angular displacements. Liu et al. recorded around 2,000 short rods at 1 or 5 frames/s and used a continuously weighted angular mobility. | These four-point observables count correlated *magnitudes* of motion. The underlying signed, registered director trajectories can supply \(F_\pm\) in postprocessing at even \(m\). A published angular resolution does not specify the covariance of errors across frames. [Zheng et al.](https://doi.org/10.1038/ncomms4829) · [Liu et al.](https://doi.org/10.1088/1367-2630/abbfd1) |
| Angular X-ray cross-correlation in supercooled colloids | Striker et al. correlated angular intensity-autocorrelation functions at different times. At one scattering radius the Fourier coefficients of the angular autocorrelation are proportional to \(\lvert I_n\rvert^2\). | Their statistic can detect persistence of speckle symmetry but is invariant to rigid rotation of a pattern at fixed harmonic strengths. Raw scattering harmonics can retain relative phases. Inferring two tagged real-space angles requires extra spatial or structural information. [Striker et al.](https://doi.org/10.1021/acs.jpclett.3c00631) |

For resolved trajectories, the camera estimator is simply the average of the observed \(e^{im(\delta_0\pm\delta_\tau)}\). If four independent Gaussian angular measurement errors each have standard deviation \(1^\circ\), it retains **99.76%** of the true complex signal for \(m=2\), or **99.03%** for \(m=4\). These percentages follow from the assumed error model, \(e^{-2m^2\sigma_{\rm cam}^2}\). They are not measured visibilities of either microscope. A calibrated covariance matrix \(\Sigma\) instead gives attenuation \(e^{-m^2 d^\top\Sigma d/2}\) for coefficient vector \(d=(1,-1,\pm1,\mp1)\). Registered raw angles furnish both quadratures and many pairs or lags per movie. Counting independent samples still requires the measured space-time correlation lengths and the illumination dose.

## Three ways to interrogate the pair

An ideal half-turn at azimuth \(\phi\) flips an extremal spin with amplitude \(e^{ism\phi}\), where \(s=\pm1\) denotes its input projection and a fixed common phase is suppressed. For ordinary circular polarization a half-wave element gives \(m=2\). Thin, weakly birefringent colloids need a separate calibration of the helicity-conversion probability, scalar optical phase and which-path scattering before using this model. [Optical geometric-phase experiment](https://doi.org/10.1364/OE.14.004208)

| Geometry | Two coherent histories | Resource and signal |
|---|---|---|
| One routed probe | \(A_eB_l\) and \(B_eA_l\), with early and late labels \(e,l\) | One particle visits one site in each bin. The second half-turn acts on the reversed spin, so the relative phase is \(m(\delta_e+\delta_l)\). Inverting the spin once between encounters changes it to \(m(\delta_e-\delta_l)\). The apparatus addresses four space-time points on a forward-running sample. |
| One probe, fixed order | \(A_eB_e\) and \(A_lB_l\) | Launch an early/late superposition through the same forward \(A\to B\) relay. Early input spin is \(+j\). Late input \(-j\) gives \(F_+\), and late input \(+j\) gives \(F_-\). Both half-turns restore the input in each branch. Erase the known helicity and analyze the time bin. Each history has one particle and one visit per site, with two visits in its occupied bin. |
| Two probes, fixed local paths | \(\lvert e,+j\rangle_A\lvert l,sj\rangle_B\) and \(\lvert l,sj\rangle_A\lvert e,+j\rangle_B\) | Prepare the balanced superposition. Each probe always goes to its own site. The relative phase is \(m(\delta_e-s\delta_l)\). Use \(s=-1\) for \(F_+\), \(s=+1\) for \(F_-\). Local spin/time-bin erasers and joint \(X X\) or \(X Y\) parity recover its two quadratures up to the analyzer sign convention. Every history uses one contact per bin and one per site. |

Time-bin entangled photon pairs and parallel distributed measurements of differential optical phase have been demonstrated. Transferring these capabilities to the evolving material requires sufficient pair flux, a stable bin analyzer and a common time reference across the selected lag. Independent, angle-insensitive losses give probability \(\eta_A\eta_B\) for the complete contact record in all three ideal geometries. Detector efficiency enters once for one detected photon and twice for a detected pair. Under loss, the actual number of second contacts in a serial relay also depends on first-site transmission. [Time-bin pair experiment](https://doi.org/10.1103/PhysRevA.78.012345) · [Distributed phase experiment](https://doi.org/10.1103/PhysRevX.11.031009)

For the one-photon fixed-order relay with flight time \(\epsilon\) from \(A\) to \(B\), the measured twist in each bin is \(\phi_A(t)-\phi_B(t+\epsilon)\). For stationary increments, either complex fringe differs from its zero-flight-time target by at most

\[
2|m|\sqrt{\mathbb E\!\left[(\phi_B(t+\epsilon)-\phi_B(t))^2\right]} .
\]

This follows from \(|e^{ix}-e^{iy}|\le|x-y|\) and holds without Gaussian dynamics. If \(|m|=2\), an rms angular increment of \(0.1^\circ\) during the relay implies an absolute fringe error below 0.007. The lag \(\tau\) between bins can be much longer than the relay flight time. Drifting scalar phases require separate care. The routed probe and two local probes sample the same scalar phase difference \(\chi_{Ae}+\chi_{Bl}-\chi_{Be}-\chi_{Al}\). The fixed-order relay samples \(\chi_{Ae}+\chi_{Be}-\chi_{Al}-\chi_{Bl}\). Stable or independently referenced site phases are required for the three measurements to recover the same material observable.

A buried material can prevent ordinary imaging, but each switched route still needs a coherent, phase-calibrated coupling to the same microscopic sites. If each of \(A\) and \(B\) independently samples a random domain at each epoch and only a repeated domain pair carries the desired four-point moment, its weight is the probability of selecting the same domain at both sites across epochs. For uniform choices among \(n_A,n_B\) domains this is \(1/(n_A n_B)\). A registered near-field transducer could remove that dilution. A switch-specific claim then additionally needs a physical reason the sample excludes a fixed-order same-bin relay and the two-probe time-bin measurement at matched exposure.

[Trajectory and numerical checks](check_dynamic_twist_material.py)
