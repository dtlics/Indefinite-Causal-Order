# Measuring circulation with waves on a draining vortex

A draining vortex imprints a circulation-dependent phase on surface waves. Reversing the order of two opposite angular-momentum gratings can read that phase. A conventional interferometer that launches the same two angular modes obtains the **same fringe at the same incident wave energy and with one encounter with the vortex**. The underlying wavefront effect and a conventional measurement of it have both been demonstrated in a tank.

## What the tank measured

Singh and colleagues drove standing waves from opposite sides of a 1 m by 2 m tank filled to a depth of 5 cm. Particle-image velocimetry measured the vortex circulation independently. A high-speed camera recorded the wavefronts. At dislocation parameter \(\alpha=-0.94\), their Fig. 3a shows a single nodal line in one snapshot. Fig. 4c tracks the angular positions of the nodal segments, with segments on opposite sides separated by approximately \(\pi\). On each continuous branch, their far-field relation predicts angular slope \(\dot\theta=\omega/\alpha\), where \(\omega\) is the angular wave frequency. These are rotating zeros of the surface displacement. The experiment measured a hydrodynamic wave pattern using classical illumination. Earlier deep-water experiments measured both wavefront dislocations and the scattering cross section. [Singh et al., *Communications Physics* (2026), Figs. 3–4](https://doi.org/10.1038/s42005-026-02603-w) · [Vivanco and Melo, *Physical Review E* (2004)](https://doi.org/10.1103/PhysRevE.69.026307)

For a weak current \(\mathbf u\), let \(\omega=\Omega(k)+\mathbf k\cdot\mathbf u\). At fixed driving frequency the first-order shift along a ray is \(\delta k=-k u_\parallel/c_g\) with \(c_g=d\Omega/dk\). Two paths whose difference winds once around the vortex acquire a relative flow phase

\[
\delta\phi=-\frac{k}{c_g}\oint\mathbf u\cdot d\boldsymbol\ell
=-\frac{k\Gamma}{c_g}=2\pi\alpha,\qquad
\alpha=-\frac{\Gamma}{\lambda c_g}.
\]

The sign follows the chosen loop orientation. Equivalently the susceptibility magnitude is \(\omega/(c_pc_g)\), with \(c_p=\omega/k\). The shallow-water nondispersive limit gives \(\omega/(gH)\). At finite depth, dispersion and capillarity can change the calibration. For illustration, water of depth 5 cm with wavelength 8 cm, surface tension 0.072 N/m and density \(1000\ \mathrm{kg/m^3}\) gives \(c_p=0.3612\) m/s and \(c_g=0.1973\) m/s. Using \(k/c_p\) would give 217.4 rather than 398.0 rad per \(\mathrm{m^2/s}\) of circulation. Those wavelength and material inputs specify an illustrative calculation. Core scattering, radial drain flow and boundary reflections enter the measured complex mode coefficients. [Draining-vortex partial-wave theory](https://doi.org/10.1103/PhysRevD.87.124038)

## Two grating orders and an ordinary mode interferometer

Assume an axisymmetric, linear sample with measured flux-normalized return \(t_j(\omega)\) for azimuthal angular-momentum mode \(j\). Ideal opposite spiral gratings act as \(S_{\pm q}|j\rangle=|j\pm q\rangle\). Place the same vortex propagation between the two grating encounters in either history. From incident mode \(m\), the two selected return amplitudes are

\[
S_{-q}T S_{+q}|m\rangle=t_{m+q}|m\rangle,\qquad
S_{+q}T S_{-q}|m\rangle=t_{m-q}|m\rangle .
\]

The unnormalized balanced return fringe is \(t_{m+q}t_{m-q}^*\), using the convention that unit transmission yields unit contrast. Its phase is a finite difference of the sample's partial-wave phases. The circulation slope can be calibrated by varying independently measured \(\Gamma\). The idealized Aharonov–Bohm partial-wave phase \(t_j=\exp[i\pi(|j|-|j-\alpha|)]\) illustrates the distinction between angular-mode index and sensitivity. For \(m=0\) and \(|\alpha|<q\), the relative phase is \(2\pi\alpha\) for every integer \(q>0\). Selecting a larger \(q\) does not multiply this benchmark slope.

An ordinary source can launch the same coherent superposition of \(m+q\) and \(m-q\), pass it through the tank once and mix the returned modes with a phase-calibrated analyzer. If the return or loss in each arm matters, retain a reference qubit correlated with the input mode and use controlled output decoding. In fact, let \(V\) denote the entire sample evolution including its environment. The routed device is exactly a known controlled input grating, then \(I\otimes V\), then a known controlled output grating with the assignments exchanged. A fixed chronological circuit can implement those same operations. This equivalence also covers mode mixing and environmental records when the ordinary receiver has the same mode controls, propagation and readout access.

For a passive single-excitation model with calibrated, phase-independent return probabilities \(\eta_\pm=|t_{m\pm q}|^2\) and orthogonal loss modes, let \(\delta=\arg(t_{m+q}t_{m-q}^*)\). A balanced launch gives phase Fisher information \(2\eta_+\eta_-/(\eta_++\eta_-)\) per incident excitation. Either receiver can improve it to \(4\eta_+\eta_-/(\sqrt{\eta_+}+\sqrt{\eta_-})^2\) by launching probability \(\sqrt{\eta_-}/(\sqrt{\eta_+}+\sqrt{\eta_-})\) in the plus mode. Multiply by \((\partial_\Gamma\delta)^2\) for circulation information carried by phase. These are single-excitation predictions under the specified loss model. A classical tank sensitivity needs injected energy and a measured disturbance and readout noise model. Superradiant gain also requires an amplifier-noise model. [Measured amplification and available comparison protocols](../../03-models/rotational-superradiance.md)

Two image mirrors implement a different control. For \(M_a|m\rangle=e^{2ima}|-m\rangle\), both orders sample the *same* vortex response \(t_{-m}\). Their relative phase is \(4m(a-b)\), set by the two mirror orientations. The return amplitude can still sense the vortex, but the relative order phase in this axisymmetric model does not.

The verifier checks the group-velocity susceptibility against a numerical Doppler derivative, both returned amplitudes, the angular-mirror cancellation, the loss-weighted optimum, and the calibrated conventional receiver. [Standard-library verifier](check_vortex_wavefront.py)
