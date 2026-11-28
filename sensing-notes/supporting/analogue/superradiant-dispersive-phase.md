# Gain and dispersive phase near rotational superradiance

Two different questions arise when a rotating sample emits noise. **Did it amplify an injected field?** A pair of calibrated, opposite-phase inputs separates complex amplitude gain from an unknown thermal background. **Which side of a narrow resonance is the sample on?** At two detunings with equal gain and opposite phase, output power alone cannot tell. In the model below a switch of a full thermal mode and a dispersive sample needs **15 packets** for 95% sign identification, compared with **at least 173** for ordinary passive interferometers under the specified illuminations. An ordinary circuit with two controlled mode swaps reproduces the entire switched experiment. The physical resource is coherent routing of a populated mode as a whole.

## A two-input test with unknown temperature

Calibrate a single traveling mode so that a passive response has complex slope \(|z|\le1\). Inject coherent amplitudes \(+\alpha,-\alpha\) at the same frequency, with known real \(\alpha>0\), and heterodyne each return against the source. Within pair \(i\), an arbitrary common coherent leakage \(\mu_i\) cancels from \(D_i=(Y_{i,+}-Y_{i,-})/(2\alpha)\). Assume independent proper complex Gaussian readout noise with common, unknown variance across pairs. Then \(D_i\sim{\cal CN}(z,v)\), where \(v=V/(2\alpha^2)\) if each raw heterodyne result has variance \(V=\mathbb E|Y-\mathbb EY|^2\). An amplifier's idler or a warm passive bath changes this variance. The local oscillator, incident flux and receiver calibration are part of this ordinary measurement. [Quantum noise of linear amplifiers](https://doi.org/10.1103/PhysRevD.26.1817)

For \(M\ge2\) input pairs set \(S=\sum_i|D_i-\overline D|^2\). An exact \(1-\gamma\) confidence disk for \(z\) has center \(\overline D\) and radius

\[
R=\sqrt{\frac{S}{M}\big[\gamma^{-1/(M-1)}-1\big]}.
\]

Indeed \(M|\overline D-z|^2/v\) is unit exponential, independent of \(S/v\sim\Gamma(M-1,1)\). Reject all passive gains when \(|\overline D|>1+R\). The false-positive probability is at most \(\gamma\) at every fixed temperature, even when the dispersion angle is unknown. Both radial gain and angular phase come with uncertainty from the same disk. The test requires input-independent noise, unchanged complex response during acquisition and a common phase reference within each pair.

For an illustrative intensity gain \(|z|^2=1.14\), 100 incident photons per pilot and true \(V=1.5\), **32 input pairs give at least 98.91% power at 5% false-positive probability**. The test does not need \(V\) as input. To reproduce the power bound, put \(d=|z|-1\) and bound the miss probability by \(\Pr(|\overline D-z|\ge d/2)+\Pr(R\ge d/2)\), using the two distributions above. Unbounded thermal variance would preclude a fixed uniform power guarantee. Coherent gain establishes stimulated response. Identifying its energy source as rotation still requires varying a calibrated rotor rate or measuring mechanical energy loss.

## A phase sign hidden from power

Consider two independent ports and vacuum incident on the interferometer.

* \(A\) resets a mode to a thermal state with calibrated mean \(N\) and populations \(p_n=N^n/(1+N)^{n+1}\). A physical implementation swaps in a thermal mode and discards the previous input. Ordinary additive background noise is a different device.
* \(B\) is a phase-insensitive Gaussian sample with amplitude gain \(\sqrt G e^{\pm i\phi}\), \(G>1\), and an inaccessible thermal idler. If its occupation is \(n_E\), the output mean number on vacuum is \(b=(G-1)(1+n_E)\). The comparison concerns two equally likely phase signs at shared gain and temperature.

Conjugate responses arise, for example, at opposite detunings of the stable model \(z(\Delta)=1+a/(\gamma_0-i\Delta)\). The idler coefficient \(\sqrt{2\gamma_0a+a^2}/(\gamma_0-i\Delta)\) gives the required bosonic commutator. The numerical pair below has \(|\Delta|/\gamma_0=17.406\) and \(a/\gamma_0=0.2145\). This is an illustrative dispersive line, independent of the laboratory devices discussed below.

Let \(H=1+b\). A thermal Gaussian amplifier with gain \(G\) equals a pure attenuator of transmissivity \(G/H\), followed by a quantum-limited amplifier of gain \(H\), and the output phase. This yields

\[
\langle n|B_\pm(|n\rangle\langle0|)|0\rangle
=\frac{1}{H}\left(\frac{\sqrt G}{H}\right)^n e^{\pm in\phi}.
\]

Use Kraus operators \(\sqrt{p_n}|n\rangle\langle m|\) for \(A\). At vacuum input, the cross term between \(B\circ A\) and \(A\circ B\) contains only \(m=0\). Phase covariance makes it diagonal in output number. Its \(n\)-th entry is \(p_n\) times the matrix element above, with a factor \(1/2\) from the balanced order control. The order-diagonal terms agree for the two signs. The exact one-packet trace distance is therefore

\[
D_{\rm sw}=\frac{1}{H}\sum_{n\ge0}p_n
\left(\frac{\sqrt G}{H}\right)^n|\sin(n\phi)|.
\]

Measure the output number and the \(Y\) quadrature of the order control. Reverse the quadrature decision when \(\sin(n\phi)<0\). This realises the displayed distance without knowing the idler temperature. It requires a common analyzer phase. Power measurements of the target alone have identical distributions for both signs. Access to the idler or its pump reference changes the experiment and can provide independent phase information.

## What an ordinary interferometer can recover

First allow passive linear optical networks with auxiliary vacua, a fresh independent packet at each use, and arbitrary final measurements. When \(B\) is first it sees vacuum and emits a sign-independent state. When \(A\) is first, grant its output number \(n\) and remove the sample's added noise to upper-bound performance. A passive optical network puts all \(n\) photons into the same superposition of signal and bypass paths. If one photon has signal probability \(p\), the modulus of the overlap of the two possible \(n\)-photon states is \(|1-p+p e^{2i\phi}|^n\ge|\cos\phi|^n\). Destructive precursor counting can condition the remaining photon number but keeps the surviving photons in one occupied mode. For each packet the root fidelity is at least

\[
f=\sum_n p_n|\cos\phi|^n=[1+N(1-|\cos\phi|)]^{-1}.
\]

For \(K\) independently prepared packets, the trace distance is at most \(\sqrt{1-f^{2K}}\), including collective final measurements. This benchmark excludes coherent recycling of sample photons between packets, imported nonclassical light and number-controlled routing. A phase-calibrated coherent pilot with matched mean illumination is another ordinary shot-noise-limited phase probe. The two-input test above allows such bright pilots and addresses a different hypothesis.

For \(N=64,\ G=1+0.1/64,\ \phi=\pi/256\) and an unknown \(0\le n_E\le1\), \(D_{\rm sw}\) decreases from 0.4676 to 0.4097. Majority voting on **15 switched packets** has worst-case error **4.566%**, while the fidelity bound requires **173 passive packets** for 95% success. In either switch path the sample is encountered once, with mean input energy \(N/2\) averaged over the two paths. The preregistered sign is about \(\pm0.703^\circ\). The gain calibration example above uses a separately stated, larger gain.

More generally take \(\phi=\pi/(4N)\) and \(G=1+0.1/N\). For bounded \(n_E\), \(n/N\) under \(p_n\) converges to a unit exponential and \((\sqrt G/H)^n\) approaches \(\exp[-0.1(n_E+1/2)n/N]\). The switched distance stays bounded away from zero. Since \(1-f=O(1/N)\), the passive comparison requires \(\Omega(N)\) fresh packets. Large unbounded sample noise suppresses the switched signal as well, with \(D_{\rm sw}\le1/H\).

**A nonlinear ordinary router reproduces the switch exactly.** Use \(A\) first on a spare vacuum to produce \(\sigma_{\rm th}\) in wire \(T\), keeping the logical input in wire \(X\). Apply \(B\) once in wire \(T\). In one control branch, swap \(X,T\) before and after \(B\). Output \(T\) and discard \(X\). Without the swaps the output is \(B(\sigma_{\rm th})\) and the discarded wire holds the original logical input. With the swaps the output is \(\sigma_{\rm th}\) and the discarded wire holds \(B\)'s output on the logical input. The environment states in the two branches agree with a swap dilation of the original replacer. Hence this equality preserves the off-diagonal terms, any external reference, and even arbitrary independent noisy \(B\). Routing a complete thermal mode with one control acts collectively on every photon. A beam splitter in a bright beam implements a different operation.

## Relation to laboratory superradiance

Braidotti et al. measured **both amplitude and phase** of a driven circuit containing a rotating conductor, fitting the complex transfer function to obtain the rotor-induced resistance and inductance. The circuit resonances ranged from 107 to 335 Hz. A later experiment by Cromb et al. studied net amplification and instability. Its public data include three coil voltage phases, drive frequency and rotor speed. Circuit voltage gain can exceed one through passive impedance transformation, so testing energy gain requires a power-normalized mode or the full calibrated circuit model. These are experiments with classically populated waves. At 1,181 Hz a 300 K equilibrium mode has about \(5.3\times10^9\) quanta, far outside the low added-noise example without separate engineering of the effective idler. [Rotating-conductor complex response](https://doi.org/10.1038/s41467-024-49689-w) · [Instability experiment](https://doi.org/10.1126/sciadv.adz4595) · [Circuit response data](https://doi.org/10.5258/SOTON/D3676)

In a photon-fluid vortex experiment, off-axis holography recorded fields produced by seeded four-wave mixing. The reported reflection analysis uses the difference of signal and idler intensities. The public mean signal, idler and pump maps average multiple exposures and store real amplitudes. A trial-resolved, pump-referenced covariance measurement would require additional data. These analogues establish a reason to study phase and noise separately. They have yet to supply the thermal reset, low-noise scattering port and coherent whole-mode order control together. [Photon-fluid experiment](https://doi.org/10.1103/PhysRevLett.128.013901) · [Optical data archive](https://researchdata.gla.ac.uk/1224/)

[Finite confidence, thermal-idler and discrimination checks](check_superradiant_dispersive_phase.py)
