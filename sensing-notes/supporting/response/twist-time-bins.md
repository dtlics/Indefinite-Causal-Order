# Two local probes recover the switched torsional fringe

A mobile spin can measure a correlation among four angular settings by interfering two routes. **Two entangled probes, one permanently assigned to each site, reproduce the same output on every angular trajectory.** Each alternative makes one contact at each site and one contact in each clock window. In the lossless experiment the saving from the mobile switch is one probe carrier per trial. The two-probe receiver uses local interferometers and classical comparison of their results. [Dynamic twist-memory experiment and its one-carrier lower bound](../../02-open-systems/dynamic-twist-memory.md)

## Match both spacetime histories

Let \(E,L\) be the early and late windows, labeled \(t=0,1\). An equatorial spin-\(j\) inversion at site \(s\) acts on the two stretched states as

\[
 |m\rangle\longmapsto e^{i\psi_{st}}e^{2im\phi_{st}}|-m\rangle,\qquad m=\pm j.
\]

The scalar \(\psi_{st}\) includes the common rotation phase. With input \(+j\), a mobile spin on route \(A0,B1\) acquires phase \(u=2j(\phi_{A0}-\phi_{B1})+\psi_{A0}+\psi_{B1}\). On route \(B0,A1\) it acquires \(v=2j(\phi_{B0}-\phi_{A1})+\psi_{B0}+\psi_{A1}\). The observable is \(z=\mathbb E e^{i(u-v)}\). When the scalar difference vanishes, \(u-v=2j(\delta_0+\delta_1)\) with \(\delta_t=\phi_{At}-\phi_{Bt}\). An optical emulator for integer \(j\) can use orbital angular momentum modes \(e^{\pm ij\varphi}\). An image inversion about azimuth \(\phi\) sends \(\varphi\) to \(2\phi-\varphi\), giving the stated spin rule. Transferring the orientation of a real defect to such a mode requires a separate sensor coupling. [Single-photon image inversion with Dove prisms](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.88.257901)

Send one probe to each site in the state

\[
 \frac{|E,+j\rangle_A|L,-j\rangle_B+|L,-j\rangle_A|E,+j\rangle_B}{\sqrt2}.
\]

The first term experiences exactly the local contacts in \(u\), and the second those in \(v\). Each probe stays at its own site. The events can occupy opposite temporal orders without either probe interacting with the other site's output. Locally decode \(|E,-j\rangle\) and \(|L,+j\rangle\) into distinct rails of the same outgoing time and spin. The two rails remain orthogonal until a balanced beam splitter. A synchronized optical switch and delay or coherent memory can perform this decoding. Detection of the original arrival times would reveal the alternative. An alternative source sending both probes early or both late also gives the angular sum if the late pair reverses the input spins. That source adds the two local early–late scalar differences. The anticorrelated source takes their difference, exactly as the mobile switch does, and cancels a common scalar clock drift. [Pulsed time-bin photon-pair source](https://arxiv.org/abs/quant-ph/9809034) · [Active two-station time-bin analysis without temporal postselection](https://arxiv.org/abs/1804.10150)

Use a local equatorial measurement \(X_\theta=e^{i\theta}|L\rangle\langle E|+e^{-i\theta}|E\rangle\langle L|\). With the indicated convention the product of the local outcomes has mean \(\Re[z e^{i(\theta_A-\theta_B)}]\). Two choices of their phase difference recover both quadratures. A common analyzer phase drops out. The relative phase of the source and analyzers, wavepacket overlap and spin rotations still require calibration. The same encoding accepts arbitrary amplitudes on the two histories, so a logical qubit encoded in their span experiences the full switched phase channel, including when entangled with a reference. Local parity suffices for sensing. Returning that qubit to a single output port would also require a coherent decoder.

## A shared quantum sample and two separable probes

The two-probe comparison also holds through sample backaction when every occupied contact has the coherent action \(|m\rangle|e\rangle\mapsto|-m\rangle U_{st,m}|e\rangle\) on a common environment and an unoccupied input is dark. Include all recoil and timing records in that environment, and let \(F\) be its free evolution between windows. For either architecture the two branch operators are

\[
 W_0=U_{B1,-j} F U_{A0,+j},\qquad W_1=U_{A1,-j} F U_{B0,+j}.
\]

The exact coherence is \(\mathrm{tr}(W_0\rho W_1^\dagger)\) for any initial sample state \(\rho\). The operators may fail to commute. Any environmental timing record suppresses precisely the same coherence in both preparations when the local couplings match. This equality uses a deterministic flip of each populated spin extremum. A contact that leaves the early spin in an unknown superposition can transmit quantum information to the second contact on the mobile route.

Two separable probes can instead each start in \((|E,+j\rangle+|L,-j\rangle)/\sqrt2\). Project the output onto the two histories containing one early and one late probe without distinguishing which station was early. This succeeds with probability \(1/2\) and yields the same state as the entangled preparation. A joint measurement in the two superpositions of these histories performs the projection and phase readout together. With only local analyzers, uniformly randomize a common offset in \(\theta_A,\theta_B\) and retain their difference. Averaging kills the both-early/both-late coherence while preserving the anticorrelated one. The parity mean is then \(\Re[z e^{i(\theta_A-\theta_B)}]/2\). At a local working point where this ideal quadrature is zero with slope \(g\), the Fisher information per launched pair is \(g^2\) for the Bell source, \(g^2/2\) for the separable source with joint receiver and \(g^2/4\) for the specified local measurement. These separable-source protocols also launch trials with two probes in the same window. A hard one-contact-per-window limit requires preparation of the anticorrelated sector before incidence.

For the companion model's four independent packets, common Poisson reorientation gives no odd-parity events and independent reorientation gives an odd event with probability \(3/8\). The Bell pair realizes the full **92.3706%** equal-prior success. For the separable source and heralded joint readout, a detectable odd event occurs under independence with probability \(3/16\) per packet. This gives success \(1-\tfrac12(13/16)^4=78.2097\%\). For the randomized local readout the probabilities of a positive parity result are \(3/4\) and \(9/16\), giving **66.3353%** with a maximum-likelihood decision after four trials. Each receiver here uses eight incident probes and eight occupied sample contacts in the lossless experiment. The mobile receiver uses four incident probes for the same eight contacts. [Definition of the correlated flip process](../../02-open-systems/dynamic-twist-memory.md)

## Loss, dose and one-carrier alternatives

For known, trajectory-independent branch survival probabilities \(s_0=\eta_{A0}\eta_{B1}\) and \(s_1=\eta_{B0}\eta_{A1}\), the probability of both sample contacts transmitting is \((s_0+s_1)/2\). The parity signal per launch is \(\sqrt{s_0s_1}\,\Re[z e^{i(\theta_A-\theta_B)}]\) before detector loss. Conditional visibility is reduced by \(2\sqrt{s_0s_1}/(s_0+s_1)\). These expressions apply to the surviving interference and assume that all other mode overlaps are one.

For illustration, let each contact transmit with probability \(\eta=0.9\), each detector click with efficiency \(d=0.8\), and measure only the surviving phase fringe. With the order carried by the same photon, the mobile receiver gives \(\eta^2 d g^2=0.648g^2\) per launch at the zero crossing. The two local receivers need two clicks and give \(\eta^2d^2g^2=0.5184g^2\). The mobile spin reaches the second contact only after surviving the first, so its mean number of sample incidences is \(1+\eta=1.9\). Two prelaunched probes give two incidences. Information per incidence is therefore \(0.3411g^2\) and \(0.2592g^2\), respectively. These are illustrative efficiencies. Actual throughput also depends on source brightness, analyzer losses, inter-site flight and whether any loss records carry additional information.

The single-carrier constraint has two physical boundaries. If a spin can traverse \(A\) then \(B\) within either frozen window, interfering early \(+j\) and late \(-j\) inputs yields the same angular sum once the scalar phases are calibrated. If the flight time is \(d_t\) in each window and the unwrapped speed of \(B\) is at most \(\Omega_B\), the angular characteristic function changes by at most \(2j\Omega_B(d_0+d_1)\). If instead revisits are allowed, interfere routes \(A0,A1\) and \(B0,B1\) with a known common spin inversion between windows. This again gives the angular sum with two sample incidences per history, both on the same site. Site-dependent scalar phases can distinguish both alternative arrangements from the original switch.

[Numerical checks of trajectories, readouts, finite loss and a noncommuting common environment](check_twist_time_bins.py)
