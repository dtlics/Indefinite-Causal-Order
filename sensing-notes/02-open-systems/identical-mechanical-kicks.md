# Reading signed rotation with two identical, randomly directed kicks

An oscillator receives two momentum kicks. Each source independently chooses a direction uniformly in the plane, and neither direction is read. A definite sequence of these kicks on the ground state gives exactly the same output at every rotation rate under the controls specified below. The switch's order bit alone also loses the sign. **Measuring the order bit together with the oscillator's clockwise and counterclockwise phonons reveals it.** Seven independent packets distinguish the specified opposite rotations with **95.19% success**, including packets with uninformative outcomes. A one-phonon measurement also gives continuous sensitivity to small signed rates around zero.

## A shared oscillator as the target of two identical channels

Use \(H=H_{\rm iso}-\Omega L_z\), with two degenerate oscillator modes of frequency \(\omega>|\Omega|\). In the laboratory Cartesian modes a kick is the displacement \(D(i\eta u)\), where \(u\) is a real unit vector, \(\eta=k x_{\rm zpf}\) and \(x_{\rm zpf}=\sqrt{\hbar/(2m\omega)}\). A new packet starts with both modes in vacuum. The first named kick source has a private direction \(u\), the second has an independent \(v\). Each is used once and has the *same* direction on the two alternative arrival-time paths of that use. A single generator that redraws by laboratory time could supply the same early and late kicks on both paths, in which case the proposed contrast would disappear.

Write \(F=e^{-iH\tau/\hbar}\). The two paths on the oscillator are \(D(i\eta v)F D(i\eta u)\) and \(D(i\eta u)F D(i\eta v)\), with readout immediately after the last kick. To realize these paths as a switch of two independent copies of one full-target CPTP channel, use the random unitary \(K_u=D(i\eta u)F\), with the dwell at the entrance of each box. Then \(K_vK_u=D(i\eta v)F D(i\eta u)F\). The first dwell contributes the same vacuum phase on both paths, so the full joint output agrees for every final measurement, including for inversion-symmetric direction distributions. Two literal boxes take two full dwell intervals; the physical kick pair needs one interval between impulses. The oscillator is the *same input/output target* of both copies. If each contact instead kicks its own fresh vacuum and traces that oscillator out, the carrier's kick-versus-bypass coherence is multiplied by \(\langle 0|D(i\eta u)|0\rangle=e^{-\eta^2/2}\), independent of \(\Omega\). A switch of two copies of that reduced channel has no sign information. [Delayed mechanical response and laboratory controls](../03-models/dynamical-mechanical-susceptibility.md)

## Why a chronological sequence can be blind

The early random kick maps the vacuum to a rotation-invariant mixture. More generally, suppose early kick or bypass and its scalar strength can be controlled coherently by an arbitrary ancilla, with all direction labels hidden. Averaging over \(u\) leaves the joint state invariant under **rotation of the mechanics alone**, with the ancilla fixed. This follows by changing variables \(u\mapsto Ru\) in each ancilla block. The gyroscopic part of the dwell is exactly such a rotation; the isotropic harmonic evolution commutes with it. The joint state immediately before the late contact is therefore independent of \(\Omega\). The independent late kick cannot restore dependence. This proves equality of the full outputs even if the final measurement resolves both modes perfectly.

Intermediate instruments that are covariant under these same mechanics-only rotations, with outcomes that do not record a laboratory direction and with all stored registers transforming trivially, preserve this argument. It applies outcome by outcome, including adaptive classical decisions. A directional record from the first source, an anisotropic motional drive or a stored pair of transverse mechanical modes can all invalidate it. A rotation-invariant *marginal* of a target entangled with such a reference is insufficient. The comparison assumes a fixed timing order and a continuously evolving oscillator, including on a carrier bypass. A time-bin superposition of when a single kick occurs introduces an additional control described below.

## The bounded signed readout

Take \(\omega\tau=\pi/2\bmod 2\pi\), put \(\theta=-\Omega\tau\), and let \(R_\theta\) be planar rotation. From vacuum the two output coherent amplitudes are

\[
 \alpha=\eta R_\theta u+i\eta v,\qquad
 \beta=\eta R_\theta v+i\eta u,\qquad
 q=\|\alpha\|^2=\|\beta\|^2=2\eta^2 .
\]

The Weyl product contributes relative phase \(q\sin\theta\sin\delta\), where \(\delta\) is the oriented angle from \(u\) to \(v\). The coherent-state overlap is \(e^{-q+q\cos\delta}\). Swapping the iid directions conjugates the cross term, and reflection reverses \(\theta\). The order-only coherence is real and even; explicitly it is \(e^{-q}I_0(q\cos\theta)\), where \(I_0\) is a modified Bessel function.

Read the order in \(X\). When the total phonon number is one, measure which circular mode it occupies, with helicity \(h=\pm1\) defined by \(L_z/\hbar\). One may discard all other counts. For circular amplitudes \(\alpha_\pm=(\alpha_x\mp i\alpha_y)/\sqrt2\), the difference of the two one-phonon projectors has matrix element

\[
 -i e^{-q}(\bar\beta_x\alpha_y-\bar\beta_y\alpha_x)
 =-q e^{-q}\sin\theta .
\]

Averaging the remaining Weyl phase over \(\delta\) gives the directly measurable law

\[
 \Pr(N=1)=q e^{-q},\qquad
 \mathbb E[Xh\mid N=1]=-\sin\theta\,J_0(q\sin\theta).
\]

Here \(J_0(x)=\int_0^{2\pi}\cos(x\sin\delta)\,d\delta/(2\pi)\). At \(\Omega=0\) the Fisher information of the flag and the accepted sign is \(q e^{-q}\tau^2\) per launched packet. It reaches \(\tau^2/e\) at \(q=1\). The linear response of this signed statistic complements the even order-only fringe.

**Counting every launch.** To compare \(\theta=\pm\pi/2\), for example choose \(\omega\tau=5\pi/2\) and \(|\Omega|=\omega/5\). At these angles the two branch amplitudes differ by a sign on exactly one circular mode. Which mode changes sign is determined by \(\theta\). Read both circular parities \(P_\pm=(-1)^{N_\pm}\) and \(X\). When \(P_+\ne P_-\), return \(X P_+\) with the calibrated sign convention. The odd-total probability is \(w=(1-e^{-2q})/2\), since total occupation is Poisson with mean \(q\) for every direction pair. On each odd sector the known mode parity cancels the sign from interchanging the branch states. The remaining sign has bias \(+J_0(q)\) or \(-J_0(q)\) after averaging the Weyl phase. The parity-only data therefore reduce to independent erased, biased bits.

| Readout | Mean quanta \(q\) | Usable fraction | Launches | Equal-prior success |
|---|---:|---:|---:|---:|
| Exactly one phonon and its helicity | 0.500 | 30.33% | 8 | 95.6105% |
| Opposite circular parities | 0.500 | 31.61% | 8 | 96.0627% |
| Opposite circular parities | 0.636 | 35.99% | 7 | 95.1936% |

Each row uses a majority of the usable signs, with fair ties. These are achievable receiver performances. A finite lower bound at \(q=0.636\) is **six** packets for 95% success in this fixed vacuum, balanced-control experiment. To see it, change \(u\mapsto-u\) when reversing \(\theta\). This preserves one branch amplitude and the relative Weyl phase, and negates both circular modes on the other branch. The two joint outputs coincide on the even-total block. Simultaneous sign reversal of \(u,v\) removes all coherence between even and odd blocks. Consequently \(N\) fresh packets have a common substate of weight \((1-w)^N\), giving equal-prior error at least \((1-w)^N/2\).

**Angular spread.** For directions satisfying only inversion symmetry \(u\sim -u\), equality of all chronological outputs holds at the end of the uninterrupted inter-kick dwell for \(\theta=\pm\pi/2\), with readout immediately after the second kick. The two complete rotations then differ by \(\pi\). Moving half a dwell past the last kick preserves circular-number statistics but can rotate an anisotropic displacement distribution onto distinguishable axes in a final quadrature measurement. Instruments covariant under all spatial rotations may be moved through the inter-kick dwell. An anisotropic measurement halfway through it can distinguish the partial rotations even when it respects inversion symmetry. For any iid direction law \(\nu\) with fixed kick magnitude, the accepted bias magnitude in this parameter range is

\[
 \mathbb E\cos(q\sin\delta)=J_0(q)+2\sum_{r\ge1}J_{2r}(q)
            \left|\mathbb E_\nu e^{2ir\arg u}\right|^2.
\]

This is the cosine Fourier series averaged over the difference of independent draws. For \(0\le q\le1\), the alternating power series for every \(J_{2r}(q)\) has nonincreasing term magnitudes and a positive first term when \(q>0\). The uniform law therefore gives the smallest accepted bias. The seven-packet guarantee continues to hold for any inversion-symmetric angular spread in this binary test. Opposite kicks along a single axis give unit bias. Local sensing around \(\Omega=0\) uses the full rotational invariance in the earlier chronological bound.

## Ordinary controls that change the comparison

* **Coherent timing of one kick.** With a stable early–late phase reference, let the data bit select when a single named kick acts. Its early and late amplitudes are \(\eta R_\theta u\) and \(i\eta u\). At \(\theta=\pm\pi/2\) they differ by parity of exactly one circular mode, with no two-kick Weyl phase. Each odd-total record gives the correct sign with certainty, with probability \((1-e^{-q})/2\). The mean number of occupied kicks to obtain a sign is \(2/(1-e^{-q})\). This conventional protocol also applies the corresponding phase to an arbitrary data qubit after correction of the measured parity. An unknown scalar phase between clock slots spoils this single-kick interference; two crossed kicks each occupy both slots. [Axial two-kick phase gate and its resource comparison](../05-oracles/identical-kick-phase-gate.md)
* **A persistent direction or intervening motional memory.** If the same direction can be replayed, the ordinary final amplitude is \(\eta R_\theta u+i\eta u\). At the two test angles it occupies only one circular mode. Any nonvacuum event identifies the sign exactly, with probability \(1-e^{-q}\). Alternatively, a transverse mode memory can store part of the first impulse for later comparison. It retains a physical direction even when its own marginal is isotropic. A known initial spatial superposition such as \((|{\rm vac}\rangle+|1_+\rangle)/\sqrt2\) distinguishes the two rotations with perfect Ramsey contrast if the impulses may be bypassed and the known harmonic phase is corrected.
* **Two site-local carriers.** Correlating their early and late time bins can reproduce the two mechanical words exactly, using two carriers and the same two occupied kicks. [Time-bin receiver and reference requirements](../supporting/response/twist-time-bins.md)

Trapped-ion work demonstrates coherent motional displacement, controlled mode mixing, and motional parity measurements. The proposed combination additionally needs a gyroscopic two-mode dwell, private and replay-coherent direction settings for the two paths, low motional occupation, and a phase-calibrated circular-mode analyzer. The finite numbers assume ideal ground-state preparation, pulses, number or parity readout, and interference. [Large coherent displacements](https://www.nature.com/articles/ncomms11243) · [Programmable phonon networks](https://www.nature.com/articles/s41567-023-01952-5) · [Two-mode phonon parity experiment](https://doi.org/10.1103/wsqr-j9f4) · [Replay the phase, comparator and packet calculations](check_identical_mechanical_kicks.py)
