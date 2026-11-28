# Testing hidden thermal populations with two identical random rotations

Two uses of the **same** random spin-rotation channel can separate a Gibbs state from a stationary, non-inverted state with exactly the same energy histogram. Under the specified rotational symmetry, every chronological protocol has identical statistics on the two preparations, even with unlimited fresh pulses and an external quantum memory. A switch reaches **90% equal-prior success with 1,454 independently prepared specimens**, using two pulses each. Recording energy alongside the order result also tests a finite-frequency detailed-balance ratio. [Reproduce the calculations](check_identical_rotors_thermal.py)

## Specimen and access

The private specimen contains one spin \(1\) and a static bit \(u\), equally likely to be zero or one. Its free Hamiltonian is \(H=\hbar\omega S_z\otimes I_u\). Both candidate states are diagonal in energy, ordered as \(m=-1,0,+1\). Set \(\beta\hbar\omega=\log2\). In the Gibbs preparation the populations in **each** class are \((4,2,1)/7\). In the alternative take

\[
p_{\cdot|1}=(4/7-d,\ 2/7+d,\ 1/7),\qquad
p_{\cdot|0}=(4/7+d,\ 2/7-d,\ 1/7).
\]

At \(d=0.1\) neither class has an inverted population. The marginal spin state, average energy and label distribution match exactly. Stationarity concerns evolution under \(H\); the interrogation pulses supply work.

Each named contact draws an independent azimuth \(\phi\) conditional on \(u\). Use uniform angles \(2\pi k/4\) for class 0 and \(2\pi k/8\) for class 1. Write \(\mu_{r,u}=E[e^{ir\phi}\mid u]\). Both have \(\mu_1=\mu_2=0\), while \(\mu_{4,0}=1,\ \mu_{4,1}=0\). The switch uses \(R_\phi=\exp[-i\pi(S_x\cos\phi+S_y\sin\phi)]\). It reverses \(m\) and leaves \(|0\rangle\) invariant up to a sign. Spin-1 \(\pi\) rotations are identical at \(\phi\) and \(\phi+\pi\), so the same pulses are obtained from four labels \(k=0,\ldots,3\) with \(\phi_{0,k}=\pi k/2,\ \phi_{1,k}=\pi k/4\). The full-circle version also protects the comparison when the pulse area is programmable.

The bit and spin belong to the specimen throughout. The two sources of microscopic randomness are fresh, identical, and independent conditional on it. A named contact retains *its own* random realization on the two order paths, as in the standard quantum switch of two channels. A device that draws separately according to arrival time implements a different interferometer. Known free delays between the pulses may be equal and nonzero.

## Why repeated ordinary measurements remain blind

The receiver may perform arbitrary operations on its external memories. It may read or classically reset the spin energy and apply energy-diagonal controls. During a named pulse, it can use any common calibrated spin–meter instrument whose unknown azimuth enters only through

\[
K_{\phi r}= (e^{-i\phi S_z}\otimes I)K_{0r}(e^{i\phi S_z}\otimes I).
\]

The prototype and its readouts can depend on previous observations. This includes measurement of the pulse eigenvalues, partial rotations, coherently controlled pulse areas, and phase-sensitive interferometry of that rotated contact. Random angle registers, a laboratory transverse operation on the sealed spin, joint access to both pulse sources in a single interaction, and a second read of an earlier microscopic angle are additional resources.

For any energy-diagonal input \(\sum_s|s\rangle\langle s|\otimes M_s\), an output block \(m,n\) of any instrument outcome equals

\[
\mu_{n-m,u}\sum_{s,r}(K_{0r})_{ms}M_s(K_{0r})_{ns}^\dagger .
\]

All accessible off-diagonal blocks vanish because \(0<|n-m|\le2\). The remaining diagonal map is independent of \(u\). This holds separately for each observed outcome and for operator-valued \(M_s\), so it iterates through adaptive visits, interleaved independent specimens and coherent external memory. Summing over \(u\) leaves precisely the common initial energy histogram. **A third, tenth or later fresh pulse cannot restore the missing signal.** With only binary spectral controls \(I\otimes M+R_\phi\otimes N\), the argument needs just \(\mu_2=0\), since a pulse can only exchange the two outer energy levels.

## What the switch and the energy meter observe

Write the two order histories as \(R_bR_a\) and \(R_aR_b\). On energy \(m\), their overlap, averaged over their two private azimuths, is \(|\mu_{4m,u}|^2\). Both histories spend the same intervening free delay at energy \(-m\), so its phase cancels. The center always gives a bright order result. On either outer energy the class-0 result is bright with certainty and the class-1 result is dark with probability \(1/2\). The averaged real order coherence and dark probability are therefore

\[
L=\frac{1+p_{0|1}}{2},\qquad p_{\rm dark}=\frac{1-p_{0|1}}4.
\]

The ideal dark rates are \(5/28\) for Gibbs and \(43/280\) for the alternative. A binomial likelihood-ratio test reaches 90.00% equal-prior success at 1,454 specimens and 95.00% at 2,395. These are fixed sample counts with ideal detection; absorbed dose and cycle time need a platform.

The dark Kraus branch \((R_bR_a-R_aR_b)/2\) preserves the spin energy and vanishes on the center. With an energy readout its joint probabilities are \(P({\rm dark},m)=p_{m|1}/4\) for \(m=\pm1\). In the convention \(S_O(\nu)=\int e^{i\nu t}\langle O(t)O(0)\rangle dt\), the negative-to-positive line ratio at \(2\omega\) is thus **\(1/4\) for the Gibbs preparation and \(10/33\) for the alternative**. Equivalently, after a dark result record the initial energy, apply one additional fresh \(\pi\) pulse, and record the new energy. This pulse certainly interchanges the outer levels. The observed downward/upward transition-count ratio equals that of an equally weighted Hermitian outer-level flip restricted to class 1. The third pulse follows the switched filter. It cannot substitute for the filter in a chronological sequence. [Spectral detailed-balance convention](https://doi.org/10.1088/1367-2630/14/12/123016)

For the underlying rotation algebra, let \(R_k\) be the block-diagonal operator for microscopic label \(k\) in the four-label description. Then \(P=[I-(R_0R_1)^2]/2\) projects onto the class-1 outer levels and \(PR_0\) has just the two indicated transition lines. This identifies the mathematical observable. The measured joint dark and energy statistics above require no access to individual \(k\). The dark rate by itself distinguishes the two calibrated hypotheses; the energy ratio cancels an unknown class prior and an energy-independent heralding efficiency. An isolated pair of spectral lines constrains that transition, not every equilibrium correlation.

## Jitter, broken symmetry and ordinary counterexperiments

* **Independent angular jitter preserves exact chronological blindness.** Adding the same independent angle-noise law to each draw multiplies Fourier moments. Wrapped Gaussian jitter with rms \(\sigma\) radians keeps both lower harmonics zero and multiplies the difference of the two switched dark probabilities by \(e^{-16\sigma^2}\). At \(10^\circ\) this retains 61.42% of the ideal contrast. A dark count can then occur in class 0, so the ideal class-selection interpretation requires recalibration.
* **Small residual harmonics have a finite test bound.** If \(\epsilon_u=\max(|\mu_{1,u}|,|\mu_{2,u}|)\), each ordinary specimen has at most \(L\) fresh contacts, and the other spin operations commute with energy pinching, the total variation between ordinary outputs for \(n\) specimens obeys
\[
{\rm TV}_{\rm ord}\le \min\{1,\ 2n|d|\tbinom L2(\epsilon_0^2+\epsilon_1^2)\}.
\]
At \(d=.1,\epsilon_u\le.005,\ n=2395,\ L=4\), this gives ordinary equal-prior success at most 57.19%, even allowing twice the switched pulse count. For the 95% switch benchmark the calibrated fourth moments must still give the stated dark probabilities. For example, perturb the probabilities on each cyclic set by a relative factor \(1+2\epsilon\cos\phi\); this changes the first moment and keeps the fourth moments intact.
* **Held microscopic settings change the result.** With one phase \(a\) replayable, a chronological controlled \(R_a\), unconditional \(R_b\), then controlled \(R_a\) realizes the two branches \(R_b\) and \(R_aR_bR_a\). Their real overlap is the switched real overlap. Drawing a fresh angle at the third pulse destroys this identification.
* **A coherent, laboratory-controlled energy inversion exactly simulates the switch.** At zero delay \(W=R_bR_a\) is a rotation about \(z\), and \(R_aR_b=W^\dagger\). A known spin \(\pi\) rotation \(P\) about \(x\) interchanges the energy levels, giving \(P^\dagger W P=W^\dagger\). Apply \(P\) before the ordinary pair and \(P^\dagger\) afterward only on one control branch. This reproduces both switched amplitudes on every microscopic realization and arbitrary input. For a common intervening free propagator \(E=e^{-i\omega\tau S_z}\), the physical forward product is \(E^\dagger W\). On the conjugated branch a known conditional \(E^{-2}\) restores \(E^\dagger W^\dagger\). Although the spin marginal can stay energy-diagonal, a coherent controlled \(P\) places coherence between different spin energies in the *joint spin–meter state*. A classical permutation of measured energy labels does not do that.
* **Access to a laboratory transverse spin direction is an ordinary alternative.** Record initial energy, reprepare \((|+\!1\rangle+|-\!1\rangle)/\sqrt2\), apply just one pulse, and measure return to that superposition. The orthogonal outcome has probabilities 0 and \(1/2\) in classes 0 and 1. Its correlation with the original energy yields total variation \(|d|/2\), twice the bare switched order-bit separation \(|d|/4\). These are spin preparation and readout in a known double-quantum phase basis. An ancillary reference confined outside the specimen cannot prepare that state on its own.
* **A four-angle device that keeps a directed axis has a fractional-pulse loophole.** If class 1 uses only \(0,\pi/4,\pi/2,3\pi/4\) even when the Larmor angle changes, \(|\mu_{1,1}|^2=(2+\sqrt2)/8\). A chronological Hadamard test of two independent \(\exp(-i\alpha S_\phi)\) pulses has a visibility change \(-d(2+\sqrt2)\sin^2\alpha/32\). Full-circle polarity randomization closes this ordinary route while leaving both physical \(\pi\) pulses unchanged.

For the residual-harmonic bound, compare each angle law with the same law additionally shifted by a uniformly random multiple of \(\pi/2\). The shifted channel and its adjoint preserve the energy-diagonal operators. On a positive diagonal input of unit trace the channel difference is purely off-diagonal with trace norm at most \(2\epsilon_u\): off-diagonal block norms are bounded by \(\epsilon_u\sqrt{p_mp_n}\), where \(p_m\) are the output block traces. On a diagonal observable of operator norm one the adjoint difference has norm at most \(2\epsilon_u\), by the block row-sum bound. Telescope forward from the diagonal input. For each first differing slot its off-diagonal output pairs to zero with any observable evolved backward through only shifted channels; a second differing slot is needed. Telescoping the remaining slots backward bounds the trace norm by \(4\binom L2\epsilon_u^2\). Applying this to the four signed class/energy terms of the two preparations and telescoping over specimens yields the displayed result. This finite bound applies to energy-QND measurements, classical energy resets, and coherent external memory. A coherent transfer of a spin energy superposition to an outside meter is additional transverse readout.

The construction is a private stochastic spin instrument. A persistent material class, two independent azimuth sources, a switched path that retains each source's realization, and a calibrated energy meter are physical requirements. No natural material implementing all four has been verified here. The earlier distinct-port equilibrium example allows a conventional third visit to recover the switched observable; the fresh azimuth in this identical-port model is the difference that prevents that replay. [Earlier thermal comparison](../supporting/response/four-sector-kms.md)
