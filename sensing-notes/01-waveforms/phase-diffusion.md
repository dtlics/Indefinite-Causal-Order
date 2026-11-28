# Measuring a drifting line center and distinguishing two broadening mechanisms

The quantity a phase-diffusing field retains between times separated by $t$ is its complex coherence $z(t)$. Its phase gives a frequency and its magnitude records the loss of phase memory. Two passive routers sharing an unknown optical side mode can transfer both to one photon. In the model below, **49 switched measurements distinguish two line centers in total interrogation time $24.5/D$**. Every ideal ordinary receiver needs at least **$106.01/D$** to reach the same 80% target, even if it optimizes every delay. Here $D$ is the rate of phase diffusion, and times are in seconds if $D$ is in inverse seconds. A second experiment distinguishes diffusion from frozen frequency disorder even though their coherences are identical at the calibration delay.

These are theoretical exposure-time comparisons for independently phase-masked, held samples. They concern a serial acquisition with one photon per encounter. A single accessible free-running clock gives the ordinary receiver an explicit competing experiment, described below.

## Field, sample access and time

A pair records two field phases in cells A and B, separated by a committed observation interval $t$. Its entrance phases are $x$ and $y$. Each cell acts on the hub and one private uniformly chosen side rail $j\in\{1,\ldots,d\}$ by $T_j(x)=S_{0j}\exp(ix|j\rangle\langle j|)$ and likewise for $y$. The cells have one forward opening each and hold the recorded values until they can be coherently visited in either order. Other pairs have fresh routes. A uniformly random offset shared by the two readings refreshes independently for **every** pair. Thus either endpoint phase by itself is uniform and independent of the phase increment, including conditional on completed measurements. An ensemble of independently initialized emitters can stand for this phase law. A switch of held records is a physical requirement: a probe cannot visit an earlier point on a freely running oscillator after visiting a later one. [Router and ordinary controls](../03-models/passive-router.md)

In the diffusion model the increment is Gaussian modulo $2\pi$, with mean $\omega t$ and variance $2Dt$. Hence $z(t)=\mathbb E[e^{i(y-x)}]=e^{-Dt+i\omega t}$. Select $t$ before the first route-sensitive operation of that acquisition. Disjoint time windows or fresh independent emitters give independent increments in this model. The sum of the selected delays is charged. Simultaneous measurement of many emitters is a different time resource. The costs of recording the two phases and transferring them to the router have yet to be measured. White frequency noise and its Lorentzian optical spectrum are established models; actual lasers can have additional noise components. [Laser line shape and frequency noise](https://doi.org/10.1103/PhysRevA.71.043809)

## An ordinary bound for any choice of delays

Give the ordinary receiver the private rail and the *entire phase of the second cell it will visit*, just after its first exposure. The second cell can now be implemented for free. Its phase has a parameter-independent uniform distribution under either choice of first port. Conditioned on the disclosed data, the only informative operation remaining in this stronger experiment is a phase on the hidden projector $P_j=|j\rangle\langle j|$ in the first exposure, averaged with coherence $z$ or $\bar z$ up to a known unit phase. The physical swap can be included in the output map.

For either direction write $P=P_j$, $Q=I-P$. A dilation of the phase channel uses environment vectors $|0\rangle$ on $Q$ and $z|0\rangle+\sqrt{1-|z|^2}e^{ih}|1\rangle$ on $P$. At a parameter point choose $h=0$ and $\dot h=-\mathrm{Im}(\bar z\dot z)/(1-|z|^2)$. The dilation $V$ then satisfies

$$
V^\dagger\dot V=0,\qquad
\dot V^\dagger\dot V=P\frac{|\dot z|^2}{1-|z|^2}.
$$

The first identity eliminates derivative cross terms when the output is connected to other adaptive stages. The receiver must submit its first photon before $j$ is disclosed, so the prior-averaged $P_j$ has norm $1/d$. The same calculation applies conditional on the classical history when delays or first ports are chosen using earlier outcomes. For frequency, $|\partial_\omega z|=t e^{-Dt}$. The output quantum Fisher information therefore obeys

$$
F_{\rm ord}(\omega)\le \frac4d\,\mathbb E\sum_i\frac{t_i^2}{e^{2Dt_i}-1}
\le \frac{2T}{dD},
$$

where $T$ bounds the sum of serial delays. The second inequality uses $e^{2Dt}-1\ge2Dt$ and includes arbitrarily short ordinary delays. A receiver that guesses the side mode can acquire the actual phase difference on a flagged hit with probability $1/d$. It attains the matching power of $d$ at fixed $D$. The same upper bound holds for single-parameter estimation of the diffusion rate because $|\partial_D z|=t e^{-Dt}$.

With two equally likely known center frequencies separated by $\Delta\omega$, success $1-\epsilon$ requires trace distance at least $1-2\epsilon$. Integrating the square root of the information bound over the frequency interval gives

$$
T_{\rm ord}\ge\frac{2dD}{(\Delta\omega)^2}\arcsin^2(1-2\epsilon).
$$

This binary bound assumes a uniform time cap along the parameter interval. It holds independently of the analysis phases chosen by the ordinary receiver.

## What the switched photon measures

Starting on the hub, both orders return the photon there. Their relative phase is $y-x$. The averaged control is an equatorial qubit with complex fringe $v z(t)$ for calibrated conditional visibility $v$. A flagged erasure of each full reading, independent of field and order, occurs with probability $1-\eta$. At the nominal center frequency, quadrature readout has information $\eta v^2 t^2e^{-2Dt}$. The delay $t=1/(2D)$ maximizes its information per unit exposure. Even compared to a lossless ordinary receiver with any delay, the local rate ratio is at least

$$
\frac{F_{\rm sw}/T}{\sup F_{\rm ord}/T}\ \ge\
\frac{d\,\eta v^2}{4e}.
$$

At $d=128,\eta=0.80,v=0.90$, this is **7.63**. The linewidth itself can be measured at fringe maximum. Its information per successful record is $t^2 v^2 e^{-2Dt}/(1-v^2e^{-2Dt})$. Estimating both linewidth and an uncalibrated visibility needs multiple delays. The frequency result uses a locally known quadrature or two announced alternatives. Larger frequency bands require coarse localization or several delays to resolve phase wrapping.

For a finite test, set $\Delta\omega=D$, choose $t=1/(2D)$, and center the quadrature between the two possible frequencies. Assign a fair random outcome to an erasure. Each reading votes correctly with probability $[1+\eta v e^{-1/2}\sin(1/4)]/2$. Majority on 61 readings gives **80.2279% success for either frequency**. Total exposure is $30.5/D$, compared to at least $106.00798/D$ for an ideal ordinary receiver targeting 80%. Keeping the erasure flags improves the decision. Vote using just the surviving outcomes and break ties fairly. Averaging the majority probability over the binomial number of surviving votes gives **80.1927% in 49 attempted measurements**, or **$24.5/D$**. Every elapsed interval is charged.

## Diffusion or frozen detuning?

Two common lines have the same central frequency and the same coherence $e^{-1}$ at time $t_0$. Brownian phase noise yields $a=e^{-s}$, while a Gaussian detuning held for the duration of one specimen yields $b=e^{-s^2}$, where $s=t/t_0$. The latter detuning is drawn afresh between specimens. In angular-frequency units this is Lorentzian versus Gaussian broadening with matched coherence time. At zero detuning of the reference, both coherences are real. At $s=1$ the **entire single-photon two-port law** agrees between the two mechanisms: the common uniform phase averages away lone endpoint coherences, and the first moments of their difference agree.

For any other delay, the two genie dilations above have overlap operator $I-(1-g)\,\mathbb E_j P_j$, with $g=ab+\sqrt{(1-a^2)(1-b^2)}$. Since $g=\cos(\arccos a-\arccos b)$, for $0<s\le1$ one has $1-g\le1-a\le s$. For $s\ge1$, $1-g\le1\le s$. Inserting each delay in turn changes the absolute overlap of two purifications by at most $s/d$. Classical adaptation with a common hard time cap preserves the bound by Cauchy–Schwarz over the histories of the two states. Thus for either mechanism at equal priors,

$$
T_{\rm ord}/t_0\ \ge\ d[1-2\sqrt{\epsilon(1-\epsilon)}].
$$

Now use $t=0.2t_0$, $d=128$, $\eta=0.80$, $v=0.90$. Count a dark reading with probabilities $\eta(1-va)/2$ and $\eta(1-vb)/2$. Erasures give no dark count. Decide diffusion at seven or more dark counts among 85 attempted measurements. The correct-decision probabilities are **80.3418% for diffusion and 82.3294% for frozen detuning**. This consumes $17t_0$. Every ideal ordinary one-photon receiver requires at least $25.6t_0$ for 80% even if it chooses every delay. If other ordinary costs are set to zero, the switched time margin permits less than $0.1011t_0$ extra recording and routing time per pair before the demonstrated wall-clock gap closes.

## Two ordinary experiments that change the comparison

1. **A continuously readable endpoint phase.** With a single free-running oscillator and a common offset that persists across pairs, send a hub photon through the first cell to learn $j$. The second cell can then put its absolute endpoint phase $y_i$ on a logical qubit in the now-known hub/side subspace. Use the same work qubit for successive endpoints. The sequence $X P(y_{i+1}) X P(y_i)$ measures their difference up to a global phase, with $P(y)=\mathrm{diag}(1,e^{iy})$. This ordinary receiver tracks the same diffusing clock at a rate independent of $d$. Even if the offset persists across adjacent trials only with probability $\rho$ and is otherwise refreshed independently, the two-endpoint fringe has visibility $\rho e^{-Dt}$. Nonoverlapping pairs of equal-length intervals give a local ideal ordinary rate of at least $\rho^2/(4eD)$. A direct optical field also permits delayed self-heterodyne and a synchronized magnetic sensor can compare samples to its clock. [Delayed laser self-heterodyne](https://doi.org/10.1049/el:19800437) · [Clock-synchronized spin spectroscopy](https://pubmed.ncbi.nlm.nih.gov/28546209/)
2. **A delay chosen after the first route measurement.** The ordinary guessed-route circuit flags a correct first visit without reading its stored logical phase. If an apparatus can choose zero delay on misses, abandon them and refresh the source instantaneously, it pays the desired delay only on hits. This removes the factor-$d$ penalty in waiting time while requiring order $d$ attempts per hit. With a fixed overhead $t_c$ per attempt and chosen lag $t$, the mean time per accepted interval for this receiver is $t+d t_c$, against $t+t_c$ for ideal switched acquisition. The finite-time bounds above apply when a full observation interval is committed before information about that specimen's route can be obtained. [Ordinary route-herald circuit](../03-models/passive-router.md)

The unknown frequency can also be learned over a whole band with a guaranteed error. A separate analysis accounts for an acquisition overhead when the delay is chosen after the route herald. The numerical check independently verifies the environment gauge, the uniform-in-delay inequalities, the finite decisions and the chronological endpoint circuit. [Global frequency estimation](global-frequency.md) · [Conditional delays and overhead](../04-comparators/conditional-delays.md) · [Reproduction script](check_phase_diffusion.py)
