# Distinguishing two equilibrium temperatures with the same measured force noise

Two oscillators can produce identical force noise at different temperatures if the transducer couples more weakly to the hotter oscillator. Their linear responses then distinguish them. In the two-contact model below, **17 fresh specimens give a switched receiver 0.66674 success, while every ordinary receiver needs at least 2,322 specimens to reach two-thirds**. The ordinary bound includes adjustable signed forces, arbitrary mobile quantum memory, and either chronological order. The experiment tests two joint hypotheses for temperature and gain. A separate measurement of the gain, a final measurement of the oscillator, or a third reference contact changes the comparison.

## Equilibrium hypotheses and experimental access

The oscillator has known frequency $\omega$ and thermal factor $\gamma=2\bar n+1=\coth[\hbar\omega/(2k_BT)]$. Both force ports have the same positive amplitude gain $g$ within a specimen. Write $h=g^2$. A reference command $u$ applies the Weyl displacement $D(gu)$ and an orthogonal command $v$ applies $D(igv)$. Their symmetrized force noise has scale $H=h\gamma$. The phase difference between the two orders is $2huv$. These two coefficients determine $\gamma=H/h$ in this calibrated single-mode model. More generally, equilibrium fluctuation–dissipation thermometry compares noise and dissipative response at the same frequency. Ordinary quench spectroscopy has been proposed for this purpose, while trapped-ion experiments have directly read both quadratures of a displacement characteristic function. [Wang and Clerk, quench spectroscopy](https://doi.org/10.1038/s41467-021-26868-7) · [Flühmann and Home, trapped-ion readout](https://doi.org/10.1103/PhysRevLett.125.043602)

| Hypothesis | Power gain $h$ | Thermal factor $\gamma$ | Mean occupation $\bar n$ | Noise scale $H$ |
|---|---:|---:|---:|---:|
| Cooler, stronger coupling | 1 | 201 | 100 | 201 |
| Hotter, weaker coupling | 1/2 | 402 | 200.5 | 201 |

The temperatures differ by a factor of 2.0000124. At a common frequency and linewidth, the hypotheses give the same symmetrized two-time force covariance at every lag. The number 201 is part of this binary test's specification. To infer an initially unknown temperature in the single-mode model, measure $H$ in addition to $h$. For example, a Ramsey arm displacement difference $d$ gives visibility $\exp(-Hd^2/2)$ at either port. Values of $d$ near $H^{-1/2}$ avoid loss of fringe contrast and give finite precision for the log noise scale. The temperature-dependent resource gap here is for the remaining response measurement.

Each fresh specimen has the same unknown label, and the oscillator and its purification remain inaccessible. The two command magnitudes are bounded by $a=0.20$ **before** the unknown gain. The physical displacement cap is consequently $0.20$ for the cooler specimen and $0.20/\sqrt2$ for the hotter one. Both receivers have these same drives, fixed quadratures and one encounter with each port per specimen. The chronological receiver may choose any meter-controlled Hermitian command with spectrum in $[-a,a]$, vary its strength, use interventions and interleave specimens. The switched receiver can also route the same mode coherently through either ordering, with a stable force phase and a retained order qubit. A pair of pulses at two fixed times on a freely evolving material generally does not supply this routing capability. [Timing and access requirements](../../02-open-systems/chronological-response.md)

## Equal-prior success and a forward receiver

Each switched pair at full commands rotates the retained qubit by $2ha^2$ and leaves the same oscillator state in both order histories. Repeating coherently $N$ times accumulates the difference between the two candidate phases. Let $\Delta h=1/2$. With amplitude transmission $\eta=e^{-\Gamma\tau/2}$ between the contacts and independent external visibility $v$ per pair, the achieved success is

$$
P_{\rm sw}=\tfrac12\left[1+\left(v e^{-2H(1-\eta)a^2}\right)^N|\sin(N\eta\Delta h\,a^2)|\right].
$$

This damping model couples the oscillator to a fresh thermal mode at its own temperature, with the same known linewidth under both hypotheses. The common $H$ makes the contrast identical. The chronological upper bounds below grant perfect external meter visibility.

| Energy-decay product $\Gamma\tau$ | External visibility $v$ | Specimens | Switched success | Chronological upper bound at same count | Chronological minimum for $2/3$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 17 | 0.66674355 | 0.51453913 | 2,322 |
| 0.0002 | 0.99 | 24 | 0.67452174 | 0.51727233 | 2,322 |

An explicit chronological receiver pumps the first port at $+a$ and reads a Ramsey superposition at the second port with branch difference $d=1/\sqrt H$. At zero damping its two equatorial coherences are $e^{-Hd^2/2}e^{2ihad}$. Measuring perpendicular to the midpoint of their phases gives opposite binary means $\pm e^{-1/2}\sin(\Delta h\,a/\sqrt H)$. With 12,001 fresh specimens, an ordinary majority decision succeeds with probability **0.68035**. For fixed $a$ and gains its specimen count grows proportionally to $H$ at high temperature, matching the lower bound's scaling.

## Why arbitrary forward quantum memory obeys the bound

For reference-first trajectories $(u,v)$ and $(u',v')$, tracing over the oscillator and bath multiplies the corresponding memory coherence by

$$
G_h=\exp[-H((u-u')^2+(v-v')^2)/2]\,
\exp[i\eta h(u+u')(v-v')].
$$

For reverse order, interchange the roles of the two commands and reverse the phase sign. This identity follows from the Weyl multiplication rule and the thermal characteristic function. It applies term by term even with an arbitrary operation between the contacts. [Derivation for a damped thermal oscillator](../../03-models/hot-oscillator.md)

To bound discrimination, interpolate across $x=\eta h\in[\eta/2,\eta]$ with fixed $H$. At the first port with command operator $S$, simulate a Gaussian record with diagonal measurement operators $M_{\xi,x}=(2\pi H)^{-1/4}\exp[-(\xi-2xS)^2/(4H)]$. Also apply the random phase $e^{i q(x)ZS}$, where $Z$ is an independent standard normal and $q(x)=\sqrt{H-x^2/H}$. At the second port rotate the command operator $R$ by $e^{i\xi R}$. Averaging both records gives the displayed $G_h$. The reversed order uses the opposite phase at the second port.

Purify the two records in the first-step isometry $V_x$. Gaussian moments give $V_x^\dagger\partial_xV_x=0$. The record-mean derivative contributes $S^2/H$ to $(\partial_x V_x)^\dagger\partial_x V_x$. The independent random phase contributes $q'(x)^2 S^2$. The sum is $H S^2/(H^2-x^2)$. This second contribution matters because the two temperature hypotheses have different gain magnitudes. At each fresh specimen the cross term with derivatives of all preceding amplitudes vanishes. Later uses of the stored records and the laboratory's quantum controls are parameter independent. The projective speed of the full purification is therefore at most $a\sqrt{NH/(H^2-x^2)}$, including classical choices of order and interleaved visits. Integrating and using contractivity of trace distance gives

$$
D_{\rm ord}(N)\le\sin\!\left(\min\!\left\{\frac{\pi}{2},\;a\sqrt{NH}\,[\arcsin(\eta/H)-\arcsin(\eta/(2H))]\right\}\right).
$$

Equal-prior success is $(1+D)/2$. This bound compares complete accessible laboratory output states, including stored measurement records. The verifier checks the ordered Gaussian simulator against direct Weyl overlaps, the gain derivative, both rows of the table and the forward receiver's binomial majority probability. [Run the standard-library checker](check_calibrated_response_thermometer.py)

## What would change the experiment

If the coupling gain is independently known, a single-port visibility experiment can determine the temperature from $H$. With a reusable reference drive, an ordinary three-contact echo applies $D(\pm ga/2)$, then $D(iga)$, then $D(\mp ga/2)$. Its two Ramsey arms differ by exactly $2ha^2$ while leaving the same oscillator displacement, at the same total absolute force and one use of the second port. Initial-state-independent geometric phase sensing has also been studied for forward qubit–oscillator sequences. The proposed comparison requires a reproducible instrument that restricts the reference to one contact, keeps each mode private, and preserves order coherence across fresh modes. No device performance is inferred from the table. [Three-contact echo and access checks](../../03-models/hot-oscillator.md) · [Suri et al., geometric phase sensing](https://doi.org/10.1103/6jd1-s1b3)
