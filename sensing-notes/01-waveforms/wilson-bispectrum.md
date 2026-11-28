# Measuring the sign of three-wave phase coupling

Two waves can generate a third at their sum frequency. Reversing the phase of that daughter wave by \(\pi\) changes the sign of the **bispectrum** while leaving every single-frequency and two-frequency distribution unchanged in the source ensemble below. Routed multimode measurements distinguish the two signs with 95% success in **2,215 independent triplets**, including detector loss, imperfect visibility and 20° rms phase jitter. An ideal eight-mode receiver with travelling quantum memory and a definite site order needs **at least 361,590 triplets** with the same field jitter. A routed triplet costs three launches and six occupied site contacts. Direct access to the three field quadratures changes the comparison. Even retaining only the signs of three noiseless real quadratures takes **11 triplets** at the same jitter.

## What has been measured in the laboratory

Haudin and colleagues crossed two gravity–capillary wave trains in a tank. At 15 and 18 Hz they detected a daughter at 33 Hz and measured locking of \(\phi_1+\phi_2-\phi_3\) near \(\pi/2\) using laser vibrometry and optical surface reconstruction. In one illustrated run the two parent amplitudes were 130 and 132 µm. Their observable is the phase combination in this example, with a known quadrature shift. These are waves on a fluid under gravity and surface tension. A separate example comes from phase-sensitive sum-frequency microscopy, where Han and colleagues resolved opposite effective polarities in domains through the phase of their second-order response. Sung and colleagues used a superconducting qubit to reconstruct the bispectrum of engineered non-Gaussian noise. These experiments establish physical uses for three-frequency phases and conventional ways to measure them. [Wave-tank experiment, Fig. 10](https://arxiv.org/pdf/1603.02654) · [Phase-sensitive sum-frequency microscopy](https://doi.org/10.1021/jp4022147) · [Superconducting-qubit noise spectroscopy](https://doi.org/10.1038/s41467-019-11699-4)

## A source with matching power spectra and pair laws

In each independent record let \(\phi_1,\phi_2\) be independent uniform phases. At \(\omega_3=\omega_1+\omega_2\), set \(\phi_3=\phi_1+\phi_2+\psi+\xi\) modulo \(2\pi\). The hypotheses are \(\psi=0,\pi\); \(\xi\) is independent closure-phase jitter. For analytic Fourier amplitudes \(Z_i=E_i e^{i\phi_i}\), the bispectrum is

\[
 \mathbb E[Z_1Z_2Z_3^*]=E_1E_2E_3\,e^{-i\psi}\mathbb E e^{-i\xi}.
\]

Each pair of phases is uniform on the two-torus, including pairs involving \(\phi_3\), by integration over the missing independent parent phase. Thus all pair statistics agree, not just second moments. The process formed by the three sinusoids is stationary within a record since translating the clock simply translates the two uniform parent phases. A single random trigger applied to reproducible parent tones generally **does not produce this ensemble**. In the 15/18/33 Hz example, a parent–daughter phase invariant can already retain the sign if only the trigger is randomized.

Assume the only field-dependent probe actions are three frequency-selective [four-link Wilson packets](../03-models/noncentral-wilson-sensing.md), one for each tone. Packet \(i\) has fresh independent hidden \(U(d)\) mixers and a balanced retarder of angle \(\pi/2+a_i\cos\phi_i\), in even dimension \(d\). The two complete routes give a count \(X_i=\pm1\) of mean \(w_i=-\sin(a_i\cos\phi_i)\). Conditional on the phases, the three outcomes and mixer settings are independent. This specifies how a field produces a readout. It would require separate evidence that a physical specimen exposes only these masked couplings.

For the ideal 15/18/33 Hz tones, three in-phase demodulators integrating over the same \(T=1/3\) s record isolate the corresponding real quadratures exactly by Fourier orthogonality. In an implementation the demodulator outputs must drive the respective retarders without being independently accessible to the receiver. Filters with unequal group delays add a known biphase offset if calibrated. A common capture-time error cancels at exact frequency closure. Three independent timing errors need not cancel. With a frequency mismatch \(\Delta\omega=\omega_3-\omega_1-\omega_2\), a common start shift \(\tau\) instead adds \(\Delta\omega\tau\).

## The exact routed observable

Write \(m_n=\mathbb E e^{in\xi}\). The Fourier coefficients of \(\sin(a\cos\phi)\) at odd positive \(n\) are \((-1)^{(n-1)/2}J_n(a)\), with equal coefficients at \(-n\). Integrating the two independent phases gives the exact third moment

\[
 C_\psi=\mathbb E[X_1X_2X_3]
 =-2\sum_{n\ge1,\ n\ {\rm odd}}(-1)^{(n-1)/2}
 \left(\prod_{i=1}^3 J_n(a_i)\right)\Re(e^{in\psi}m_n).
\]

All one- and two-bit means vanish. The complete ideal bit law is \(\Pr(x_1,x_2,x_3)=[1+C_\psi x_1x_2x_3]/8\), with \(C_{\psi+\pi}=-C_\psi\). The parity alone retains the full hypothesis information in these three counts. For jointly small \(a_i\), \(C_\psi\) starts at \(-a_1a_2a_3\Re(e^{i\psi}m_1)/4\). At \(a_i=.7\) the exact locked magnitude is .07122, appreciably below the leading prediction .08575. Independent Gaussian jitter of rms \(\sigma\), wrapped modulo \(2\pi\), gives \(m_n=\exp(-n^2\sigma^2/2)\). For correlated Gaussian phase errors on the three channels, use the variance of their signed sum.

The uncycled nonlinear fringe contains higher odd harmonics of the closure phase. For a general phase distribution, one can isolate the actual complex bispectrum. Add an independent uniform demodulation offset \(\delta\) to the third phase and weight each parity by \(e^{-i\delta}\). Then \(\mathbb E[X_1X_2X_3 e^{-i\delta}]=-\big(\prod_i J_1(a_i)\big)e^{i\psi}m_1\), whose conjugate has the usual bispectrum convention. This requires a calibrated quadrature reference and counts for both components. Reflection-symmetric jitter alone does not imply a positive first harmonic.

## Finite binary decisions

Assume count survival \(\eta=.8\) and surviving fringe visibility \(V=.9\) per launch, independent across launches and of the source. A complete triplet survives with probability \(h=\eta^3=.512\). All partial triplets have the same distribution under the two phase signs. Given survival, the measured parity has mean \(V^3C_\psi\). Majority among complete parities, with fair tie breaking, is the minimax rule for these two symmetric hypotheses. The table gives the first number of **launched triplets** for which its error is at most 5% under either sign. The column headed “ideal” uses perfect readout and no phase jitter.

| Each \(a_i\) in radians | \(\lvert C_0\rvert\), locked | \(\lvert C_0\rvert\), \(\sigma=.35\) | Ideal triplets | Loss and visibility, locked | Loss, visibility and jitter |
|---:|---:|---:|---:|---:|---:|
| .5 | .028439 | .026750 | 3,345 | 12,293 | 13,895 |
| .6 | .047132 | .044332 | 1,217 | 4,475 | 5,058 |
| .7 | .071219 | .066988 | 533 | 1,959 | 2,215 |

The verifier computes the error by first conditioning on \(K\sim{\rm Binomial}(N,h)\), then summing the exact binomial majority error at each \(K\). It separately integrates the two continuous phases to check the Bessel expression. At .7 rad the last column costs 6,645 packet launches and 13,290 occupied site contacts. Three demodulators operating in parallel over separate \(1/3\) s source records would require at least 738.3 s of recording, before source renewal and readout. The tank experiment does not establish that such refreshed records or transduction gains are available. [Reproduce the phase means and finite error counts](check_wilson_bispectrum.py)

A related question is whether any locked component exists. If the daughter is instead independent and uniform in the null, its powers and every pair law are again unchanged, while \(C=0\). For the known positive-versus-zero orientation, threshold the surviving signed parity average halfway between the two means. With the same .7 rad, loss, visibility and jitter, **19,630 launched triplets suffice for both false alarms and misses below 5%**. This is a conservative Hoeffding certificate: conditioning on \(K\) bounds each error by \(\exp(-K u^2/8)\), \(u=V^3|C_0|\), and averaging over \(K\) gives \([1-h(1-e^{-u^2/8})]^N\).

## The ordinary receivers and the access they need

**A mobile probe with a definite site order.** For the fixed three waveform filters, all six proper nonempty sign moments vanish under each hypothesis. The [isolated-correlation theorem, \(r=3\)](../supporting/response/random-phase-loop.md) therefore applies without additional sign masks. It permits arbitrary travelling quantum memories, interleaving of independent records, coherent bypasses and inverses, and both contacts within one opening. The receiver commits to which site comes first before interacting with each packet. An ideal receiver in this class has one-triplet trace distance \(\lvert C_1-C_0\rvert/(2d^3)\) and quantum Fisher information at most \(4N/[(d+d^2)^2(1-C^2)]\) after \(N\) triplets. The theorem supplies a receiver attaining the local Fisher bound. Integrating along \(C\in[-c,c]\), and requiring trace distance at least .9 for 95% success, gives the finite necessary count

\[
 N\ge \left[\frac{(d+d^2)\arcsin(.9)}{2\arcsin c}\right]^2 .
\]

At \(a_i=.7,\sigma=.35\) this is **361,590** triplets for \(d=8\) and **5,160,465** for \(d=16\). These lower bounds condition on the same independently refreshed source blocks and fixed sampling quadratures used for the 2,215 noisy routed triplets. If a receiver can program a different sensing operation on the source itself, its resulting phase and sign laws must be checked separately.

**Stationary local probes with masked inputs.** For each completed four-link capture, the [stationary channel equivalence](../supporting/response/four-link-holonomy.md) gives an independent herald \(p=d^{-2}\), followed on success by the full sign bit of mean \(w_i\). This permits shared entanglement, local time-bin and inverse choices, adaptive memory between completed packets and a joint terminal readout. The two sites cannot communicate during each packet. Conditional on the source, compose the three simulations before averaging over phases. Every partially heralded triplet has the same law, while all three heralds occur with probability \(p^3=d^{-6}\). Its successful parity has mean \(\pm c\), \(c=|C_0|\), even with otherwise ideal readout. A uniform 5% error test requires relative entropy at least \(.9\ln19\) between its two outcome laws. Data processing of the independent triplets requires

\[
 N\ \ge\ \frac{d^6\, .9\ln19}{c\ln[(1+c)/(1-c)]}.
\]

For \(d=8,\ a_i=.7,\ \sigma=.35\) this is **77,287,366 ideal stationary triplets**. The large factor arises because all three private link compositions must be recovered in the same source record. Grouping unrelated frequency samples across records destroys the phase relation.

**Direct field access.** If an ordinary instrument can measure the three normalized in-phase quadratures \(u,v,z\), one noiseless triplet identifies the sign \(s=\pm1\) at exact lock. Indeed \(u=\cos\phi_1,\ v=\cos\phi_2,\ z=s\cos(\phi_1+\phi_2)\) satisfy \(u^2+v^2+z^2-2suvz=1\), and \(uvz\ne0\) almost surely. With hard thresholding at zero the parity of the three signs has mean of magnitude

\[
 \frac{16}{\pi^3}\sum_{n\ge1,\ n\ {\rm odd}}
    \frac{(-1)^{(n-1)/2}}{n^3}e^{-n^2\sigma^2/2}.
\]

It equals .5 at lock and .475176 at \(\sigma=.35\), giving 95% success in **9 or 11 triplets**, respectively. An ordinary broadband real sensor can even dispense with separating the frequencies if it measures their sum with equal calibrated gains. For \(x=u+v+z\), in the jittered example \(\mathbb E x^3=(3/2)s\,e^{-\sigma^2/2}\) and \(\mathbb E x^6=(465+45e^{-2\sigma^2})/16\), obtained by retaining the constant Fourier terms. The sign of the empirical mean of \(x^3\) succeeds with 95% confidence using **129 records** by bounded-variable Bernstein concentration. These comparisons grant noiseless field readings; a noisy instrument needs its own gain, reference, bandwidth and power budget.

An ordinary optical receiver with access to both full loop trajectories obtains the same Wilson counts. A phase-matched reference crystal or simultaneous spectral heterodyne can directly furnish \(Z_1Z_2Z_3^*\) when raw fields propagate to the receiver. A credible experimental advantage therefore depends on demonstrating that the masked transformations are the sensing interface available on the specimen, including the absence of raw-field pickoffs, synchronized pump records, reciprocal transpose links and repeated readings within a triplet. [Phase-sensitive SFG on weak interfaces](https://doi.org/10.1039/C8CP04239J)

## What if the same wave phases last for 120 captures?

Fresh mixer settings do not establish a fresh source. Suppose the three physical phases, **including the realized closure jitter**, persist for \(m\) triplets while every link matrix continues to refresh independently. Different blocks draw independent phases. A stationary receiver can keep the first Bell-heralded reading from each frequency anywhere in its block. Every frequency heralds independently with probability \(p=d^{-2}\) per look. The probability of collecting all three readings in a block is

\[
 h_m=[1-(1-p)^m]^3 .
\]

The three first-herald times need not coincide. Conditional on collecting all three, their signs measure the same underlying triplet, so the parity has mean \(\pm c\). At \(d=8,\ m=120,\ a_i=.7,\sigma=.35\), \(h_m=.61174038\). Exact majority errors are 5.00824% at 983 independent blocks and 4.99961% at 984. Thus **118,080 triplets** suffice for this stationary receiver. They use 984 independent source preparations and 120 opportunities for each preparation. The earlier fresh-source lower bounds apply to a different experiment. If \(m\) is proportional to \(d^2\), \(h_m\) remains of order one and this protocol uses \(O(d^2/c^2)\) triplets at fixed error.

Even occasional unrecorded holds alter the achievable count. For an explicit model, divide acquisition into known blocks of 120. With probability \(\lambda\) retain the same source throughout a block. Otherwise redraw the full source at every triplet. The receiver does not learn which occurred. On a redrawn block, the three saved readings have nonzero parity mean only if all three first heralds fell on the very same triplet. The unconditional probability of that event is \(q=p^3[1-(1-p)^{3m}]/[1-(1-p)^3]\). A block that produced three readings consequently has parity mean \(\pm c[\lambda+(1-\lambda)q/h_m]\). Applying the same rule, even discarding the recorded herald times, gives the following sufficient counts at the same physical parameters.

| Probability a whole block retains its phases | Independent blocks | Launched triplets for 95% |
|---:|---:|---:|
| 5% | 392,221 | 47,066,520 |
| 10% | 98,318 | 11,798,160 |
| 100% | 984 | 118,080 |

This example gives the hold event a specific duration and assumed block boundaries. A measured phase autocorrelation, the distribution of hold lengths, and any receiver-visible refresh flags are needed for a quantitative comparison on a real source. [Verify the complete-block and mixed-block errors](check_wilson_bispectrum.py)

When phases persist for 16 triplets, a routed block decision needs **256 noisy triplets**. On this same held source, a genie revealing the underlying wave phases leaves an ideal 16-mode definite-order receiver needing **at least 370 triplets** at prescribed demodulation. A separate chronological controller that can accumulate the bare electric-field phases reproduces the routed parity, without digitizing individual waveforms. [Held-phase proof](held-bispectrum.md) · [Chronological phase readout](phase-cycled-parity.md)
