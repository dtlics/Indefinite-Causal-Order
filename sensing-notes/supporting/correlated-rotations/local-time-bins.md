# Can two stationary spins match the moving linewidth probe?

At \(\omega/\Gamma=10\), a spin that visits the two sites in coherent routes yields **0.06536720** Fisher information about \(\log\Gamma\) at the first carrier half-period. Two stationary probes get within **0.52%** with the same positive couplings and the same delay. At a full carrier period, genuinely independent local preparations and measurements give **0.07336878 per pair**, over **10.46% more** than the moving-spin readout can attain at any chosen lag. The local protocol spends twice as long acquiring its samples as the first-half-period experiment. This distinction matters when comparing time as well as contacts. [Running-field model and moving-spin optimum](live-field-clock.md) · [Numerical bounds with rational certificates](check_local_time_bins.py)

## The local timing controls

Each spin coherently chooses early or late for its single interaction. In history \(i=(a,b)\), \(a,b\in\{E,L\}\), the field acts as
\[
 W_i=R_{\mathbf n}(\theta_a)\otimes R_{\mathbf m}(\epsilon\theta_b),\qquad
 R_{\mathbf n}(\theta)=\exp[-i\theta\,\mathbf n\cdot\boldsymbol\sigma/2].
\]
Here \(\epsilon=+1\) is the original coupling, and \(\epsilon=-1\) describes a fixed reversal at site \(B\). The hidden axes have dot product \(1/2\) and undergo a common uniform rotation on every pair. The two scalar field samples have known variance \(v=\ln4\) and covariance \(c=-v e^{-u}\) at the first carrier half-period \(u=\Gamma\tau=\pi/10\). The physical lag and carrier stay fixed in the linewidth derivative. The timings can be entangled with each other, the two spins, and arbitrary reference systems. The local time labels remain coherent to the output. The bounds in the table assume no signal passes between stations between the two times.

| Receiver and input | Achievable information at the design point | Upper bound for the stated access |
|---|---:|---:|
| Original positive couplings, only \(EL,LE\) | 0.04760784 | 0.04762 |
| Original positive couplings, all four histories | 0.06503182 | 0.06504 |
| One permanently inverted site, all four histories | 0.06737652 | 0.06739 |
| Moving spin, Bell reference and route qubit | 0.06536720 | 0.06536720 |

The achievable entries for the stationary probes are numerical evaluations with an optimal local-parameter measurement. The final column uses rational bounds valid for arbitrary preparations and measurements in each stationary timing channel. Allowing the two probes to interact simultaneously at different sites makes a considerable difference. It also allows trials with no contact at the other time. A one-contact-per-clock-window constraint retains only \(EL,LE\).

**An explicit receiver exceeding the moving probe.** Prepare independent \(|+\rangle\) clocks and purify the stationary spins' Werner state \(3\Pi_0/4+\Pi_1/12\) with a reference, where \(\Pi_0,\Pi_1\) project onto the spin singlet and triplet. Keep the same negative coupling at \(B\) at both times. A fixed joint observable, specified by the verifier, gives more than **0.06715298** information. Its mean slope squared divided by its second moment already exceeds that value, so the claim does not depend on an optimizer's reported precision. With both signs positive, independent clocks and a purified Werner state with singlet weight \(1/23\) give 0.06503097. Two separate local Bell references and independent clocks give 0.06096771 with an optimized final measurement.

## A local readout wins per pair at twice the delay

At each station, independently prepare a balanced clock and a local spin–reference Bell pair. Use the original positive couplings. Measure the clock in \(X\) and test whether the Bell pair returned. Define \(S=(\alpha+\beta)/4\) and \(D=(\alpha-\beta)/4\). The even clock outcome applies \(\cos D\,R_{\mathbf n}(2S)\) at the first station, while the odd outcome applies the same rotation times the Pauli operator along \(\mathbf n\), a sine factor, and a scalar phase. The other station obeys the same rule along its own axis. Thus the negative-clock bit has probability \(\sin^2D\); the exclusive-or of this bit with the Bell-change bit has probability \(\sin^2S\), independently given the field values. No measurement needs either hidden axis.

The independent Gaussian variables \(S,D\) give two independent two-station count distributions. For \(h=v+c\) or \(v-c\), set \(r=e^{-h/4}\). The probabilities for counts \(0,1,2\) are
\[
 \tfrac18(3+4r+r^4,\quad 2-2r^4,\quad 3-4r+r^4).
\]
At \(u=2\pi/10\) the two samples have positive covariance and the local information exceeds 0.0733687 per attempted pair. The complete three-flag moving-spin channel has information below 0.066420 over all preselected lags, even if granted arbitrary capture phase and either permanent contact polarity. The scalar check bounds \(w^2\ln^2(v/w)F_c\) with \(w=|c|\) across all \(0\le w\le v\), using the exact moving-spin flag probabilities. Their classical random-Pauli simulation makes this per-pair bound additive across independent packets. Intersite measurement, timing entanglement and polarity reversal are unnecessary for the local construction.

Per unit waiting time, the full-period local readout gives 0.11677, while the moving first-half-period readout gives 0.20807. With a common dimensionless preparation cost \(h_c=\Gamma t_c\), their rates cross at \(h_c\approx2.2523\). Using the conservative all-lag ceiling divided by \(h_c\), the full-period local receiver also beats every scheduled moving-spin lag in elapsed time whenever \(h_c\ge6.01\). These clock comparisons assume serial independent packets and the same per-packet overhead for both instruments. Producing and reading two local Bell pairs may have a different cost in an experiment.

## Why four input weights cover the full stationary experiment

The native channel applies \(\sum_i|i\rangle\langle i|\otimes W_i\) and averages over the field and axes. Its information for a purified input is concave in the probe's reduced density matrix. To see this, keep a coherent reference label for a mixture of inputs. Dephasing the label after the channel yields their weighted mean information, and cannot improve the measurement. One can therefore average the optimizing reduced input over symmetries. Independent phase shifts on the four clock labels remove their off-diagonal blocks. A common spin rotation makes each remaining block a singlet–triplet mixture. Interchanging the clock times and exchanging the sites equates the weights within \(EE,LL\) and within \(EL,LE\). For the permanently inverted site, exchange of sites is compensated by changing the sign of both centered Gaussian samples. Thus four nonnegative weights summing to one suffice. A purification retains the full temporal interference despite the clock-diagonal reduced state.

The output for these weights is \(PJP\), where \(J\) is the 64-dimensional Gram matrix of the four vectorized two-spin products and \(P\) weights each spin input sector by the square root of its population per state. The verifier evaluates \(J\) and its linewidth derivative without angular sampling. Expand each rotation into its two spin-eigenvalue projectors. A difference \((p,q)\) of the early and late Fourier indices supplies the Gaussian factor
\[
\exp[-v(p^2+q^2)/8-cpq/4].
\]
The angular integrals contain at most two powers of each axis and have rational isotropic moments. For the upper bound, the verifier builds a common first derivative of a purification of \(J\). Its squared norm for any input is linear in the four weights, so its largest sector value bounds all preparations. It checks the residual of the derivative equation using rational intervals, with a strictly positive spectral bound on the support to control the correction. For the ordinary counterexample it directly checks the signal and second moment of a rounded observable. Both checks use the same explicit Gaussian channel.

The fixed-lag stationary upper bounds also add for independent packets with arbitrary memory between packets. Twirl the certified dilation over the same symmetries, retaining an orthogonal environment flag for each equivalent dilation. Include simultaneous conjugation by two-spin time reversal \((iY\otimes iY)\mathcal K\), where \(\mathcal K\) is complex conjugation. This preserves every product of two spin rotations. The twirled squared-derivative cost is bounded by its four sector coefficients. The overlap \(V^\dagger\dot V\) is anti-Hermitian by normalization, clock-diagonal and scalar within each singlet or triplet sector by covariance. Invariance under the conjugation makes each of these scalars real, hence zero. Derivative contributions from distinct independent packets are consequently orthogonal. The argument assumes the same available stationary timing channel on each packet. Local gates surrounding each station's single use can be absorbed into preparation and readout if they preserve its already-used versus still-waiting label.

## Exact simulation with a late sign reversal

A different experiment permits only \(EL,LE\), starts the two spins in a singlet, and flips the coupling sign at whichever site interacts late. Write \(\alpha=\theta_E,\ \beta=\theta_L\). On the singlet, \(U\otimes V\) acts as \(UV^\dagger\) on its first spin. The two effective spin operations are therefore
\[
 L_0=R_{\mathbf n}(\alpha)R_{\mathbf m}(\beta),\qquad
 L_1=R_{\mathbf n}(-\beta)R_{\mathbf m}(-\alpha).
\]
Their scalar part is the same as the moving spin's Bell-return amplitude. The transverse cross-product terms cancel in their difference, giving
\[
 (L_0-L_1)/2=-\tfrac i2(\mathbf n+\mathbf m)\cdot\boldsymbol\sigma
                  \sin[(\alpha+\beta)/2].
\]
Measure the singlet return and the sign of the shared timing superposition. Singlet return gives the moving receiver's first flag. Clock minus gives its Bell-change/route-plus flag, and the remaining outcome gives its third flag. The probabilities agree for every realization of the field and axes. After isotropic averaging these three flags also program the full optimal moving-spin channel through the random Pauli operations in the [live-channel derivation](live-oscillator.md). This simulator uses a pre-shared timing superposition and a selectable late polarity, independently of the unknown axis orientations.

**If communication during the lag is available**, an unconditional exchange of the two spin states gives one more exact simulation even at fixed positive polarity. Coherently place the logical input at whichever station goes first and a spare state at the other. After the early contact, exchange the two physical spin states by two simultaneous teleportations. The late contact now acts on the same logical state, and a joint final decoder can reunite the routes. This construction costs two pre-shared Bell pairs, four classical bits and time for corrections before the second exposure. The spins stay stationary while quantum information travels between them. Its latency and entanglement resources therefore matter in applying the stationary timing bound. Coherent temporal selection and multiqubit noise spectroscopy have separate experimental precedents. [Entangled temporal orders](https://quantum-journal.org/papers/q-2022-01-11-621/) · [Two-qubit noise spectroscopy](https://arxiv.org/abs/1912.04982)
