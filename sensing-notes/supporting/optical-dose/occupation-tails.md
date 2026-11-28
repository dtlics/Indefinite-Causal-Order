# How much multiphoton contamination can the eight-pair comparison tolerate?

The [eight-pair misalignment test](filter-false-alarms.md) has a false-alarm probability \(A=0.009956359205\) and detects a \(30^\circ\) Stokes-axis tilt with probability \(B=0.126179836047\). The original ordinary ceiling is \(0.115603305499\). **The gap persists with up to 1.16% independently flagged faulty batches**, even granting perfect information on every faulty batch. A different guarantee covers coherent number superpositions, adaptive routing, and retained external memory. If the sum of the 16 actual multiphoton-entry probabilities is at most \(5\times10^{-5}\) under each hypothesis, ordinary detection is at most **0.123493** at the same false-alarm probability.

An opening means all accessible polarization, spatial, temporal and spectral modes counted as interacting with one film during its one authorized encounter on a specimen. A two-photon entangled state can beat the one-photon switch if occupancy is freely programmable. The following bounds apply to an apparatus with a calibrated occupancy constraint at those openings. They do not follow from the number of film labels or the mean photon dose alone. [Multiphoton counterexample](multiphoton-filter-axes.md)

Write the hard-cap eight-pair operating curve as
\[
 U(a)=a+\frac1{12}\left(\sqrt{27/32}+\sqrt{3a/2}\right)^2+
        28(9/384)^2 .
\]
The numerical examples take the switch's attempted-batch \(A,B\) above as calibrated. Separate statements below cover imperfect switch preparation.

## Recorded classical occupancy flags

Let a batch have a probability \(q\) of at least one multiphoton fault. Suppose the source flags, including any future flags disclosed to the ordinary receiver, are independent of the specimen settings and hypotheses. With no flags the conditional interaction is a valid hard-cap experiment. With flags we upper-bound ordinary power by one and allow zero false alarms. If the unconditional false-alarm budget is \(A\), the clean-branch false-alarm budget can be as large as \(A/(1-q)\). Consequently
\[
 \beta_{\rm ord}\le q+(1-q)U\!\left(A/(1-q)\right).
\]
At \(q=0.01\) the upper bound is \(0.124653\). The sufficient cutoff is \(q<0.01168774\). A bound on the probability of any fault suffices; the 16 openings need not be mutually independent. A sharper comparison uses the fact that only one film of a pair may be faulty. It tolerates independent permissions for unrestricted occupation at 1.25% of openings, even when the ordinary receiver knows the permission pattern in advance. [Individual-opening analysis](independent-port-occupancy.md) If an independent faulty *batch* flag is available to both instruments at this common rate, the switch can score every flagged batch as no alarm. Its false alarm and power become \((1-q)A,(1-q)B\), giving a sufficient \(q<0.01046583\). When pair flags are independent across the eight pairs, the switch can skip only the flagged pairs. In that model, a fault probability below \(0.00144859\) per pair suffices when both instruments have the same faults. Skipped pairs and batches stay in the attempted-acquisition count.

**Flags correlated with past results require different accounting.** If the real receiver has a classical high-occupancy record at the first such opening, and implementing the same circuit with an abort there is a valid hard-cap test, that test's false alarms are a subset of the original false alarms. Its power differs by at most the actual alternative fault probability \(q_1\). Thus \(U(A)+q_1\) is sufficient, including when the arrival is selected by earlier legitimate measurements. Alternatively, if externally correlated fault flags replace a well-defined default source on at most \(q_h\) of batches under hypothesis \(h\), and the entire experiment agrees pathwise with that legitimate default outside the faulty batches, coupling gives \(U(A+q_0)+q_1\). At \(q_0=q_1\), a sufficient cutoff is \(0.00353334\). Equal marginal fault probabilities alone do not establish the independent-flag formula. A source that discloses a hidden film axis or the hypothesis even on nominally clean trials changes the underlying sensing experiment.

## Coherent photon-number tails in adaptive circuits

Photon-number probabilities alone do not generally allow a classical mixture decomposition. For hypothesis \(h\), let
\[
 E_h=\sum_{i=1}^{16}\Pr_h[N_i\ge2],
\]
where every probability refers to the actual, unmodified experiment immediately before opening \(i\). This allows a receiver to change modes or replenish photons according to earlier measured records, retain coherent memories, and correlate later inputs with a hidden frame through its permitted observations. The underlying source and receiver have no independent access to specimen labels or latent axes. The resulting bound is
\[
 \boxed{\quad
 \beta_{\rm ord}\le\left[\sqrt{U\big((\sqrt A+\sqrt{E_0})^2\big)}
                         +\sqrt{E_1}\right]^2 .\quad}
\]
If both \(E_h\le E\), the guaranteed gap persists for \(E<8.86026\times10^{-5}\), an average exceedance probability of \(5.53766\times10^{-6}\) per opening. The two hypotheses can have different \(E_h\). A limit on a mixture of unlabelled calibration trials must be converted to appropriate bounds on each before using this formula.

For a proof, implement a second ordinary tester that measures only whether the incoming number is at most one before every opening and reports no alarm on the first rejected measurement. Purify the original circuit, including deferred adaptive choices, specimen draws, loss environments and measurements. Under each hypothesis pull these 16 low-occupancy projectors back through the original unitary evolution to the common input. Write \(P_i\) for the resulting projectors, \(\psi\) for the original unit vector, and \(v_i=P_i v_{i-1}\), \(v_0=\psi\), for the unnormalized branch that passes all checks so far. The projector may depend on the internal classical route register. Set \(w_i=(I-P_i)v_{i-1}\); then \(v_{i-1}-v_i=w_i\) and \(\delta=\sum_i\|w_i\|^2=1-\|v_{16}\|^2\). Cauchy–Schwarz gives
\[
 1-\operatorname{Re}\langle\psi,v_{16}\rangle
 =\sum_i\operatorname{Re}\langle(I-P_i)\psi,w_i\rangle
 \le\sqrt{E_h\delta},\qquad
 \|\psi-v_{16}\|^2\le 2\sqrt{E_h\delta}-\delta\le E_h .
\]
For any final alarm effect \(M\), the difference between \(\|M^{1/2}\psi\|\) and \(\|M^{1/2}v_{16}\|\) is at most \(\sqrt{E_h}\). Those norms are the square roots of the actual and capped alarm probabilities. The direction of the bound matters: the capped strategy might produce *more* false alarms than the original coherent receiver. Its null probability is at most \((\sqrt A+\sqrt{E_0})^2\); applying \(U\) and bounding the alternative in the other direction proves the claim. The argument uses the original occupation probabilities even when number measurements at earlier slots would disturb later ones. [Gao, sequential quantum projection bounds](https://doi.org/10.1103/PhysRevA.92.052331) · [O'Donnell and Venkateswaran, elementary proof](https://arxiv.org/abs/2103.07827)

If the switch also has quantum leakage, the same argument can be applied on its physical encounter-time layers, provided the successful clipped branch itself has independently established attempted-batch false alarm at most \(A\) and power at least \(B\). If both devices have coherent exceedance sum at most \(E\) under either hypothesis, apply the displayed bound with \(4E\) in both positions. The resulting sufficient threshold is \(E<2.21506\times10^{-5}\) per device and hypothesis. An occupation-tail measurement by itself cannot supply the switch's lower performance calibration: even a vacuum-only source has zero multiphoton probability. With an experimentally established *actual* switch ROC, only the ordinary tail correction is required.

## Measuring the relevant input

For a random committed opening under a specified hypothesis, let \(N\) be its total incident photon number, \(\mu=\mathbb E N\), and \(g^{(2)}=\mathbb E[N(N-1)]/\mu^2\), integrated over the complete pulse and all accepted modes. Since \(\mathbf1_{N\ge2}\le N(N-1)/2\), one has \(E_h\le 8\,g_h^{(2)}\mu_h^2\) when the monitored opening is uniform among the 16. Pool the factorial moments before normalization, or bound each chosen setting separately. An acceptance-conditioned heralding rate and a fitted peak height alone do not give these quantities. For an independently characterized photon counter with efficiency \(\eta_d\), a measured mean count gives \(\mu=\mathbb E N_{\rm det}/\eta_d\) under independent thinning. A threshold click probability \(c\) and a valid factorial-moment \(g^{(2)}\) also give \(\mu\le c/[\eta_d(1-cg^{(2)})]\) if \(cg^{(2)}<1\), by Cauchy–Schwarz on the detected count. A count rate must be normalized by the number of committed illuminations. Record confidence bounds, accepted heralds and erased acquisitions. Pulsed quantum-dot sources have reported raw \(g^{(2)}(0)=(7.5\pm1.6)\times10^{-5}\). The incident brightness, source access and downstream circuit would still have to be checked in the sensing apparatus. [Schweickert et al., source measurement](https://arxiv.org/abs/1712.06937)

A direct alternative uses a blinded calibration run with a balanced splitter and one threshold detector of calibrated efficiency at least \(\eta_d\) in each output. With a single populated splitter input, any incident \(N\ge2\) produces a coincidence with probability at least \(\eta_d^2/2\). Thus the coincidence upper limit divided by \(\eta_d^2/2\) bounds the multiphoton probability. At \(\eta_d=0.8\), zero coincidences in **2,305,548 independent randomized audit runs per hypothesis** bound the *mean per-opening* probability at \(5\times10^{-6}\) with 97.5% one-sided confidence per hypothesis, at least 95% jointly. The idealized count illustrates the calibration burden. It assumes calibrated splitter/detector coverage of all relevant modes and independent audit batches. Audit one randomly chosen opening per batch so preceding inputs and measurement histories remain unperturbed; the receiver commits before learning which opening is diverted. If the receiver can pool individually characterized pulses, inject auxiliary photons, or choose only bright heralds after acceptance, the upstream source number is insufficient. Measure the occupation at the actual interaction or enforce the corresponding restriction through the optical layout.

This is a finite power comparison at eight specimens. A fault probability alone cannot bound absorbed energy on the faulty shots. A mean dose comparison for an imperfect switch requires measured absorption, or a bound on the energy in the multiphoton tail. [Run the quantitative checks](check_occupation_tails.py)

