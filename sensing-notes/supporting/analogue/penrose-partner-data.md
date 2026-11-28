# What an ordinary camera sees in a photon-fluid Penrose experiment

An idler trapped near an optical vortex can still be **measured at the exit of the cell**. In the public data of Braidotti and colleagues, a conventional phase-referenced camera readout gives an outer-region reflection coefficient of **1.05459** for the orbital-angular-momentum configuration \((\ell,n)=(1,2)\) with a 252 mW pump and an 8 mW probe. The weak-field reference gives **0.97755**. For the nonlinear record, 23.40% of the idler power and just 1.65% of the signal power lie inside the nominal \(118\,\mu\mathrm m\) ergoregion. A proposal to detect this partner by switching two contacts must count the ordinary mode-resolved readout already available on this apparatus. [Experiment](https://doi.org/10.1103/PhysRevLett.128.013901) · [Authors’ field maps and analysis scripts](https://doi.org/10.5525/gla.researchdata.1224)

## Replaying the measured observable

A 532 nm laser supplied pump, probe and reference beams. The vortex pump and probe propagated together through 13 cm of graphene-doped methanol. At the output, the reference beam interfered with the field on a camera. The authors recovered complex amplitudes and phases and separated the angular modes numerically. The deposited signal and idler maps, however, are **real-valued arrays averaged over 20 reconstructions**. Their squared values reproduce the authors’ analysis. Individual interferograms, repeated complex quadratures and a signal–idler noise covariance are unavailable in this archive. The thermally mediated nonlinearity of the liquid supplies no calibration of the quantum occupation of an idler. [Experimental methods](https://www.physics.gla.ac.uk/xtremeLight/publications/PRL-SR-Braidotti%282022%29.pdf) · [Dataset description](https://researchdata.gla.ac.uk/1224/2/read_me.txt)

Write \(S=|E_s|^2\) and \(I=|E_i|^2\) for the two reconstructed components. The published reflection coefficient \(R_N\) divides the outer-region Noether charge by the total charge in the output plane,

\[
 R_N=\frac{\sum_{r>118\,\mu{\rm m}}(S-I)}{\sum_{\rm plane}(S-I)}.
\]

The idler enters the charge with a minus sign. A negative integrated core charge therefore gives \(R_N>1\). **This coefficient cannot be used as the intensity gain \(G\) of a single-mode quantum amplifier.** Each row below integrates a different archived pair of \(801\times801\) maps, with the authors’ \(3.375\,\mu\mathrm m\) grid and centered circular mask. Percentages use the whole imaged field as the denominator for that component.

| Probe OAM \(n\) | Pump / probe | \(R_N\) | Integrated \(I/S\) | Signal inside core | Idler inside core |
|---:|---|---:|---:|---:|---:|
| \(2\) | Weak-field reference, 10 / 0.7 mW | 0.97755 | 0.06182 | 2.78% | 10.87% |
| \(2\) | 252 / 8 mW | 1.05459 | 0.24615 | 1.65% | 23.40% |
| \(3\) | 240 / 8 mW | 1.00342 | 0.09019 | 0.24% | 6.16% |
| \(-1\) | 252 / 8 mW | 0.88432 | 0.00350 | 11.53% | 1.05% |

The nonlinear values come from the 8 mW probe records at fixed pump OAM \(\ell=1\). The weak-field reference also changes the pump and probe powers. This comparison replays the measured spatial statistic. The averages alone do not determine a single-shot discrimination probability or the added noise referred to the input.

## Which experiment would test a quantum switch?

Here the signal and idler are two output modes of **one** pumped forward interaction. Reversing the probe through the cell changes its direction relative to the pump and the designed mode matching. A two-stage experiment would have to route both orders through two identified forward ports, keep the pumps and spatial modes matched at either arrival time, and specify which partner outputs the two receivers collect. One early photonic switch used symmetric loops to traverse both polarization gates in the same direction on either order. That geometry establishes a routing precedent. The effect of the active medium and its emitted modes on order coherence would still need measurement. [Same-direction optical switch](https://pmc.ncbi.nlm.nih.gov/articles/PMC4918346/) · [Thermal-idler model and dose assumptions](../../03-models/rotational-superradiance.md)

With only a signal output and a vacuum input, even an ideal measurement of its mean added occupation \(m\) can leave two thermal hypotheses indistinguishable. A phase-insensitive amplifier with gain \(G\) gives \(m=(G-1)(n_A+1)\), and an attenuator of transmissivity \(T\) gives \(m=(1-T)n_L\). For \(m\ge G-1\) both can produce the same thermal output with different bath occupations. Varying a calibrated signal input measures the gain slope, and collecting repeated joint output quadratures tests the correlations. The linked experiments demonstrate complementary parts of those measurements. [Ordinary gain and phase on a rotating conductor](rotating-conductor-data.md) · [Signal–idler covariance records in an engineered amplifier](amplifier-covariance-data.md)

## Source data and reproduction

The [52 annular sums](penrose-partner-annuli.csv) are our aggregation of four original MATLAB files from Braidotti, Prizia, Maitland, Marino, Prain, Starshynov, Westerberg, Wright and Faccio, University of Glasgow (2021), distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Each row records the number of pixels and the sums of the squared signal and idler maps inside one successive annulus. The common pixel-area factor cancels from every reported ratio. The final radius covers the full image.

Run the [Python checker](check_penrose_partner_data.py) to reproduce the table offline with the standard library. Passing `--archive data.zip` verifies the original archive and its four MATLAB member hashes and recomputes all 52 rows using NumPy and SciPy. The source archive SHA-256 is `613271acaac60f5c67ceb7c81600a8d53a69fa3fdfb270176d2bcd1a6fb44412`. The shipped CSV SHA-256 is `6cc34e2d68ce0178f5b2fee01df4b0fa7289b0eeca7a6e5829a09c8899f00cee`. [Original archive](https://researchdata.gla.ac.uk/1224/1/data.zip)
