# Signal–idler correlations at an ordinary microwave receiver

A receiver that records both output frequencies can detect a pump-dependent correlation directly. In 300,000 simultaneous four-quadrature measurements per condition, the normalized magnitude of the signal–idler pair correlation was **0.01291 with the pump on and 0.00143 with it off**. These records come from a superconducting traveling-wave parametric amplifier driven by an applied microwave pump. The experiment uses fixed-order propagation. It provides an ordinary measurement to include when both output modes of a proposed sensor are accessible. The rotating-conductor and optical Penrose experiments use different physical sources of gain. [Microwave experiment, Fig. 5](https://arxiv.org/html/2605.05830v2#S3.F5) · [Raw microwave data](https://doi.org/10.5281/zenodo.19701770) · [Rotating conductor](rotating-conductor-data.md) · [Photon-fluid experiment](penrose-partner-data.md)

## What the receiver observed

Chatterjee and colleagues used a 7.705 GHz pump. The signal and idler frequencies were 3.8215 and 3.8835 GHz. Each record contains the in-phase and quadrature components of both modes, integrated for 10 μs. The archive has eight million records per pump condition. This replay uses the first 300,000 consecutive indices from each condition. The two conditions were acquired separately. Each prefix contains three seconds of integration, exclusive of acquisition overhead. [2026 preprint](https://arxiv.org/html/2605.05830v2) · [Figure 5 dataset description](https://zenodo.org/records/19701770)

| Pump | \(I_1,I_2\) | \(I_1,Q_2\) | \(Q_1,I_2\) | \(Q_1,Q_2\) | Pair magnitude |
|---|---:|---:|---:|---:|---:|
| Off | −0.00040 | −0.00113 | −0.00014 | +0.00217 | 0.00143 |
| On | +0.00883 | −0.01113 | −0.00597 | −0.01052 | 0.01291 |

The first four columns give Pearson correlations in the instrument's native quadrature axes. For the last column, let \(z_j=(I_j-\bar I_j)+i(Q_j-\bar Q_j)\) and average within a single acquisition. The statistic

\[
\frac{|\langle z_1z_2\rangle|}
{\sqrt{\langle|z_1|^2\rangle\langle|z_2|^2\rangle}}
\]

is invariant under fixed phase rotations and positive overall gain rescaling of either mode. Taking a magnitude gives a positive finite-sample background even for uncorrelated modes. The measured off-state value supplies a baseline under the separate pump-off acquisition.

In three successive blocks of 100,000 records, the pair magnitudes were **0.01251, 0.01428, 0.01198** with the pump on and **0.00290, 0.00078, 0.00172** with it off. The largest absolute lag-one Pearson correlation of any individual quadrature was 0.00443 across the two prefixes (rounded up). These diagnostics describe short-time repeatability. Longer-time gain drift, dependence in products of quadratures, and variability across independent runs would enter a confidence interval or shot-count forecast. The reported block ranges are descriptive. [Exact block moments](amplifier-covariance-moments.csv) · [Replay](check_amplifier_covariance_data.py)

## Where calibration enters

The deposited samples use Presto full-scale digitizer units. The authors referenced the measurements to the amplifier output using a separate shot-noise tunnel-junction calibration and pump-off noise subtraction. Their gains for the two frequencies were 61.1 and 62.0 dB, with a reported 1 dB uncertainty. Assessing squeezing relative to vacuum, photon occupation or entanglement requires the reference-plane calibration and its uncertainties. The correlations above describe detection-chain outputs. Transferring them to a thermal rotor would require measurements of that rotor's input noise, coupling and accessible outputs. An earlier peer-reviewed experiment with a calibrated traveling-wave amplifier reported 1.5–2.1 dB collective squeezing below vacuum and released its quadrature and noise-calibration data. [Calibration, Appendix D](https://arxiv.org/html/2605.05830v2#A4) · [Esposito et al., 2022](https://doi.org/10.1103/PhysRevLett.128.153603) · [Earlier raw data](https://doi.org/10.5281/zenodo.5217997) · [Rotational-sensing comparison](../../03-models/rotational-superradiance.md)

## Reproduce the calculation

Run `python check_amplifier_covariance_data.py` for the offline replay. The six CSV rows retain exact integer sums for \(X=2^{90}x\), with \(x\) an original binary64 digitizer sample. The table includes all ten distinct \(\sum X_aX_b\), the four sums, four within-block lag-one product sums and their endpoint samples. This preserves the first and second moments of each block exactly and allows adjacent blocks to be pooled before centering.

Run `python check_amplifier_covariance_data.py --verify-source` for an independent reconstruction from Zenodo. It requests eight byte ranges of 2,400,301 bytes each, verifies HTTP offsets, ZIP member names, array headers and SHA-256 digests, then compares every integer in the CSV. The script records all eight starting offsets and digests. The repository lists MD5 `e5d2a760caec73d68dff473df52d25ff` for the complete 512,001,966-byte file. The range check covers the selected prefixes. Chatterjee, Darvehi, Orsi and Esposito released the source data under CC BY 4.0. [Fig. 5 archive and license](https://zenodo.org/records/19701770)
