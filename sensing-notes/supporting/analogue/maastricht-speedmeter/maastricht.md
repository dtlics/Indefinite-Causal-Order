# A measured velocity response from an independent optical apparatus

The Maastricht table-top EPR speedmeter measured how a triangular optical cavity responded to a sinusoidal displacement of its end mirror. Its two polarization modes have different measured bandwidths, approximately 5.5 MHz and 0.975 MHz. The receiver subtracted the demodulated, gain-matched reflection signals to extract a response proportional to mirror velocity at low frequencies. Kranzhoff and colleagues swept a piezoelectric actuator from 15 to 500 kHz. The experiment establishes the classical differential transfer function of an EPR speedmeter. It did not measure cancellation of quantum radiation-pressure noise or make a comparison with a quantum switch. [Published experiment](https://doi.org/10.1103/r8tx-xd6n)

I obtained **a frequency exponent of 0.984** for the magnitude of the normalized differential response over 15–300 kHz, with median phase **93.4°**. A response proportional to velocity under sinusoidal displacement has exponent one and a quarter-period phase shift. The authors report degraded response and coherence above 300 kHz, which motivates this upper endpoint. The original sweep reaches 500 kHz and contains dips associated with the actuator. The regressions below are descriptive fits of frequency-sweep data. [Public data and author analysis](https://doi.org/10.5281/zenodo.16880848)

| Frequency band | Samples | Exponent before smoothing | Exponent with author smoothing | Smoothed log–log R² | Median smoothed phase |
|---|---:|---:|---:|---:|---:|
| 15–100 kHz | 511 | 1.1442 | 1.1577 | 0.8229 | 95.8° |
| 15–300 kHz | 760 | 0.9633 | 0.9840 | 0.9058 | 93.4° |
| 100–300 kHz | 249 | 0.9444 | 0.9631 | 0.9326 | 85.5° |
| 15–500 kHz | 1,010 | 0.9195 | 0.9434 | 0.9062 | 89.2° |

Both original analyzer exports have 512 rows, 50 mV peak-to-peak drive, and a 1 s averaging setting with at least 100 cycles. The analysis selects low-sweep frequencies strictly below 100 kHz and high-sweep frequencies strictly above it. This leaves 1,010 frequency rows. Convert dB and degrees to complex voltage gains \(H_p,H_s\), then fit a single real gain \(\alpha=\mathrm{Re}\sum H_p^* H_s/\sum |H_s|^2=-0.360837176217\). Form \(R=(H_p-\alpha H_s)/[(H_p+\alpha H_s)/2]\). The archived MATLAB function applies a trailing seven-sample moving mean to the real and imaginary parts of this residual and sets the first six points to the first complete mean. Although the script contains a comment about Savitzky–Golay filtering, its executed smoothing code takes this moving mean. The table fits an unweighted line to \(\log|R|\) versus \(\log f\). Near 50, 100 and 200 kHz, the measured smoothed magnitudes are 0.09123, 0.17627 and 0.32052. The original MATLAB additionally plots modeled transfer functions using an external toolbox. [Original MATLAB script](https://zenodo.org/api/records/16880848/files/Speed_paper.m/content)

The two original instrument files are reproduced byte-for-byte under the source record’s CC BY 4.0 license. Data creator Luise Kranzhoff, Maastricht University, 2025. The checker uses only the Python standard library and verifies the file hashes before analysis. It accepts an optional `--download` flag to retrieve missing files from Zenodo. [Low-frequency CSV](https://zenodo.org/api/records/16880848/files/2025-05-20_TFboth-50m-avg1s100cyc-new_Traces.csv/content) · [High-frequency CSV](https://zenodo.org/api/records/16880848/files/2025-05-20_TFp+s-50m-avg1s100cyc-hf_Traces.csv/content) · [Verification code](verify_maastricht.py) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

| Source file | SHA-256 |
|---|---|
| Low-frequency CSV | `9c22e720198eb653b9c7844962bf14df31ce03799a5a57661d9415fccbdf6dee` |
| High-frequency CSV | `2802009d7384a0821472f55c0bf71e39ed2704c167ab50a6f03f3efefe8e9f4a` |
| Original MATLAB script | `6628c052ebb373144eada5fb8c45a4c8060bf2e1c877478db1912690cdc0ee09` |
