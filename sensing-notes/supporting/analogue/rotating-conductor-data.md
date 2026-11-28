# Direct sensing of a superradiant rotor

A conventional lock-in receiver distinguishes the two rotation directions of an electromagnetic black-hole analogue at a single carrier frequency. At **1,181.043 Hz**, the 2025 Cromb experiment recorded **10.40 times the voltage amplitude and a 50.25° phase difference** on reversing a rotor spinning at 666.667 Hz. This gives a measured ordinary comparison for proposals to sense rotational superradiance. A probability of classifying an unknown direction on one trial would also require the distribution of repeat measurements. [Cromb et al., *Science Advances*](https://doi.org/10.1126/sciadv.adz4595) · [Southampton data deposit](https://doi.org/10.5258/SOTON/D3676)

## One receiver at a fixed frequency

Three coil circuits, driven with phases separated by 120°, produced a rotating quadrupole field around one aluminium cylinder. Its radius was 20 mm and the coil radius was 21 mm. With field azimuthal index (m=2), the corotating component extracts rotational energy when (f-2F<0). The experiment drove all three circuits and measured complex output voltages against the applied reference with lock-in amplifiers. It recorded two outputs at a time and repeated runs to cover the third. The P2 circuit alone gives the following results. [Apparatus, Table 1, and stable-regime methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC12588278/)

| Rotor setting | P2 voltage at 1,181.043 Hz (RMS) | Recorded P2 phase |
|---|---:|---:|
| Corotating, +666.667 Hz | 0.207690 V | +51.2706° |
| Counterrotating, −666.667 Hz | 0.0199673 V | +1.0164° |
| Cylinder removed | 0.0884631 V | −53.4876° |

These are observations from the high-resistance runs. The checker picks the carrier sample closest to the paper's 1,181 Hz and the matched rotor speed closest to (2000/3) Hz in both files. The archive stores speed *magnitudes* in the negative-rotation file. The ratio and phase difference compare the two measurements at the **same** carrier. The source already incorporates the published instrument attenuation correction. [Native sweep checker](check_rotating_conductor_data.py) · [Authors’ file guide](https://eprints.soton.ac.uk/id/eprint/505049/2/README.txt)

Scanning the carrier answers a different question. At +700 Hz rotor speed, the largest sampled P2 voltage is 1.63123 V at 1,223.520 Hz. With the cylinder removed it is 0.0918574 V at 1,160.362 Hz. Their ratio is **17.7583**. Figure 3A reports **17.6** and a no-cylinder peak of 0.0916 V. We used the maxima on the archived 250-point frequency grids. The small difference from the published values is unresolved. These resonant circuit voltages depend on the readout impedance and transfer function. Inferring a travelling-mode photon gain (G) from them would require a calibrated input-output mode and power normalization. [Published Fig. 3A](https://pmc.ncbi.nlm.nih.gov/articles/PMC12588278/#F3) · [Native sweep checker](check_rotating_conductor_data.py)

## A noise-seeded instability

The lower-resistance, open-loop experiment disconnected the external signal drive. The three-channel oscilloscope and a motor-speed record captured the rise of a narrow-band signal, slowing of the rotor and eventual decay. The authors identify background circuit noise as the seed. The source `T0050ALL.CSV` contains 125,000 oscilloscope samples at 12.5 kHz. [Published Fig. 4 and methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC12588278/#F4)

We divided the trace into non-overlapping 80-ms Hann windows and integrated the spectrum from 1,100 to 1,250 Hz. On channel 1 the fitted log-amplitude slopes were **2.00 s⁻¹** in the 7.00–7.80 s interval and **4.99 s⁻¹** in the 8.16–8.56 s interval, timed from the first sample. We chose these windows after inspecting the trace. The fits used 11 and 5 window midpoints, with respective (R^2) values 0.9976 and 0.9920. On channel 3 the inferred sinusoidal peak amplitude reached **4.112 V** at 8.76 s. The initial and late median band amplitudes were 20.7 and 22.1 mV. The authors used a filtered Hilbert envelope and smoothing for the published figure. [Independent time-trace checker](rotating-conductor-data/check_time_trace.py) · [Authors’ processing description](https://pmc.ncbi.nlm.nih.gov/articles/PMC12588278/)

Establishing quantum-limited phase-insensitive gain requires an added-noise measurement calibrated in field quanta. Rotor direction, induced resistance and growth of the circuit voltage can all be read with the electrical terminals already present. Testing an advantage for two coherently ordered gain elements would require two routable interactions, a surviving order control and a model for the noise modes, including their occupations and any shared correlations. Those noise parameters remain unmeasured in these records. [Quantum limits for phase-preserving amplifiers](https://doi.org/10.1103/PhysRevA.86.063802) · [Gain and loss as a finite quantum sensing task](../../03-models/rotational-superradiance.md)

## Earlier direct readouts

In 2024 Braidotti and colleagues placed a single aluminium cylinder in the gap of a linearly driven ferrite toroid. The two helicities contributed at (f-F) and (f+F), so reversing (F) exchanges the terms of the scalar response. Their ordinary readout fitted the driven complex voltage across a capacitor against a rotor-removed baseline. Negative *rotor-induced* resistance reached 6 reported standard deviations at a circuit resonance of 107 Hz and 75 at 335 Hz. The unpowered circuit noise gave insufficient signal to measure the rotor response. The Glasgow data DOI printed in the paper returned HTTP 404 at this check, so these values come from the article. [Braidotti et al., Fig. 2 and Methods](https://pmc.ncbi.nlm.nih.gov/articles/PMC11211504/) · [Cited Glasgow record](https://doi.org/10.5525/gla.researchdata.1457)

The 2020 acoustic experiment used sixteen phased loudspeakers to drive a 60 Hz orbital-angular-momentum mode through rotating foam. Two co-rotating microphones, 2 cm apart, gave simultaneous covered and uncovered readouts. For ℓ = 4 the crossover was 15 revolutions per second. In the authors' Figure 4 source CSV the 30 Hz row lists normalized amplitudes **1.5175** with foam and **1.1377** without, a ratio of **1.33383**. The separate run-to-run standard deviations were 0.1784 and 0.1403 across seven records. The archived values are amplitudes. A confidence interval on their paired ratio would need the cross-microphone covariance. [Cromb et al., *Nature Physics*](https://doi.org/10.1038/s41567-020-0944-3) · [Original Fig. 4 CSV](https://static-content.springer.com/esm/art%3A10.1038%2Fs41567-020-0944-3/MediaObjects/41567_2020_944_MOESM4_ESM.csv)

## Data and reproduction

The two bundled tables derive from the measurements deposited by M. Cromb, M. C. Braidotti, A. Vinante, D. Faccio and H. Ulbricht under Creative Commons Attribution 4.0. The P2 table retains the two 250-point voltage sweeps and the fixed-carrier phase and amplitude readings. The scope table retains the band amplitudes from 125 consecutive windows. Run `python check_rotating_conductor_data.py` here for the lock-in result, then `python rotating-conductor-data/check_time_trace.py` for the oscilloscope result. Both use the packaged tables offline. To reproduce the tables from the original 2,942,864-byte Southampton ZIP, pass `--archive PATH_TO_ZIP` to each command. The sweep checker also supports `--verify-hdf5` to validate the numeric array layout with `h5py`. [P2 table](rotating-conductor-data/p2-measurements.csv) · [Scope table](rotating-conductor-data/scope-band.csv) · [Original ZIP](https://eprints.soton.ac.uk/id/eprint/505049/1/Data_repository-1.zip) · [Registered licence and metadata](https://api.datacite.org/dois/10.5258/SOTON/D3676) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)

| Input | SHA-256 |
|---|---|
| Southampton ZIP | `4d78c498371d77e6abf89692676285e7d193d58d8ac5db7ea35c677c53160658` |
| `HR150_NC.nc` | `599d02be1e2c78ee7d3393a0aa416fb9e91e4af5305c3db873b9a2db445885b3` |
| `HR150_pos.nc` | `12a2ae887a013f8641d20af2de21fcdeaef9ce48e7afe42a94386ce79ccb4b62` |
| `HR150_neg.nc` | `ee4fce3c2efbf2e166cb7069d753e7e038277c1b51e1de3bf9b2d3749edb0d54` |
| `T0050ALL.CSV` | `4ce048b22909ad3a24f68d16137556a7a5066cd535cd124960a31e4a9a73c3bd` |
| Derived P2 table | `c18ee521c77c96e09182992d1794fcf7fc85038dcfc6d398a7cd3986ecad4267` |
| Derived scope table | `6a0be28b6a29a876e02b19e5b4b0288be61b2b8bbeb61372e0f20cfb51238a27` |
| Acoustic Figure 4 CSV, linked above | `c0b8f2354647406146b7a7b755d4c07a8d35ac4efc2f6ac5cd0a1974d67381a8` |
