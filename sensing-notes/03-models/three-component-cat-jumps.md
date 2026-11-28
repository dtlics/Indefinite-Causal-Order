# A lossy cat qutrit as a clock-direction sensor

A cavity that loses photons offers a physical version of the three-state cyclic jump. Kwon et al. observed a superconducting cat qutrit transfer population in the sequence \(0\to2\to1\) under single-photon loss. Its three sectors are the remainders of photon number modulo three. On these sectors a cavity phase rotation by \(2\pi/3\) is exactly the qutrit clock. This suggests sensing the **sign of a fixed-magnitude cavity detuning** in three identical lossy cells. The sign of physical photon loss is already known in both alternatives. [Kwon et al., Figs. 3–5](https://doi.org/10.1038/s41467-026-78631-5)

For a precisely specified, privately encoded interface, an optical calculation gives a finite comparison. At a coherent-state intensity of eight photons and a mean loss parameter of 0.20 per cell, three cyclic orders achieve **at least 59.439%** single-triple success with 90% route survival and 90% visibility. Every definite-order receiver using the same three opaque qutrit slots achieves **at most 59.195%** even with perfect readout. At a bare, phase-referenced cavity, ordinary homodyne detection on one coherent pulse instead has error **below \(6.6\times10^{-7}\)**. These are predictions for specified interfaces. The experiment established the underlying population transfer.

## Exactly what a lost photon does

Write \(\mu=|\alpha|^2\), choose real \(\alpha>0\), and let \(|r;\mu\rangle\) be the normalized projection of \(|\alpha\rangle\) onto photon numbers \(r\bmod3\). The corresponding Poisson weights are

\[
p_r(x)=\tfrac13\{1+2e^{-3x/2}\cos[\sqrt3 x/2-2\pi r/3]\}.
\]

A vacuum attenuator with power transmission \(T\) has loss-count Kraus operators \(K_\ell\). Put \(\nu=T\mu\), \(\lambda=(1-T)\mu\). For **every** input sector and emitted photon count,

\[
K_\ell|r;\mu\rangle=
\sqrt{\Pr[\operatorname{Pois}(\lambda)=\ell]\,
      \frac{p_{r-\ell}(\nu)}{p_r(\mu)}}
\ |r-\ell;\nu\rangle .
\]

This follows by splitting the Fock coefficient of \(n\) incident photons into \(n-\ell\) transmitted and \(\ell\) reflected photons at a beam splitter. The counting record shifts the logical sector coherently, including on a superposition of initial sectors. At finite energy its amplitude depends on that initial sector. The actual sector mean photon number is \(\mu p_{r-1}(\mu)/p_r(\mu)\), so \(\lambda\) is the coherent-input mean loss. Similar cyclic maps for multicomponent cats have been analyzed in bosonic error correction. [Bergmann and van Loock](https://doi.org/10.1103/PhysRevA.94.042332)

Inside each cell, restore the output code radius by \(U|r;\nu\rangle=|r;\mu\rangle\) for all three \(r\). This is a deterministic unitary on the mode. Within each mutually orthogonal residue sector rotate the plane spanned by the two specified vectors. It requires controlled work to replenish energy, but uses no residue measurement, herald or discarded reset flag. An ideal unitary of this form commutes with \(R=\exp(2\pi i\hat n/3)\). A laboratory implementation would have to demonstrate that its drive and ancillas finish independently of the logical sector and visit time.

The physical clock is \(R^s\), where the two equal-prior alternatives have detuning phase \(s\,2\pi/3\), \(s=\pm1\), relative to the same oscillator reference. At the ideal logical level each cell gives \(Z^s X^{-\ell}\), with \(X|r\rangle=|r+1\rangle\). Relabeling \(|r\rangle\mapsto|-r\rangle\) turns the negative-clock alternative into \(Z X^{+\ell}\). Under a single common Haar-distributed encoding this relabeling leaves its distribution unchanged. Thus the [three-call directional test and chronological bound](../02-open-systems/poisson-qutrit-noise.md) apply in the ideal limit. The finite-energy bound below is applied to each hypothesis before this identification.

## Finite-energy guarantee

Compare the real and ideal cell isometries with the same orthogonal environmental count records. Their operator-norm difference is exactly

\[
\delta^2=\max_{r}\sum_{j=0}^{2}p_j(\lambda)
\left[\sqrt{\frac{p_{r-j}(\nu)}{p_r(\mu)}}-1\right]^2 .
\]

Different starting residues have orthogonal outputs at each fixed count, so the squared difference is diagonal. Grouping counts by their residues gives this three-term formula. The inequality \(|3p_r(x)-1|\le2e^{-3x/2}\) also exhibits exponential convergence with code energy. Telescoping three isometries bounds their difference by \(3\delta\), including ancillas, intermediate controls and the specified coherent superposition of three orders. For the latter apply the norm bound on each orthogonal route before recombination. A binary success probability therefore changes by at most \(3\delta\). Independent readout loss and dephasing are contractions.

With \(\lambda=0.20\), the ideal cyclic receiver succeeds with probability 0.61655583. The ideal definite-order ceiling is 0.59192969 rounded upward. The final column includes independent visibility and survival of 0.9 each. Entries are conservatively rounded.

| \(\mu\) | One-cell \(\delta\) | Cyclic success, at least | Definite order, at most | Lossy cyclic, at least |
|---:|---:|---:|---:|---:|
| 4 | \(2.052\times10^{-3}\) | 61.0400% | 59.8086% | 58.8254% |
| 6 | \(1.016\times10^{-4}\) | 61.6251% | 59.2235% | 59.4105% |
| 8 | \(5.346\times10^{-6}\) | 61.6539% | 59.1946% | 59.4394% |
| 12 | \(1.269\times10^{-8}\) | 61.6555% | 59.1930% | 59.4410% |

## What the experiment supplies

The published short-preparation series used a 0.4 μs ramp and a 0.1 μs hold. At mean occupations 0.58, 1.22, 2.20 and 2.61, the reconstructed fidelities to the dressed \(0\)-sector state were 0.90, 0.87, 0.66 and 0.56. A separate steady-state series reached approximately 4.3 photons after a 15 μs ramp and a 0.2 μs hold, with the three sectors approaching an almost equal mixture. The paper reports a bare resonator relaxation time of about 4.5 μs and uses 3.5 μs in a readout-loss fit. The measured states were driven Kerr eigenstates and mixtures. The table assumes ideal projected coherent states and passive vacuum attenuation. It leaves the eight-photon preparation, state-preserving radius restoration and end-to-end route visibility as experimental tests. [Preparation fidelities and relaxation](https://www.nature.com/articles/s41467-026-78631-5#Fig3) · [Measured occupation range](https://www.nature.com/articles/s41467-026-78631-5#Fig5)

The restricted port must accept one logical qutrit per cell, apply the same private encoding for all three cells, and close access to the bare mode, pump controls and escaping light. A drifting local-oscillator phase alone supplies only a one-parameter rotation. It does not supply a private arbitrary qutrit frame. Each named cell must use an independent vacuum bath with the **same escaped temporal mode across its rival visit histories**. Emission that identifies an early or late traversal changes the switch. Matched collection and coherent delays, or coherently triggered stored cells, would require experimental validation. The cost includes several physical photons per logical probe, coherent transport, pump work and the three environments. [Explicit timing-record stress test](../02-open-systems/poisson-qutrit-noise.md)

At an open phase-referenced port, \(|\alpha\rangle\) lies in the same three-dimensional input span. One use returns the coherent states \(|\sqrt{\nu}\exp(\pm2\pi i/3)\rangle\) before radius restoration. A phase-quadrature homodyne threshold has error \(\operatorname{erfc}(\sqrt{3\nu/2})/2\), and the optimal quantum measurement has error \([1-\sqrt{1-\exp(-3\nu)}]/2\). A known unitary restoration can also be undone. For the different task of counting passive loss, ordinary dispersive measurements have directly tracked photon jumps in a superconducting cavity. A physical gain hypothesis would involve stimulated and spontaneous addition and requires a separate channel analysis. [Ordinary photon-jump tracking](https://doi.org/10.1038/nature13436)

The checker reconstructs the Fock loss amplitudes independently, enumerates all three-order Fourier outcomes, and evaluates the access and energy comparisons. [Standard-library verifier](check_three_component_cat_jumps.py)
