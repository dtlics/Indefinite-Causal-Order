# Finding which frequency band lost a partner

A two-mode pair source can reveal that a quantum was lost without telling us where in its spectrum the loss occurred. Suppose one of 64 frequency bands has 4% extra attenuation. With 90% interference visibility and 80% throughput, a switch with a fixed program of parity masks can locate the band with at least **90.027% success in 992 broadband specimens**. A conventional receiver granted all 128 final modes and arbitrary collective measurements needs **at least 2,330 specimens for 90%**. A 1,000-specimen test also permits a completely healthy source. These are fixed-bandwidth model results. They count complete broadband acquisitions, each illuminating or collecting every band.

## Which band is anomalous?

In each independent specimen, band \(j\) contains two private thermal modes of mean occupation \(n\) each, followed by a known two-mode squeezer of strength \(r\). The marginal mean after squeezing is \(m=n+(2n+1)\sinh^2r\). The outgoing arm of one unknown band \(J\) suffers pure loss of fraction \(\ell\) after squeezing. All other bands are lossless. \(J\) is fixed across specimens. Unobserved environments are fresh and the order routes have the same action on each given loss history. The ordinary endpoint experiment collects one side of each source interval. It may keep the complete final multimode state and measure specimens jointly. Its inputs cannot be replaced or tagged before reading the outputs. Instruments with both boundary records can measure each number difference directly. [Single-band model, experimental precedents and endpoint controls](horizon-partner-loss.md)

The second device applies the joint parity of both modes in every band selected by a classical mask \(S\). Pair creation in all bands commutes with this operator. In the selected anomalous band, each lost quantum reverses the order phase. Thus a mask query gives a noisy indication of whether \(J\in S\). The probability of an odd loss in that band is \(p=\ell m/(1+2\ell m)\); incident thermal parities do not enter a *fixed-mask* read. Let \(\eta\) be independent flagged survival and \(v\) the calibrated visibility of the entire mask. Conditional on a registered outcome its dark probability is

\[
t_0=(1-v)/2\quad(J\notin S),\qquad
t_1=t_0+vp\quad(J\in S).
\]

This gives a binary-input channel \(W\) with outputs dark, bright and erased. Its columns are \((\eta t_x,\eta(1-t_x),1-\eta)\). The parameters used below are \(n=1,\ \cosh(2r)=2,\ \ell=0.04,\ \eta=0.80,\ v=0.90\). Then \(m=2.5,\ p=1/12,\ t_0=0.05,\ t_1=0.125\).

## An explicit randomized acquisition and decoder

Give each of the \(K\) candidate bands a string of \(M\) independently generated fair bits. In acquisition \(i\), select exactly the bands whose \(i\)th bit is one. The mask pattern is recorded by the receiver. After the last exposure, return the band whose string maximizes the product of the \(M\) observed likelihoods, with symmetric tie breaking. The physical mask choices and decoder require \(O(MK)\) classical operations. No coherent register of band labels is needed. Private randomization is part of this protocol, and its averaged error probability is the same for each true band.

For \(0<\rho\le1\), define

\[
Z_\rho=\sum_y
\left[\tfrac12 W(y|0)^{1/(1+\rho)}
     +\tfrac12 W(y|1)^{1/(1+\rho)}\right]^{1+\rho}.
\]

The random-code error is at most \((K-1)^\rho Z_\rho^M\). To see this, on a decoding error at least one rival likelihood is at least the true one. Bound the error indicator by the \(\rho\)th power of the sum over rivals of their likelihood ratios to the power \(1/(1+\rho)\). Given the true codeword and output, concavity bounds the mean over the rival words. Averaging the remaining product over the independent true bits and summing over outputs gives the expression above. This is Gallager's classical coding bound used here to design the sensing measurements. [Gallager's original derivation](https://web.mit.edu/6.441/www/reading/IT-V11-N1.pdf)

For \(K=64,\ M=1720,\rho=0.75\), the error bound is \(0.097509\). One need not assume an anomaly is present. First use 235 all-band masks and diagnose a loss only if at least 16 registered dark outcomes occur. The dark probability per attempt is \(0.04\) on a healthy source and \(0.10\) on an anomalous one. This first stage has 2.81% false alarms and detects 96.49% of the anomalies. If it passes, use 1,900 independent coded acquisitions, with error at most 5.521% conditional on reaching that stage. The complete protocol identifies every anomaly with probability above 91.16% and correctly returns “healthy” with probability above 97.19%. Its worst-case cost is 2,135 specimens. Merely reporting that some band was lossy takes fewer specimens than identifying it.

A sharper construction uses precomputed masks of exactly 32 bands and a decoder that gives integer scores to dark and bright outcomes. Each band appears in exactly half of the 992 exposures. Its finite maximum-error bound is 9.9728%; 1,202 exposures reduce that bound below 5%. For 256 bands, 1,260 exposures suffice for 90%. For the healthy-or-localize task on 64 bands, a 1,000-row schedule rejects the anomaly hypothesis when fewer than 49 dark results occur, then computes the location from the same records. Correct classification is at least 91.19% for a healthy source and 90.03% for every anomalous location. The reproducible certificates include every mask, score, erasure and tie. [Fixed schedules and decoders](../supporting/analogue/frequency-loss-decoder.md)

## How much can all the ordinary output modes reveal?

Write \(\rho_\ell,\rho_0\) for the outgoing pair states in the anomalous and normal bands. The reference specimen with every band normal is \(\rho_0^{\otimes K}\); replacing a single factor costs \(D=D(\rho_\ell\|\rho_0)\) in quantum relative entropy. \(D=0.00146791806943\) nats here. After \(M\) specimens with the same unknown \(J\), the relative entropy to the all-normal product is \(MD\). This grants all final pair coherences and any cross-band measurement.

To reach success \(p_*\) for every band, symmetrize its decoder by a random permutation. Under the all-normal reference, the chance of reporting any designated band is at most \(1/K\); allowing a “healthy” outcome preserves the inequality. Under the hypothesis that it is that band, its reporting probability is at least \(p_*\). Binary data processing gives

\[
M\ge\frac{d(p_*\|1/K)}{D},\qquad
d(a\|b)=a\log(a/b)+(1-a)\log[(1-a)/(1-b)] .
\]

For \(K=64,\ p_*=0.9\) this requires at least **2,330** specimens. The lower bound applies to both the location-only and the healthy-or-localize tasks. An ordinary construction also identifies the band with the smallest empirical mean outgoing count. Each band is thermal with mean either \(m\) or \((1-\ell)m\). Let

\[
B=\left[\sqrt{(1+m)(1+(1-\ell)m)}-m\sqrt{1-\ell}\right]^{-1}.
\]

This is the single-count Hellinger affinity. For each incorrect band the likelihood comparison involves one normal and one lossy geometric law in opposite order. Markov's inequality for the square root of its likelihood ratio and a union bound give error at most \((K-1)B^{2M}\). In the weak-loss regime at fixed positive \(n,r\), \(D=\Theta(\ell^2)\) and \(1-B=\Theta(\ell^2)\). Thus the optimal endpoint location cost has order \(\log K/\ell^2\) at fixed target error.

At ideal order visibility, only a mask containing the true band can produce a dark click. Each dark result eliminates candidates excluded from that mask. The random masks give \(O(\log K/(\eta p))=O(\log K/(\eta\ell))\) acquisitions. For instance, at \(\rho=1\) the random-code exponent per specimen is \(-\log[1-\eta(1-\sqrt{1-p})/2]\). A fixed dark background from imperfect visibility restores quadratic weak-loss scaling in this binary readout. Fixed \(n,r\) also mean the total population and source power per specimen grow with \(K\). A freely retunable source that concentrates the whole budget into suspected bands is a different experiment.

## Background across the band changes the cost

If each nominal band also loses photons, dark results in a large subset have many possible causes. For a fixed nonzero background loss and fixed excess loss, locating a single anomalous band with **one control bit per classically selected subset** requires \(\Theta(K)\) captures with adaptive subsets, or \(\Theta(K\log K)\) with subsets committed in advance. Both orders are attainable for fixed confidence. In a separate 1,024-band example with baseline loss 0.5% and anomalous loss 2.5%, the adaptive requirement is at least 167,804 attempts and a concrete protocol succeeds within 1,064,989. Those counts use \(n=r=0.5\), rather than the brighter 64-band example above. The linear lower bound does not extend to every use of a coherent address port. [Proof and example with positive background](../supporting/lossy-band/background-pooling.md)

For a genuinely coherent bank of phase controls, unknown incoming parities can dephase the superposition of masks. With a mandatory source and ideal interference, the coherent-address optimum at fixed success scales as \(\Theta([1+\log K/(1+\log(1/q))]/p)\), where \(q\) is the less likely incoming parity and \(p\) is the anomalous band's odd-loss probability. Fixing a nonzero thermal parity uncertainty preserves the logarithmic dependence on bandwidth. Allowing that uncertainty to shrink with bandwidth changes it. This is a result for the address interface, including its initialization; releasing the ordinary output fields or the reservoir opens stronger conventional measurements. [Coherent addressing, thermal masking and bypass controls](../supporting/analogue/frequency-parity-address.md)

## What a programmable collective contact costs

The two phase settings within each selected pair need to be calibrated jointly. A signal rotation of \(0.97\pi\) and partner rotation of \(1.03\pi\) leave lossless pair creation exactly invisible because the two errors cancel in their sum. A residual sum error accumulates across selected pairs. In the 64-band model, a common sum error of \(0.0075\pi\) still permits an explicit randomized 2,189-specimen test with 90% success, under the same endpoint lower bound of 2,330. This calculation charges both the phase-induced loss of contrast and the background counts. [Exact phase-tolerance calculation](../supporting/analogue/phase-calibration.md)

An optical phase of \(\pi\) on each selected frequency mode implements its number parity on arbitrary photon-number states in the lossless limit. Optical frequency-bin experiments have demonstrated line-by-line phase programming; a six-channel integrated pulse shaper reported about 6 dB on-chip insertion loss. A photon-by-photon beamsplitter in front of hot, populated bands cannot route the entire specimen in one common superposition of orders. The visibility and throughput used above have to be measured for a whole many-mode packet. In stored two-cavity experiments, one ancilla selected individual or joint parities, with different durations for each setting. These precedents establish ingredients for the test. The full 64-band operation remains a device requirement. [Optical frequency-bin programming](https://doi.org/10.1038/nature22986) · [Six-channel pulse shaper](https://doi.org/10.1103/kvcq-4zqc) · [Two-cavity Ramsey parity, Supplement Fig. S8](https://arxiv.org/pdf/1601.05505#page=14)

Microwave frequency-comb experiments have measured quadratures across dozens of bands simultaneously. Those observations give an ordinary broadband comparator; correlated comb modes require their measured covariance rather than the independent-pair model here. The acoustic-horizon experiment obtained a spectrum by combining spatial correlations across condensate realizations. Establishing a paired frequency grid and identifying uncollected loss channels would be prerequisites for using this location test on a horizon analogue. [Microwave frequency comb](https://doi.org/10.1103/PhysRevLett.134.183602) · [Acoustic-horizon spectrum](https://doi.org/10.1038/s41586-019-1241-0) · [Reproduce the finite comparison](check_locating_partner_loss.py)
