# A spin axis that persists across measurements favors a collective ordinary receiver

When the same sample orientation and precession phase persist, an ordinary receiver can detect a line anywhere in a continuous 32:1 band with **at least 95% power and zero false alarms in 36 pairs**. It uses 72 ordinary point contacts, scheduled within one period of the lowest candidate frequency. The ideal pairwise switched detector that keeps only its alarm bit needs **at least 41 pairs** at the same guaranteed power and zero false alarms. With quantum measurements on blocks of at most 12 contacts the ordinary strategy still needs only **40 pairs**. This example isolates the effect of sharing a stable orientation across runs. A collective readout of the route, target and Bell reference reaches at least 95.007% in 34 pairs. Refined bounds also give 34 pairs for an ordinary collective readout with the same timing. [Joint measurements at 34 pairs](retaining-director-outputs.md) [Single-pair sensing model](../../01-waveforms/precessing-noise-director.md)

## What an ordinary contact stores

Prepare the incident probe spin maximally entangled with a reference. In the four-dimensional returned Bell space, write \(|I\rangle\) for the unchanged Bell state and \(|x\rangle,|y\rangle,|z\rangle\) for the orthonormal Pauli-rotated states, using normalized operator vectorization. At axis \(\mathbf n\) and polarity \(\epsilon\), the result is \(\sqrt{1-q}|I\rangle-i\epsilon\sqrt q|\mathbf n\rangle\), with \(|\mathbf n\rangle=\sum_j n_j|j\rangle\). Project onto the latter three-dimensional subspace. This succeeds with probability \(q=3/4\) and leaves a pure direction state. Its density matrix is independent of the local field polarity. Count each incident contact, including every failed projection. This works for arbitrary classical polarity correlations independent of the remaining experiment.

Under the quiet hypothesis all retained states are identical, even with a completely unknown quiet axis. Their joint state is totally symmetric under permutations. An ordinary receiver that projects onto the complement of the totally symmetric subspace thus has exactly zero false alarms. Such collective comparison of unknown pure states has a quantum-information precedent. [Jex, Andersson and Chefles on comparing many quantum states](https://doi.org/10.1080/09500340408238064)

## A finite acquisition window

Choose each contact time independently and uniformly in one period of the slowest candidate, then sort the timestamps for acquisition. The collective measurement is invariant under reordering. For a fixed precession axis, frequency and initial phase, the averaged retained state of a contact is \(\rho=\mathbb E_t|\mathbf n(t)\rangle\langle\mathbf n(t)|\). Because the time choices are independent, tracing over the recorded timestamps leaves \(\rho^{\otimes m}\) after \(m\) successes. For a blockwise implementation, preassign random contact times independently to each block and keep the corresponding block labels. Alternatively, acquire each block during its own full period when wall time permits. A blockwise readout limits joint measurement size; asynchronous grouping within one period can still require storage for more than one block.

Let \(s=\sin^2\beta=1/16,\ z=1-s,\ r=\omega/\omega_0\ge1\). In coordinates aligned with the unknown precession axis, \(\rho_{zz}=z\). The cross-block norm between \(z\) and the transverse plane is at most \(\sqrt{sz}/\pi\), since \(|\mathbb E_t e^{i\omega t}|=|\sin(\pi r)/(\pi r)|\le1/\pi\). The transverse-block norm is at most \(b=(s/2)(1+1/(2\pi))\) by the same argument at twice the frequency. The largest eigenvalue of \(\rho\) is therefore between \(z\) and
\[
 z+\frac{sz}{\pi^2(z-b)} < L=0.94409.
\]
This bound grants arbitrary azimuth and holds throughout the full frequency band.

If \(\lambda_i\) are the eigenvalues of \(\rho\), the probability of a symmetric outcome is \(\sum_{a+b+c=m}\lambda_1^a\lambda_2^b\lambda_3^c\), by taking the trace in the symmetric occupation basis. It is at most \(h_m(L,1-L)=\sum_{j=0}^m L^{m-j}(1-L)^j\). Indeed, merging the two smaller eigenvalues increases this polynomial, and \(h_m(x,1-x)\) increases on \(x\ge1/2\). The latter follows by integrating \((m+1)[tx+(1-t)(1-x)]^m\) from \(t=0\) to 1 and pairing \(t\) with \(1-t\). Averaging over \(m\sim{\rm Binomial}(n,q)\) bounds the miss probability for a block of \(n\) paid contacts by
\[
 E(n)=\frac{L(1-q+qL)^n-(1-L)[1-q+q(1-L)]^n}{2L-1}.
\]
At \(n=72\), \(E(n)<0.04865\). Six blocks of 12 contacts and a final block of eight have combined miss probability \(E(12)^6E(8)<0.04981\). All conclusions concern ideal ordinary spin readout and memories. The observed spin labels need only remain coherent until their collective measurement.

## Which switched statistic is compared?

The reference strategy uses a separate balanced switch at each pair, with an ideal binary alarm whose probability is \(q^2t\). Here \(t=1-(1-s+s\cos\omega\Delta)^2\). It can choose any lag \(\Delta\), with arbitrary randomization and feedback from completed binary records, and declare detection on the first alarm. Before its first alarm all its recorded bits are identical. A randomized schedule of the lags for that branch can therefore be chosen in advance. Zero false alarms exclude declaring success at the end of an all-quiet branch.

Use the prior \(2(33-j)/(32\cdot33)\) on the 32 harmonics \(j\omega_0\). At every lag the average \(t\) under this prior is at most \(G=(2s-3s^2/2)(33/32)\) by nonnegativity of the Fejér kernel. Also \(0\le t\le T=4s(1-s)\). Concavity gives \(\log(1-q^2t)\ge(t/T)\log(1-q^2T)\). Jensen's inequality then lower-bounds prior-average misses for \(N\) such pairs by \((1-q^2T)^{NG/T}\), regardless of the schedule. At 40 pairs this exceeds **0.05158**, so some frequency in the band fails the 95% criterion. The statement compares two actual ways of processing repeated contacts and does not bound a fully collective coherent-order receiver. [Exact finite-sample verification](check_persistent_director.py)
