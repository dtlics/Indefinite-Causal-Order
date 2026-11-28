# How background loss limits a parity search over frequency bands

Even one anomalous band becomes hard to locate if every nominal band occasionally loses a photon. In the example below, a switched receiver that may choose a new parity subset after every observation needs **at least 167,804 attempts** to find one anomalous band among 1,024 with 90% success. A protocol using only these same observations gives a guaranteed upper bound of **1,064,989 attempts**. Both bounds grow linearly for fixed positive background, fixed contrast and fixed confidence. [Two-mode source and ordinary comparison](../../03-models/locating-partner-loss.md) · [Reproduce the bounds](check_background_pooling.py)

## The observation and an adaptive lower bound

Each attempt prepares a fresh specimen containing all \(K\) bands for the same dwell. A classically selected subset of \(m\) complete signal–partner pairs gives one order-control sign, with independent flagged survival \(\eta\) and calibrated visibility \(v\). Write \(r\) and \(s\) for the mean event parity of a nominal and anomalous band, with \(0<s<r<1\). Conditional on survival, the dark probabilities for a subset excluding or including the anomaly are

\[
p_m=(1-vr^m)/2,\qquad q_m=(1-vs r^{m-1})/2.
\]

Independence multiplies the parity means. For the thermally seeded two-mode source, one-arm loss \(\ell\) and post-squeezing mean occupation \(\bar n\) give mean event parity \(1/(1+2\bar n\ell)\).

Let \(P_j\) be the full transcript when band \(j\) is anomalous. Introduce an all-nominal law \(P_0\) just for the proof. If \(d_m=\eta\,\mathrm{kl}(p_m\|q_m)\) denotes the Bernoulli relative entropy including erasures, a query contributes only for the \(m\) hypotheses within its chosen subset. The relative-entropy chain rule for any adaptive policy with at most \(N\) attempts gives

\[
\frac1K\sum_{j=1}^K D(P_0\|P_j)\le\frac{N}{K}B_K,
\qquad B_K=\max_{1\le m\le K}m d_m.
\]

Choose \(J\) uniformly. Under the reference experiment the probability of guessing \(J\) is \(1/K\); under the alternatives require success at least \(1-\delta>1/K\), averaged over \(J\) or for every location. Data processing for the event of a correct answer proves

\[
N\ge \frac{K\,\mathrm{kl}(1/K\|1-\delta)}{B_K}.
\]

For any fixed positive background, \(B_K\) stays bounded. The inequality \(D\le\chi^2\) gives \(d_m\le\eta v^2(r-s)^2r^{2(m-1)}/(1-v^2s^2)\); large pools dilute the signal exponentially. The count is a hard-budget lower bound. It also applies to expected duration under the all-nominal reference if that duration is capped.

Committing **all masks in advance** costs an additional logarithmic factor. For uniform \(J\), the mutual information per preselected row is at most \((m/K)\eta\,\mathrm{kl}(q_m\|p_m)\), by comparison with the nominal row. Fano's inequality requires total information at least \(\log K-h_2(\delta)-\delta\log(K-1)\) in nats, where \(h_2\) is binary entropy in nats. The maximum of \(m\eta\,\mathrm{kl}(q_m\|p_m)\) is again finite for fixed positive background. Thus any nonadaptive mask schedule needs \(\Omega(K\log K)\) attempts for fixed confidence. Repeated singleton measurements achieve this order. At \(K=1{,}024\), the resulting nonadaptive lower bound is **423,405 attempts**.

## A search that attains the linear dependence

Partition the bands into blocks of width \(b\) and run a knockout tournament. Each match tests both blocks the same number of times and retains the one with larger log likelihood of containing the anomaly. Erasures have zero log-likelihood weight and ties are randomized. A short final block can be padded in post-processing by independently multiplying a retained sign by a sign of mean \(r\) per missing band.

Let \(h_m=1-\eta+\eta[\sqrt{p_m q_m}+\sqrt{(1-p_m)(1-q_m)}]\) be the single-query affinity. If one of two blocks contains the anomaly, exchanging the two hypotheses exchanges the two records. The probability of eliminating that block is at most \(h_b^{2n}/2\) with \(n\) tests per side. At layer \(a=1,2,\ldots\), use \(n_a=\lceil\log(2^{a-1}/\delta_G)/[-2\log h_b]\rceil\). Only the anomalous block can incur a harmful loss at each layer. Its total elimination probability is at most \(\delta_G\), while the number of active blocks approximately halves per layer. Consequently the total cost at fixed \(b,\delta_G\) is \(O(K/b)\).

Within the winning block, repeatedly choose a uniformly random subset of \(l\) labels and finish by maximum likelihood. Two labels give different expected signs on a fraction \(D_l=2l(b-l)/[b(b-1)]\) of these masks. Union-bounding pairwise tests gives error at most \((b-1)[1-D_l(1-h_l)]^n\) after \(n\) masks, uniformly for each true label and averaged over the receiver's randomness. Padding lets the same argument cover a smaller last block. The numerical construction splits the error budget evenly between stages and optimizes the displayed block and final-mask widths.

| Bands | Adaptive attempts necessary | Constructive fixed budget | Tournament block width |
|---:|---:|---:|---:|
| 128 | 20,491 | 139,899 | 32 |
| 1,024 | 167,804 | 1,064,989 | 32 |
| 4,096 | 673,289 | 4,272,699 | 27 |

The values use initial occupation \(1/2\), squeezing parameter \(1/2\), \(\bar n=\cosh(1)-1/2\), nominal loss 0.005, anomalous loss 0.025, \(v=0.90\), and \(\eta=0.80\). The information per query averaged over candidate locations peaks at width 27 in the reference bound. At zero nominal loss, or while \(r^K\) stays bounded away from zero and \(r-s\) stays appreciable, balanced random masks over all bands retain constant pairwise separation and require only \(O(\log K)\) attempts. Every attempt pays for the same full specimen. Converting these counts to time or photon dose requires the repetition time and total pump/probe cost for all bands.

## What coherent addressing changes

A coherently selectable contact \(\sum_x|x\rangle\langle x|\otimes\prod_i\Pi_i^{x_i}\) has a stronger ordinary use. Send the address \(|+\rangle^{\otimes K}\) through it **after** the loss, then apply a Hadamard gate to each address qubit. This reads all \(K\) terminal joint parities in one capture. An unknown initial parity masks the event history, but the final parity bias itself can depend on loss. For one-arm loss and the source above, its mean is

\[
a(\ell)=\big[(1-\ell)(1+2n_{\rm seed})^2+\ell(1+2\bar n)\big]^{-1}.
\]

This follows from the zero-mean two-mode Gaussian parity formula \(1/(4\sqrt{\det V})\) in vacuum-variance-\(1/2\) units, with the attenuated signal–partner covariance reduced by \(\sqrt{1-\ell}\). Here the two terminal biases are 0.250285901 and 0.251436075. Repeating the parallel parity readout and comparing coordinate averages identifies the band in \(O(\log K)\) captures at fixed nonzero bias difference, although the small contrast raises its cost. The linear lower bound applies specifically to a classical choice of one subset and one reported sign per capture.
