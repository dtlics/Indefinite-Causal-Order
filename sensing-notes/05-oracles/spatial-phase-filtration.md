# Using a noisy angular image as a gate on arbitrary data

An angular sensor with 64 coherently addressed locations can implement a Boolean phase gate to **0.9891% conditional error**, with **67.0152% success per attempt** in the example below. A failed attempt destroys the superposition between distinct active locations. A separate, deterministic learning procedure attains **0.8082% error** for one gate use, at a higher capture cost. These are two ways to turn a specimen into an operation on data supplied by someone else. They require different resources from identifying a defect in a measured image.

## What one addressed block does

Let \(h(x)\in\{0,1\}\) describe the specimen at location \(x\in\{1,\ldots,M\}\). The intended gate \(O_h|x,b\rangle=(-1)^{b h(x)}|x,b\rangle\) preserves the spatial and response registers. For an integer spin \(j\), two equatorial inversions about the angular directors at \(x\) give phases \(e^{\pm i\alpha_x/2}\) on the stretched spin, where \(\alpha_x=4j(\phi_A(x)-\phi_B(x))\), with the sign set by the order convention. A single-location fringe measures \(e^{i\alpha_x}\). Its phase relative to another location can contain a random sign even when that fringe is perfect.

A second, oppositely polarized spin sent in a fixed order through the **same frozen directors** cancels the phase on the inactive branch and leaves the full relative phase on the active branch. Both spins must exit in the same spin states at every address. Unknown path phases and any address records in the specimen also enter the measured interference. In a chronological alternative, two spins of the same polarization traverse the same frozen directors in a fixed order, with a common calibrated bypass when \(b=0\). This implements the same gate with the same number of probe–film incidences. The phase convention can be reversed by exchanging the selected stretched state. [Original angular transduction and capture model](../supporting/response/coherent-angle-decision.md)

In the numerical example, four angular captures build the phase \(\pi h(x)\), canceling a finite-grid offset persistent over those four captures. Gaussian jitter has single-capture visibility \(r=0.95\). More generally write \(c=r^n\) for the real residual visibility after \(n\) captures. Here the phase errors at distinct addresses are independent and renew from block to block. For one use the channel is exactly equivalent to applying \(O_{h\oplus e}\) for a fresh random bit table, where the signs \(t(x)=(-1)^{e(x)}\) are independent and have mean \(c\). This equivalence follows on all matrix units. An inactive–active coherence picks up \(c\), distinct active–active coherences pick up \(c^2\), and all inactive–inactive coherences survive. Renewing the table between uses is a physical assumption. The stochastic truth-table channel also occurs in the quantum multi-armed bandit model. [Buchholz, Kübler and Schölkopf](https://quantum-journal.org/papers/q-2025-03-25-1672/)

## Exact heralded gate

Prepare a uniform superposition over \(L\) time slots. Keep the logical \((x,b)\) in memory. In each slot, supply response \(1\) to the physical oracle precisely when this is the selected slot and the logical response is \(1\). Reversibly return the physical response to zero after the query. On the selected slot with logical response zero, apply a synthetic random sign of calibrated mean \(c\), the same sign for all inactive locations. Draw this sign independently for each slot and independently of the specimen. Discard its record. These controls need a clean inactive response rail and a phase-stable clock. Every slot consumes a query, including slots sharing a single active excitation.

There are \(D=M+1\) sectors, one for the entire inactive subspace, and one for each active location. Denote by \(\mathcal D\) the map that removes inter-sector coherences while preserving every block on the diagonal. In sector \(a\), the state acquires the ideal phase times the slot sign \(t_{j,a}\). For a Fourier measurement of the slot register with outcome \(k\), the multiplier after the ideal gate is

\[
 u_{k,a}=L^{-1}\sum_{j=0}^{L-1}e^{-2\pi i jk/L}t_{j,a}.
\]

For \(k=0\), \(\mathbb E u_{0,a}=c\) and \(\mathbb E|u_{0,a}|^2=c^2+(1-c^2)/L\). For every other outcome the mean vanishes and the second moment is \((1-c^2)/L\). Distinct sectors have independent signs. Thus the exact unnormalized success and aggregate failure operations on \(\rho\) are

\[
 \mathcal S(\rho)=c^2 O_h\rho O_h^\dagger+
     (1-c^2)\mathcal D(\rho)/L,\qquad
 \mathcal F(\rho)=(1-c^2)(1-1/L)\mathcal D(\rho).
\]

On each sector the ideal gate is a scalar, so it disappears from \(\mathcal D(\rho)\). The success probability \(p_L=c^2+(1-c^2)/L\) is independent of the data and any retained reference. The accepted gate is the ideal gate followed by partial dephasing. Its worst-case error, measured by half the diamond norm, is exactly

\[
 \epsilon_L=\frac{1-c^2}{L p_L}\left(1-\frac1{M+1}\right).
\]

A superposition with equal weight in each sector attains the error. The upper bound follows from the general distance formula below. This is an application of coherent error filtration to a calibrated sensing interface. It gives the failure operation as well as the accepted error. Successes can be retried offline when the original input can be prepared again. An arbitrary unknown input generally cannot be recovered after failure. In a computation demanding \(q\) consecutive accepted gates, independent flags alone give \(p_L^q\). [Lee et al., gate error filtration](https://doi.org/10.1103/PhysRevLett.131.190601) · [Shen and Choi, oracle distillation under specified index noise](https://arxiv.org/abs/2609.31596)

## A deterministic gate learned from the specimen

At each location make an odd number \(t\) of independent fixed-address Ramsey readings. Each bit is wrong with probability \(p=(1-c)/2\). Store its majority as \(\hat h(x)\), then apply the compiled phase gate \(O_{\hat h}\). The averaged one-use channel is exactly the original form with \(c_t=1-2\Pr[\mathrm{Bin}(t,p)>t/2]\). The algorithm always returns an output and the input data need never see the specimen.

For raw visibility \(z\in[0,1]\) the exact one-use error of this channel, including arbitrary logical references, is

\[
 d_M(z)=\max_{0\le w\le1}\big[2(1-z)w(1-w)
          +(1-z^2)(1-1/M)w^2\big],
\]

where \(w\) is the total probability in the active subspace. To derive it, let \(G\) be the correlation matrix multiplying the density-matrix entries after removing the ideal phase. For any pure probe and ancilla, orthogonality of the labeled branches reduces the output difference to \(\operatorname{diag}(\sqrt p)(\mathbf1\mathbf1^\top-G)\operatorname{diag}(\sqrt p)\). Its trace is zero and it has at most one positive eigenvalue since \(G\) is positive semidefinite. The entries are nonnegative, so a maximizing real unit eigenvector \(v\) can be chosen nonnegative. The weights \(u_i=\sqrt{p_i}v_i\) sum to at most one. Maximizing over inputs gives the maximum of \(\sum_{ij}(1-G_{ij})u_i u_j\) on the probability simplex, achieved with \(p_i=u_i\), \(v_i=\sqrt{u_i}\). Equal active weights at fixed \(w\) maximize the raw expression above. For full pinching, equal weights in all \(D\) sectors give \(1-1/D\).

Since \(d_M(1-2p_t)\le4p_t\) and the majority tail obeys \(p_t\le e^{-t c^2/2}\), \(O(Mc^{-2}\log(1/\epsilon))\) blocks suffice for averaged one-use error \(\epsilon\). Reusing the particular compiled table correlates errors across applications. A guarantee that *every entry* of that table is correct with probability \(1-\delta\) requires a different accounting, such as \(M p_t\le\delta\).

| 64 locations, four captured pairs per block, \(c=0.95^4\) | Raw blocks | Captured director pairs | Probability of output | Half-diamond error on output |
|---|---:|---:|---:|---:|
| One raw gate | 1 | 4 | 100% | 33.1321% |
| Filter using 50 time slots | 50 | 200 | 67.0152% | 0.9891% |
| Learn seven times per location, then compile | 448 | 1,792 | 100% | 0.8082% |

Here a captured director pair is a joint opening of the two local interactions, used by two probes for phase cancellation. Counts are per attempt on an addressed array. Coherent spatial addressing, probe dose, memory for all slots and interferometer stability also cost resources. Both physical implementations above have the same mathematical limits when supplied with those controls. Distinct questions about spatial correlation, unknown-location search and structured images have different answers. [Reproduce the gate instruments, distances and numerical example](check_spatial_phase_filtration.py)

For the same addressed interface, the cost depends on what must survive the measurement. [Gate synthesis without a failure flag](../supporting/oracles/online-distillation-limit.md) gives a lower bound for arbitrary tables. A promised parity pattern can be learned in [five coherent queries](walsh-spin-oracle.md), whereas detecting a single weak phase defect has a [visibility-dependent query bound](defect-search-bound.md). Spatially correlated errors can be evaluated from a [measured angular covariance](spatial-angle-noise.md). A [cubic filter](../supporting/oracles/polynomial-rail-filter.md) further reduces conditional error when the apparatus preserves coherence between different numbers of active visits.
