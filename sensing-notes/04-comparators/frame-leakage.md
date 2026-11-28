# How often can the hidden frame reveal a sign?

For a correlation of fixed order \(r\), the ordinary receiver keeps its ideal dimension scaling if a flagged sign leaks with probability \(p=O(d^{-1})\) per specimen for even \(r\), or \(p=O(d^{-2})\) for odd \(r\). These thresholds are sharp for independent, perfectly readable leaks. A single leak converts an odd correlation to an even correlation and removes two powers of \(d\) from the cost of reading that block. At \(r=3,d=64\), even a 1% leak gives an explicit ordinary receiver more information per block than the upper bound for *every* ordinary receiver with ideal frames.

## Information with flagged disclosures

The source draws one block of signs from \(2^{-r}(1+\theta\prod_i s_i)\). Each sign selects the Weyl phase \(+i\) or \(-i\) of a two-port specimen of dimension \(d\), a multiple of four. Independently at each site, a flag discloses the exact sign with probability \(p\). The undisclosed specimens have independent private Haar frames. Conditional on the disclosed sign, a leaking device carries no further information about the other specimens or the parameter. Both receivers can retain every flag and exposed sign. Charge every specimen, including those on which a receiver elects to skip a port.

Let \(m\) count the hidden sites and \(w_m=\binom rm(1-p)^m p^{r-m}\). For \(m>0\) the known signs are uniform. Conditional on their product \(b\), the hidden signs have law \(2^{-m}(1+\theta b\prod_{i=1}^m s_i)\). For \(m=0\) the exposed parity is a single direct observation of mean \(\theta\). Thus the ordinary Fisher information at \(\theta=0\), per block, has the sharp scaling
\[
 S_r(p,d)=\sum_{m=0}^r w_m\,d^{-2\lceil m/2\rceil},
 \qquad F^{\rm ord}_0/n=\Theta_r(S_r).
\]
Here \(F^{\rm ord}_0\) is optimized over \(n\) independent blocks. The dimension constants depend only on \(r\). Arbitrary ordinary quantum memory, interleaving, and classical adaptive entry orders are allowed. The switch can use each disclosed sign and measure every hidden sign at visibility \(v\). Including the flags in its record gives information \([p+(1-p)v^2]^r\) per block for independent readout errors.

For explicit constants use the single-block \(A_m\), middle-weight acceptance probability \(P_m\), and conditional contrast \(u=\theta a_m\) from the [parity-information proof](parity-information.md). Put \(L_0=U_0=1\), \(L_m=P_m a_m^2\), and \(U_m=\min(1,4A_m)\) for \(m>0\). Write \(L=\sum w_m L_m\), \(U=\sum w_m U_m\). Giving all disclosures to the ordinary receiver at the outset only strengthens the converse. Conditional on those records, the interleaved information proof applies to the remaining blocks of their respective sizes. Fully revealed blocks contribute their classical Bernoulli information. The same cross-term cancellation and the upper bound from observing all signs give
\[
 nL\le F^{\rm ord}_0\le nU,\qquad F^{\rm ord}_\theta\le nU/(1-\theta^2).
\]
The per-block cap of one in \(U_m\) can also be implemented by replacing any such block with a classical draw of all its signs and simulating the remaining ports. This makes the cap valid under interleaving.

For attainability, an ordinary receiver stores the weak program qubits from the hidden sites. It runs the middle-weight measurement, multiplies the accepted sign by \(b a_m\), and outputs zero upon rejection. When every sign is known it outputs their parity. The score \(Z\) satisfies \(\mathbb E_\theta Z=\theta L\) and \(\mathbb E_\theta Z^2=L\). Independent scores separate zero from a specified \(\theta\ne0\) with both errors at most \(1/3\) using \(\lceil 12/(\theta^2L)\rceil\) blocks. Conversely equal-prior success \(2/3\) needs \(n\ge4\arcsin^2(1/3)/(U\arcsin^2|\theta|)\). The optimal block count is therefore \(\Theta_r(1/(\theta^2 S_r))\), including small signals. Flags can arrive after the port encounters if the receiver stores all program qubits through the final measurement.

For \(p\le1/2\), the binomial sum obeys
\[
 S_r\asymp_r
 \begin{cases}
 d^{-r}+p^r & r\ {\rm even},\\
 d^{-(r+1)}+p\,d^{-(r-1)}+p^r & r\ {\rm odd}.
 \end{cases}
\]
The terms describe no leaks, one leak for odd \(r\), and complete disclosure. Within each parity of \(m\) the dimension-weighted terms form a geometric progression up to binomial factors. For any fixed \(p>0\), both bounds converge to \(p^r\) as \(d\) grows. At \(r=3,d=64,p=0\), one block gives \(2.24\times10^{-8}\le F_0^{\rm ord}\le7.64\times10^{-7}\). At \(p=0.01\) the interval is \(2.88\times10^{-6}\le F_0^{\rm ord}\le3.18\times10^{-5}\). These are finite-dimensional bounds on the optimum.

## What an unflagged receiver can learn

Erasing the disclosure marker is data processing, so the flagged bound still limits ordinary information for that degraded experiment. The threshold can change. For example, suppose every site emits a bit that equals its sign with probability \(p\) and otherwise is independently fair. With the marker erased, the bit string has law \(2^{-r}(1+\theta p^r\prod_i z_i)\). Its Fisher information at zero is \(p^{2r}\), while a marked bit record alone gives \(p^r\). These figures describe the auxiliary record alone. Whether the raw gates identify the corrupted sites must be checked in the joint model.

A concrete failure occurs when every private frame belongs to the normalizer of the *cyclic Weyl basis used by the apparatus*. A maximally entangled input and generalized Bell measurement on each port identify its Weyl labels \((a,b)\) exactly, since \(X^a Z^b\) form a Hilbert–Schmidt orthogonal basis. With \(ZX=\omega XZ\), the two label pairs give the commutation phase \(\omega^{b_Aa_B-b_Ba_A}\) and hence the specimen sign. This ordinary receiver needs one forward use of each port and can recover every parity. Uniformly randomized normalizer elements still permit the measurement. For qubit registers the actual encoded Weyl basis matters. [Werner on Bell bases](https://arxiv.org/abs/quant-ph/0003070) · [Hostens, Dehaene and De Moor on qudit Clifford operations](https://arxiv.org/abs/quant-ph/0408190)

**A hidden mixture of Haar and cyclic-normalizer frames has the same sharp thresholds as a flagged leak.** This holds for \(A=UZU^\dagger,\ B=UX^{s d/4}U^\dagger\), independently drawing an unmarked normalizer frame with probability \(p\) or a private Haar frame otherwise. Under a normalizer the Bell label of \(B\) has exact additive order four in \(\mathbb Z_d^2\). There are \(4^2-2^2=12\) such labels. Under Haar, the Bell probabilities of any fixed traceless conjugated \(B\) average to \(1/(d^2-1)\) per nonidentity label by irreducibility of the traceless representation. Bell-read both ports and accept if the label of \(B\) has order four. Acceptance has sign-independent probability
\[
 Q=p+(1-p)h,\qquad h=12/(d^2-1).
\]
On acceptance, use the commutation sign of the two labels if their commutation phase is \(\pm i\), and use a fair random sign otherwise. The response has mean \(\gamma s/Q\) with \(\gamma\ge p-(1-p)h\). All normalizer samples give the correct sign. In a Haar sample flipping \(s\) sends \(B\) to \(B^\dagger\) in the same frame. Its Bell probabilities are permuted by negating its label, which reverses the readout sign and preserves acceptance.

If \(p\ge2h\), the one-site information factor is \(\gamma^2/Q\ge p/6\). Predetermine \(k\) Bell-tested sites and use the frame-independent weak program on the other \(r-k\). Upon acceptance at all Bell-tested sites, the remaining parity has conditional strength \(\theta(\gamma/Q)^k\) times the product of the accepted signs. The resulting block information is \((\gamma^2/Q)^k L_{r-k}\). Maximizing over \(k\) matches the entire flagged sum up to constants depending only on \(r\). For \(p<2h=O(d^{-2})\) the weak program on all sites already matches that sum. Providing the hidden mixture choices and signs gives the flagged converse. This establishes the same necessary and sufficient \(p\)-thresholds even when the apparatus records no leakage markers. The exact order-four label property depends on the \(X^{s d/4}\) encoding.

## A sufficient calibration test for approximate scrambling

Let \(W_\mu^s\) be the unnormalized two-port Choi operator for hidden independent conjugations \(U\sim\mu\), given sign \(s\). Use \(H\) for Haar measure. A directly testable sufficient condition on each endpoint is
\[
 W_\mu^s\succeq(1-\eta)W_H^s,\qquad s=\pm1 .
\]
The residual, divided by \(\eta>0\), is a positive deterministic comb in either selected order because comb normalization is affine. An augmented simulator selects a residual cell independently with probability \(\eta\), reveals its sign and implements the corresponding comb in the order chosen at first entry. Removing its flag reproduces the original ordinary experiment. The flagged bound therefore applies with \(p=\eta\). The hardware switch still sees the exact phase for every common conjugation. The ordinary program also works for every such frame, so its ideal rate is attainable whenever the upper bound retains the ideal scaling.

One conservative certificate uses the four-copy twirl \(\mathcal T_\mu(Y)=\mathbb E[U^{\otimes4}Y(U^\dagger)^{\otimes4}]\) and \(\xi=\|\mathcal T_\mu-\mathcal T_H\|_\diamond\). Partial transpose on both input legs sends \(W_\mu^s\) to \(\mathcal T_\mu(K_s)\), with \(K_s=(A^\dagger\otimes A\otimes B^\dagger\otimes B)V_{(12)(34)}\) for the two unscrambled Weyl gates and the pair of swaps. Thus \(\|K_s\|_1=d^4\). Partial transpose preserves Hilbert–Schmidt norm, giving \(\|W_\mu^s-W_H^s\|_\infty\le d^4\xi\). Every orbit vector belongs to the support of \(W_H^s\) because its squared overlap with any Haar-null vector is continuous, nonnegative and integrates to zero. The sector eigenvalues give
\[
 \lambda_{\min}^{+}(W_H^s)\ge\frac{d-3}{d(d+1)^2}\ge\frac4{25d^2}.
\]
Indeed the four large sectors have weight at least \(d(d-3)/4\) and rank at most \(d^2(d+1)^2/4\). The nonzero adjoint eigenvalue is at least \(1/d^2\). Therefore \(\eta=\min(1,25d^6\xi/4)\) suffices. Exact unitary four-designs reproduce both Haar endpoints. Sufficient twirl errors for the ideal exponent are \(\xi=O(d^{-7})\) for even order and \(O(d^{-8})\) for odd order. Direct endpoint domination may admit much larger implementation errors. All these certificates concern private, independently drawn frames. A controller that exposes a seed or a sign needs a joint record-and-port model. [Haar sector calculation](../supporting/phase-precision/phase_mixture.tex) · [Reproduction script](check_frame_leakage.py)
