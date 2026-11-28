# Identical noisy qubit channels as an anisotropy sensor

Two independent calls to the same channel, with one common unobserved eigenframe per pair, can measure the shape of a noise tensor while estimating its strength from the same samples. At nonidentity Kraus weight \(q=0.05\) and normalized tensor purity \(3/4\), the switch achieves at least 1.2967 times the Fisher information of an arbitrary ordered two-query strategy, even if that strategy is told the true strength. The same ratio bound holds for all \(0<q\le0.05\) and all tensor purities from \(3/4\) up to, but excluding, 1.

## Channel and physically accessible parameter

In the principal frame, let
\[
\mathcal A(\rho)=(1-q)\rho+q\sum_{i=1}^3 w_i\sigma_i\rho\sigma_i,\quad w_i\ge0,\quad \sum_i w_i=1 .
\]
Both devices implement this same channel, with statistically independent internal noise. The principal axes rotate together by an unobserved Haar frame that is independently redrawn between pairs. Write \(M\) for the real positive, unit-trace matrix with eigenvalues \(w_i\). The parameter is \(t=1-\operatorname{Tr}M^2=1-\sum_iw_i^2\). The normalized tensor purity is related to the channel unitarity via \(u_{\rm ch}=[3-8q+4q^2(2-t)]/3\). Existing unitarity benchmarking gives a natural physical comparator when a stable gate and longer benchmarking sequences are available. [Wallman et al.](https://doi.org/10.1088/1367-2630/17/11/113020)

For a random field pulse with propagator \(\exp[-i\tau B\cdot\sigma/2]\) and an inversion-symmetric distribution of \(B\), this representation is exact. Here \(q=\mathbb E\sin^2(\tau|B|/2)\) and \(qM=\mathbb E[\sin^2(\tau|B|/2)\hat B\hat B^\top]\). For fixed field magnitude, \(M\) is exactly the normalized covariance. For variable field magnitude and finite fourth moment, \(qM=(\tau^2/4)\mathbb E[BB^\top]+O(\tau^4\mathbb E|B|^4)\). A finite-duration experiment with unknown radial distribution directly measures the sine-weighted tensor. Explicitly, \(w=((1+2a)/3,(1-a)/3,(1-a)/3)\) gives \(t=2(1-a^2)/3\), with \(a=\sqrt{5/8}\) at the regular working point \(t=1/4\).

## Reduction and measurement

Conditional on two nonidentity events, the two Pauli axes are independent draws from \(w\). The axes agree with probability \(1-t\) and are orthogonal with probability \(t\). Thus the full two-call Haar-averaged Choi process equals \((1-t)J_q(0)+tJ_q(1)\), where these endpoints describe aligned and perpendicular dephasing axes with nonidentity weight \(q\). This equality holds for every tester; it is stronger than equality of switch output probabilities. It also shows why two fixed slots cannot separately identify all eigenvalues of \(M\). In each fresh pair the parameter is encoded in the correlation of the two calls. Redrawing the frame independently for each slot destroys this signal, and a stable eigenframe learnable across many pairs changes the ordered benchmark.

Use a balanced switch with a Bell state shared by target and bypass. The control and Bell readouts classify the output in three bins with probabilities
\[
p_0=(1-q)^2+q^2(1-t),\qquad p_1=2q(1-q),\qquad p_-=q^2t .
\]
Here \(p_1\) is a nonidentity Bell outcome at the positive control port and \(p_-\) is a nonidentity Bell outcome at the negative port; the remaining bin is the identity Bell outcome. On the weak branch \(q<1/2\), the frequencies estimate \(q=(1-\sqrt{1-2p_1})/2\) and \(t=p_-/q^2\). Use a constrained multinomial fit near the edge of the parameter space. The restriction \(q<1/2\) resolves the ambiguity of the quadratic inversion. The inverse of the \(tt\) component of the inverse Fisher matrix gives the information for \(t\) after fitting \(q\):
\[
F_{t,\rm eff}^{\rm sw}=\frac{q^2}{t+t^2g(q)},\qquad g(q)=\frac{q(2-3q)}{(1-2q)^2}.
\]
This equals the Schur complement \(F_{tt}-F_{tq}^2/F_{qq}\) of the multinomial Fisher matrix.

## Certified matched-query comparisons

The supplied standard-library script `verify_weak_noise.py` gives exact rational matrix upper bounds \(U_0\) on ordinary Fisher information at \(q=q_0,t=1/4\). The ordinary receiver knows \(q\), can entangle its probe with arbitrary ancillas, apply arbitrary controls between the calls, and make a collective measurement. The script verifies a locally valid purification derivative \(Q+Q^\top=J'\), the zero-overlap identity \(\operatorname{Tr}_{B_o}Q=0\), and positive-definiteness of the two-slot dual residual. The zero-overlap gauge makes the same \(N U_0\) bound valid with arbitrary coherent memory across \(N\) consecutive fresh pairs. Indeed, in a product purification the off-diagonal terms between derivatives on distinct pairs vanish on contracting the last changed pair’s output. The diagonal terms induce valid one-pair testers.

| Upper edge \(q_0\) | Certified ordered upper \(U_0\) | Switch information after fitting \(q\), at upper corner | Minimum information ratio throughout rectangle |
|---:|---:|---:|---:|
| 0.05 | \(937219/125000000\) | \(324/33325\) | 1.29671 |
| 0.10 | \(1877597/62500000\) | \(256/6825\) | 1.24857 |
| 0.20 | \(60325501/500000000\) | \(144/1075\) | 1.11025 |
| 0.25 | \(94488001/500000000\) | \(4/21\) | 1.00793 |

For \(0<q\le q_0\), \(0<t\le1/4\), set \(r=(q/q_0)^2\). The Choi operator obeys \(J_q(t)\succeq 4tr J_{q_0}(1/4)\). This follows by first comparing the no-kick, single-kick, and double-kick weights at fixed \(t\), and then using the positive endpoint mixture in \(t\). Since \(J_q'=rJ_{q_0}'\), use \(rQ\) in the purification certificate. Matrix inverse monotonicity gives \(F^{\rm ord}_t\le rU_0/(4t)\). Consequently the ratio is at least \(4q_0^2/[U_0(1+t g(q))]\), minimized at \(q=q_0,t=1/4\), since \(g'(q)=2(1-q)/(1-2q)^3>0\). All ratios above hold at strictly positive \(q,t\). The absolute information for shape scales as \(q^2\) at fixed \(t\).

At \(q=.05,t=.25\), the negative-port probability is \(1/1600\), so the asymptotic count estimate for standard error .05 in \(t\) is roughly 41,150 ideal switch pairs, versus at least 53,350 ordered pairs. Including independently calibrated control-bit flips with probability \((1-V)/2\), the joint detector mixes the two nonidentity Bell bins through a binary symmetric channel. At the same working point \(V=.997\) gives a certified 1.0538-fold gain. At \(q=.10,t=.25\), \(V=.995\) gives a certified 1.0550-fold gain. These examples assume perfect Bell classification and equal throughput. The exact switch commutator readout, multiparameter switch sensing, and general causal-QFI optimization have published precedents; priority for this self-channel invariant and matched nuisance comparison warrants separate review. [Gao et al.](https://doi.org/10.1103/PhysRevLett.130.170201) [Goldberg et al.](https://doi.org/10.1103/PhysRevResearch.5.033198) [Liu et al.](https://arxiv.org/abs/2409.07068)
