# Axis errors in the shared-spin test

Suppose two sensor ports couple to sets of $K_A$ and $K_B$ spin-$1/2$ nuclei. Under one hypothesis the sets are disjoint. Under the other they share $m$ nuclei. The bath initially has the tracial state, and the ordinary reader has two contacts with each fresh specimen, one per port. It can control arbitrary ancilla operations with the spectral value of each port's collective spin, then retain the ancilla for unrestricted processing. On shared site $i$ let $r_i=\mathbf n_{Ai}\cdot\mathbf n_{Bi}$, so exact orthogonality corresponds to $r_i=0$. An angular error of 2.87° gives $|r_i|\simeq0.05$.

With eight spins at each port, one shared spin and $r=0.05$, an ideal switch reads the two hypotheses with **99.875%** success in one trial. Even an ordinary reader with perfect measurement of both collective eigenvalues needs **at least 104,608 independent specimens for 90%** if each port weights its spins equally. An ordinary reader that resolves every individual spin needs at least 1,634. Both numbers concern the two-contact experiment. Repeated access to the same specimen permits a different chronological experiment.

## Sufficient classical data for ordinary contacts

Let $P_x,Q_y$ be the two ports' spectral projectors. With either fixed order, tracing out the tracial bath makes the output a mixture of the same register circuit driven by two classical values with joint probability $q(x,y)=\operatorname{Tr}(P_xQ_y)/\dim\mathcal H$. Indeed, in the $AB$ order the ket–bra trace is proportional to $\operatorname{Tr}(Q_yP_xP_{x'}Q_{y'})$, which vanishes unless $x=x'$ and $y=y'$. Reversing the order gives the same law. The simulation permits different register inputs in repeated trials, arbitrary adaptive controls and a final joint measurement. For $N$ independently reset specimens the entire receiver is a common operation on $N$ classical sampled pairs. An ideal strong spectral reader can copy the two values into orthogonal registers, attaining this ordinary statistical experiment.

Under the disjoint hypothesis, assign all local signs $u_i,v_j$ independently and fairly. At a shared site the joint spectral law of its two spin signs is $(1+r_i u_i v_i)/4$. After matching the labels of common sites, the likelihood ratio for the full sign vectors is therefore $\prod_{i=1}^{m}(1+r_i u_i v_i)$. The actual collective spectral readout coarse-grains these signs into two weighted sums. Its likelihood ratio is exactly the disjoint-law conditional expectation

$$
\frac{q_m(x,y)}{q_0(x,y)}
=\mathbb E_0\!\left[\prod_{i=1}^{m}(1+r_i u_i v_i)\,\middle|\,
  \sum_j w_j u_j=x,\ \sum_k z_k v_k=y\right].
$$

This formula accommodates arbitrary known weights, repeated weights and calibrated coarse bins. Fine energy resolution with generic unequal weights can encode many individual signs.

## Exact count information for equal weights

At each port with $K$ equal weights, write $x$ for the minus-sign count. It has the binomial marginal $2^{-K}\binom Kx$. Define $H_\ell^{(K)}(x)$ as the sum of the products of signs over all size-$\ell$ subsets. These are the unnormalized binary Krawtchouk polynomials. Conditional on the count, exchangeability gives each such product the mean $H_\ell^{(K)}(x)/\binom K\ell$. Under the fair-sign marginal, independence and parity yield $\mathbb E_0 H_\ell H_k=\delta_{\ell k}\binom K\ell$. Write $e_\ell(\mathbf r)$ for the degree-$\ell$ elementary symmetric polynomial of the $m$ shared-axis dot products. Expanding the conditional expectation gives

$$
\frac{q_m(x,y)}{q_0(x,y)}
=1+\sum_{\ell=1}^{m}
\frac{e_\ell(\mathbf r)\,H_\ell^{(K_A)}(x)H_\ell^{(K_B)}(y)}
     {\binom {K_A}\ell\binom {K_B}\ell},
\qquad
\chi^2(q_m\|q_0)=\sum_{\ell=1}^{m}
\frac{e_\ell(\mathbf r)^2}{\binom {K_A}\ell\binom {K_B}\ell}.
$$

For common $r$, replace $e_\ell$ by $\binom m\ell r^\ell$. More generally if $|r_i|\le r_{\max}$, $\chi^2\le\xi/(1-\xi)$ for $\xi=m^2r_{\max}^2/(K_AK_B)<1$. This uses $\binom m\ell/\binom K\ell\le(m/K)^\ell$. For one shared site the result is exactly $r^2/(K_AK_B)$. The full-sign experiment gives the coarser universal upper bound $\chi^2\le\prod_i(1+r_i^2)-1$ for arbitrary weights. It is an equality when both weighted sums identify all their local signs.

## Finite success threshold

Let $h=\sum_{x,y}\sqrt{q_0 q_m}$ and $\delta=2p_\star-1$ for an equal-prior target success $p_\star$. The total variation of $N$ independent pairs is at most $\sqrt{1-h^{2N}}$ by Cauchy–Schwarz. Thus any ordinary receiver reaching the target requires

$$
N\ \ge\ \left\lceil\frac{\log(1-\delta^2)}{2\log h}\right\rceil.
$$

The bound also holds for discriminating the two actual quantum output states because the pair data simulate the ordinary protocol. The table uses exact finite sums for $h$, with $r_i=0.05$.

| Spins at each port | Shared spins | Best ideal ordinary success with one specimen | Ordinary specimens necessary for 90% |
| ---: | ---: | ---: | ---: |
| 4 | 1 | 50.1758% | 26,147 |
| 8 | 1 | 50.0935% | 104,608 |
| 8 | 4 | 50.3774% | 6,535 |
| 8 | 8 | 50.7645% | 1,632 |

With fully resolved site labels the affinity is $\prod_i(\sqrt{1+r_i}+\sqrt{1-r_i})/2^m$. For one shared site this still requires at least 1,634 specimens at $r=0.05$, even when the receiver knows which site is common under the alternative. The stronger factor growing with $K_AK_B$ requires unresolved, equally coupled spins or a separately calibrated spectral-resolution model.

For a switch using spin rotations $\exp(ig\,\mathbf n_A\cdot\boldsymbol\sigma)$ and $\exp(ih'\,\mathbf n_B\cdot\boldsymbol\sigma)$, the single shared site's normalized commutator trace is $c_i=1-2(1-r_i^2)\sin^2 g\,\sin^2 h'$. At tracial input the real fringe is $\prod_i c_i$. Disjoint sites give fringe $+1$. For exactly one shared site, $g=h'=\pi/2$ gives $c=-1+2r^2$, so the one-shot success is $1-r^2/2$. If the alternative permits any $m\ge1$, use $g=\pi/2,h'=\pi/4$, giving $c_i=r_i^2$. Guess overlap upon any minus outcome. Three independent switched specimens give success at least $1-\tfrac12[(1+r_{\max}^2)/2]^3=93.7030\%$ for $r_{\max}=0.05$. These pulse-area claims assume equal calibrated local rotation angles.

## Small residual polarizations

For exactly one shared spin the switch decision is unchanged for any initial bath state. Its commutator unitary acts on that spin alone, and the Hermitian part of any $2\times2$ special unitary is a scalar. For $m$ independent polarized shared spins of Bloch lengths at most $s$, the absolute fringe is bounded by $\prod_i\sqrt{c_i^2+(1-c_i^2)s^2}$.

The tracial simulation need not hold for a polarized ordinary bath. A conservative correction follows from input-state fidelity. Suppose each of at most $n$ spins per specimen is independent with Bloch length at most $s$, in any known or unknown direction. Its affinity to a tracial single spin is at least $f=(\sqrt{1+s}+\sqrt{1-s})/2$. For $N$ independent specimens, the trace distance between true and tracial inputs is at most $\sqrt{1-f^{2nN}}$ under each hypothesis. Contractivity and the triangle inequality give

$$
D_{\mathrm{ordinary},N}\le\min\!\left\{1,\sqrt{1-h^{2N}}+
2\sqrt{1-f^{2nN}}\right\}.
$$

For $K_A=K_B=8$, $m=1$, $r=0.05$, take $n=16$ by padding a spectator spin if needed. At polarizations $s=10^{-5},10^{-4},10^{-3}$ the bounds for 90% success are **99,075**, **67,805**, **13,154** independent two-contact specimens respectively. Correlated polarized inputs and coherent re-access to past specimens require their own model.

## Simultaneous ports can decide the same question in two specimens

Suppose two ancilla sensors can couple concurrently to the separate ports. Their entangled Ramsey branches can drive the bath with opposite signs of $(\pi/2)(S_A+t S_B)$, where $t=\pm1$. The resulting fringe is the normalized trace of $\exp[i\pi(S_A+t S_B)]$. Every unshared spin contributes $-1$, which cancels for equal port populations because there are $2K-2m$ such spins. Each shared site's contribution is $\cos(\pi\sqrt{2+2t r_i})$. For one shared spin with $r=0.05$, the aligned choice $t=1$ yields 91.1613% success in two specimens using the first minus outcome as evidence of overlap. The opposing choice $t=-1$ gives 95.0824%. Each port receives the same integrated coupling as in the ideal single-trial switch. Allowing this physical resource therefore changes the ordinary 90% benchmark by more than four orders of magnitude. Bell-state probes comprising two nitrogen-vacancy centers have been used for nanoscale magnetic correlation sensing. Applying that capability to these two particular bath Hamiltonians would require matching their axes, conditional signs and pulse areas. [Experimental entangled nanoscale magnetometry](https://doi.org/10.1038/s41586-025-09760-y)

## A third chronological visit matches the switch at equal total pulse area

Let $U=\exp(ig S_A)$ and $V=\exp(ih' S_B)$, with arbitrary Hermitian generators. If port $A$ accepts a meter-controlled sign reversal and can be visited twice on the same bath, put $W=\exp(ig S_A/2)$. The two arms undergo $W,V,W^\dagger$ and $W^\dagger,V,W$ in chronological order. The branch products are $U_0=W^\dagger V W$ and $U_1=W V W^\dagger$. Their relative operator is

$$
U_1^\dagger U_0=W V^\dagger U^\dagger V W
 =W\big[(UV)^\dagger VU\big] W^\dagger .
$$

The bracket is exactly the relative operator of the two switched full-pulse orders. Its expectation, including both quadratures, is identical for any bath state commuting with $W$, in particular the tracial state. For one shared spin the real quadrature remains identical for every initial state because the Hermitian part is scalar. This equality covers heterogeneous couplings, imperfect axis alignment and arbitrary pulse areas when the gates remain stable over the sequence. Two half-area $A$ pulses use the same total absolute interaction duration as the switched full-area pulse at equal peak coupling. Extra gating overhead, the lifetime of a specimen, and availability of the conditional sign reversal decide whether the two-window restriction confers any practical gain. [Reproduce the count distributions, finite bounds and equal-exposure echo](check_axis_mismatch.py)

There is a more direct ordinary realization when an electron's two states already select the two bath Hamiltonians. Prepare its superposition, evolve, flip the electron, evolve again and read its coherence. The two bath branches then undergo opposite orders in two chronological intervals under the same apparatus. Childress and colleagues measured electron-spin echoes from proximal nuclear spins in diamond. Cappellaro and colleagues explicitly derived the normalized group-commutator trace and the product of independent-spin factors for this setting. The difference in our sample bounds concerns the ability of two separate sensing ports to address a common hidden source under the stated access rules. Establishing that an apparatus supplies only these separate ports is essential for using the bounds experimentally. [Childress et al., *Science* 314, 281–285 (2006)](https://doi.org/10.1126/science.1131871) · [Cappellaro et al., *Physical Review Letters* 102, 210502 (2009), p. 3](https://doi.org/10.1103/PhysRevLett.102.210502)
