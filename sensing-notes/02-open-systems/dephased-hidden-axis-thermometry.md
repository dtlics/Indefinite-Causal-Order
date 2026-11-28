# Thermometry with strong dephasing and a hidden energy axis

**Two short thermal contacts can reveal more about a bath's polarization when their order is switched.** At 2% longitudinal transfer and 25% transverse coherence survival, the switch supplies **31.18% more local Fisher information** than the optimal ordinary two-contact circuit. The gain is at least **30.18%** at the same operating point against an ordinary circuit that keeps unrestricted coherent memory between independent specimens. The absolute information is small. A less strongly dephased operating point yields about seven times the information and still gives a certified 10.36% gain against coherent memory.

## The sensing experiment

Each specimen supplies two fixed-duration, memoryless contacts with one unknown energy direction $n$. The direction is sampled uniformly once per specimen. Given $n$, the contacts have independent thermal reservoirs and independent phase fluctuations. The Bloch vector transforms as

$$
v\longmapsto Bv+(1-g-B)(n\cdot v)n+g(1-2p)n .
$$

The population-transfer probability is $g$, transverse survival is $B$, and the target is squared thermal polarization $r=(1-2p)^2$. A finite exchange with a fresh thermal qubit, followed by independent phase damping along the same axis, realizes this channel for $0\le B\le\sqrt{1-g}$. Equivalently, exponential relaxation at fixed duration $t$ gives $g=1-e^{-t/T_1}$ and $B=e^{-t/T_2}$ with $1/T_2=1/(2T_1)+1/T_\phi$. The two contacts share only the direction. Independent resampling per contact erases the signal. A uniformly sampled set of 12 icosahedron vertices reproduces the spherical average exactly, since only angular moments through order four enter.

An ordinary receiver gets both contacts once and may use ancillas, feedback, arbitrary operations between contacts and a joint final measurement. Specimens arrive as successive complete pairs. The receiver can keep coherent memory across pairs. The axis, bath output, and noise realization are hidden from both protocols. A switch must route each history through the same two physical modules without leaving a record of which history reached a module first. Four independently resampled time bins describe a different implementation.

## Exact comparison

Set $d=g^2/8$, $P=g(1-B)/2-d(1+r)$ and $S=[3-2B^2-(1-g)^2]/4$. A balanced control and a Bell-entangled target distinguish three outcomes with probabilities $1-S$, $P$, $S-P$. They respectively correspond to the scalar Bell outcome, a nonidentity Pauli with a control phase flip, and a nonidentity Pauli without a flip. Rotational symmetry and Kraus-label exchange make the averaged switch a random unitary in these classes, so their Fisher information $F_{\rm sw}=d^2/[P(1-P/S)]$ is optimal for that switch. The phase-flip event carries a polarization-dependent rare outcome even after dephasing suppresses ordinary coherences.

| $g$ | $B$ | $r$ | $F_{\rm sw}$ per pair | Optimal ordered one-pair FI | Upper bound per pair with ordinary coherent memory |
|---:|---:|---:|---:|---:|---:|
| .020 | .25 | .50 | $3.42005658\times10^{-7}$ | $[2.607118,2.607122]\times10^{-7}$ | $2.627079\times10^{-7}$ |
| .032 | .55 | .60 | $2.38800702\times10^{-6}$ | $[2.1487424,2.1487432]\times10^{-6}$ | $2.1636781\times10^{-6}$ |

The ordinary bound remains below the switch for **every** $r\in[0,1]$ at both calibrations, with at least 29.23% and 8.10% respective FI gains. Exact rational certificates build the two-contact matrix $J(r)$ from spherical moments. A feasible tester and measurement witness lower-bound ordinary precision. A matrix $Q$ with $Q+Q^\dagger=J'$ produces a purified-process bound from $4QJ^{-1}Q^\dagger$. A dual ordinary tester bounds this quadratic form for every ordered first and second call. Imposing $\mathrm{Tr}_{B_o}Q=0$ removes all cross terms in a sequence of fresh pairs and gives the coherent-memory bound. Since $J(r)$ is affine, two endpoint matrix inequalities transfer the upper bound to the full interval. The endpoint statements use the $r$ parametrization, with one-sided derivatives at the boundaries. [Exact checker](hidden-thermal-certificate/verify_dephased.py) and [rational certificates](hidden-thermal-certificate/dephased_bounds.json).

## What can be read and calibrated

Measuring just the control needs no entangled target and gives $d^2/[P(1-P)]$. It already beats the coherent-memory ordinary upper bound at each listed point. For a symmetric control readout error $e$, visibility is $V=1-2e$ and observed control-minus probability is $VP+(1-V)/2$. The Bell-assisted receiver can also resolve the scalar outcome; its informative minus probability becomes $P_V=VP+(1-V)S/2$.

The Bell-assisted receiver can infer an **unknown transverse survival** $B$ from the total vector probability $S$, provided $g$ is calibrated. At perfect visibility its effective Fisher information for $r$ is

$$
F_{r\,|\,B}=\frac{d^2}{P(1-P)-2kP(1-S)+k^2 S(1-S)},\qquad k=\frac{g}{2B}.
$$

This follows by estimating the two multinomial frequencies $P,S$ jointly. The two rows give $3.35145\times10^{-7}$ and $2.38013\times10^{-6}$, respectively. Even with $V=.999$ and $B$ treated as a fitted nuisance parameter, the gains over the *fully calibrated* ordinary upper bound are at least **22.73%** and **5.00%** across all $r$ at those true calibrations. The two independent switch probabilities alone cannot identify $r,g,B$ jointly. Losses affecting Bell resolution, missed photons or time per accepted event require an additional model. [Readout and calibration checks](hidden-thermal-certificate/check_readout.py).

An occasional loss of orientation memory also leaves a certified gap. Suppose both contractions are calibrated and the second axis is independently redrawn with probability $1-\eta$. The reset pair has zero information about $r$. Even granting ordinary receivers the reset flag leaves their bound at most $\eta$ times its common-axis value. For the switch, the reset averages each contact to a depolarizing channel with contraction $k=(2B+1-g)/3$. Mix its probabilities $3(1-k)^2/8$ and $3(1-k^2)/4$ into $P$ and $S$ with weight $1-\eta$. At $\eta=.99$ and $V=.999$ the unflagged switch still beats the flagged coherent-memory bound by at least **11.26%** and **0.32%**, respectively, throughout the polarization interval. This test describes abrupt independent reorientation.

For smooth isotropic rotational diffusion between the two sampled module axes, let $c=\mathbb E[n\cdot m]=e^{-2D_{\rm rot}\tau}$. The rank-two moment decays by $c^3$. Thus the polarization slope is multiplied by $c$, and at $r=0$ both $P$ and $S$ increase by $(1-g-B)^2(1-c^3)/6$. The exact checker transfers the coherent-memory certificate by comparing the diffusing and original process matrices at both polarization endpoints. With $V=.999$, the gain is at least **6.38%** in row one for $c=.995$ and **2.31%** in row two for $c=.9975$, throughout the polarization interval. These correspond to root-mean-square chord changes of $0.100$ and $0.0707$ radians in the small-angle approximation. The module orientations are held during each contact and across both coherent histories of that module. Diffusion during a contact or branch-dependent orientation needs a time-resolved model. [Rotational diffusion propagator, Eqs. 28–33](https://pmc.ncbi.nlm.nih.gov/articles/PMC5453791/).

## Why dephasing changes the comparison

For fixed $0\le B<1$ and weak longitudinal transfer the one-pair optimum has
$$
F_{\rm sw}\sim\frac{g^3}{32(1-B)},\qquad
F_{\rm ord}^\star\sim\frac{9g^3}{512(1-B)},\qquad
\frac{F_{\rm sw}}{F_{\rm ord}^\star}\to\frac{16}{9}.
$$
At $g=0$ the ordinary two-Bell process has a three-dimensional kernel, the antisymmetric spin-one sector $K$ of the two error vectors. Its weight at $g>0$ is $P/2$ and its derivative is $-g^2/16$. The other eigenvalues stay positive. For a rotationally invariant deterministic tester $T$, the normalized effective weight in this kernel is proportional to $(P_KT^{-1}P_K)^{-1}$. Recoupling three spins gives sector weights $1/3$ and $2/3$. The maximal factor is $[1/(3x)+2/(3y)]^{-1}=9/32$ at $x=3/16,\ y=3/8$, where $y=3/4-2x$ and off-diagonal multiplicity mixing can only decrease the factor. The two-Bell benchmark gives $1/4$. A mixture with $\epsilon I/4$ bounds singular testers uniformly before taking $\epsilon\to0$. Hence even the best adaptive ordered tester recovers only $9/16$ of the leading switch information. Both absolute information values vanish. Holding $B$ fixed as $g\to0$ requires increasingly different relaxation and dephasing rates. Exchange damping alone gives $B=\sqrt{1-g}$ and obeys a full ordered simulation. [Exchange-only result and tester normalization](hidden-axis-thermometry.md).

## Experimental scale and prior work

The second row corresponds to $T_1/T_2=18.38$ under exponential decay. A single nanodiamond NV measurement reported $T_1=474\pm136$ microseconds and Hahn-echo $T_2=1.74\pm0.06$ microseconds. This supports the scale separation. The echo pulses, non-Markovian decay and spin-one NV level structure make those measured times insufficient to specify these thermal contact maps. An optical implementation has emulated thermalizing channels in a switch, which offers a route for a controlled channel benchmark. [Nanodiamond measurements](https://www.nature.com/articles/s41598-018-26633-9) and [optical thermal-channel experiment](https://doi.org/10.1103/PhysRevResearch.4.L032029).

At a known gap $\Delta$, equilibrium gives $r=\tanh^2[\Delta/(2k_BT)]$. The second row yields $F_{\log T}=9.76\times10^{-7}$ per pair at fixed rates. Roughly **102 million ideal pairs** are needed for a local 10% relative temperature standard error at the information limit. The comparison requires a hard exposure duration and little orientation memory beyond a pair. If ordinary probes can instead dwell for $T_1$ in a specimen with one persistent direction, two unpolarized outputs already yield roughly $0.0324/T_1$ in information about $r$ per unit contact time, versus $0.0000367/T_1$ at the second-row switch point. Excitation and dephasing rates that track temperature also require a new derivative along that physical trajectory.

Prior switch thermometry established temperature-dependent control outcomes, and optimal fixed-order comparisons removed some proposed advantages. Phase estimation in thermal noise targets a different quantity. The present separation uses the common hidden axis, the additional independent axial dephasing, and a fixed pair of contacts. Equal-prior binary discrimination between any two $r$ values still has an optimal ordinary singlet test. The gain established here is in local precision. [Mukhopadhyay, Gupta and Pati](https://arxiv.org/abs/1812.07508), [Mothe, Branciard and Abbott](https://doi.org/10.1103/PhysRevA.109.062435), [Chapeau-Blondeau](https://arxiv.org/abs/2211.01684), and [Bayesian finite-time thermometry](https://doi.org/10.1103/PhysRevResearch.6.023305).
