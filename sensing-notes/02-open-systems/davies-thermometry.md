# Bosonic bath thermometry with two switchable contacts

**Two probe gaps in a 5:1 ratio give a certified temperature advantage even when the bath coupling and the dephasing strength are unknown.** One dwell time can be chosen to give an integer number of free precession cycles at both gaps. With ideal control, the switch supplies at least **34.12% more local temperature information** than any ordinary receiver supplied with either gap. At 95% visibility the gain remains **8.296%**, equivalent to about **16,543 switch pairs** versus at least **17,915 ordinary pairs** for 10% local relative precision. That gain permits about 7.66% fewer accepted pairs. A per-attempt advantage requires the switch to retain more than 92.34% of the ordinary accepted-pair throughput. Ordinary receivers may select gaps adaptively and retain coherent memory between pairs. The bath relaxation rate in this comparison varies with temperature.

## Temperature enters through both occupation and relaxation

Mukhopadhyay, Gupta and Pati proposed switch thermometry in 2018. A more recent comparison by André, Bavaresco and Mehboudi found equal performance for greedy, parallel, sequential and general strategies in their fixed-axis Bayesian bosonic-bath benchmark. The calculation here uses a common hidden axis for each pair, independently added dephasing, and unknown calibration parameters. These physical assumptions and the matched ordinary bound are central to interpreting the gain. [Early switch thermometer](https://arxiv.org/abs/1812.07508) · [Two-copy Bayesian comparison, Table 1 and Sec. V.2](https://arxiv.org/html/2602.09655v2#S5.SS2)

For gap $\Delta$, write $x=\Delta/(2k_BT)$ and $u=\tanh x$. The upward and downward transition rates of a weakly coupled bosonic reservoir are $\kappa\bar n$ and $\kappa(\bar n+1)$. Their sum is $\kappa/u$. At interaction time $t$, set
$$
L=\kappa t/u,\quad g=1-e^{-L},\quad B=b_0 e^{-L/2},\quad r=u^2 .
$$
The independent pure-dephasing survival $b_0$ is constant along the temperature trajectory. In the interaction picture each contact maps the Bloch vector to $Bv+(1-g-B)(n\cdot v)n+gun$. The two environmental contacts are independent given the unknown common energy axis $n$, drawn uniformly per specimen. Every receiver gets two complete contacts at the specified gap. The direction and bath records stay private. [Jevtic et al., bosonic single-qubit thermometry](https://arxiv.org/abs/1408.6967) and [single-photon simulation of temperature-dependent relaxation](https://pmc.ncbi.nlm.nih.gov/articles/PMC5156908/).

An entangled target/reference pair and a balanced switch control give three outcome probabilities $1-S,P,S-P$, with $S=[3-2B^2-(1-g)^2]/4$ and $P=g(1-B)/2-g^2(1+r)/8$. Independent control phase errors of probability $(1-V)/2$ replace $P$ by $VP+(1-V)S/2$. All local temperature derivatives below include the variations of $g$, $B$ and $r$. For $F_{\log T}$, a fractional standard error of 10% corresponds locally to $100/F_{\log T}$ ideal independent pairs at the information limit. [Receiver and hidden-axis model](dephased-hidden-axis-thermometry.md).

## One gap with calibrated coupling

At $u=1/4$, $g=.19$ and $b_0=.25$, the switch gives $F_{\log T}=.06047867$. The ordered upper bound is below $.042618$ per pair, including coherent memory across independent specimens. The ideal local information limit is about **1,654 switch pairs** versus at least **2,347 ordinary pairs**. At $g=.36$, $b_0=.125$ the switch gives $.09573831$ and a certified 27.65% gain. Both examples still win at $V=.90$. Varying temperature at fixed $\kappa$ produces a stronger signal than estimating thermal occupation at fixed transfer. An unknown coupling removes that rate calibration; a grid of 160 single-gap operating points yielded no switch advantage after fitting $\kappa$ at one gap. This grid is a numerical observation. [Single-gap rational checker](hidden-thermal-certificate/verify_davies.py) and [witnesses](hidden-thermal-certificate/davies_bounds.json).

## Two gaps separate temperature and coupling

Both receivers get the same two settings and dwell time. The spectral prefactor is taken equal at both gaps. A known relative spectral response can instead multiply $\kappa$ at each gap. If the two rates are independently unknown, the two-gap temperature calibration presented here does not apply.

The local comparison with both nuisances fitted also tolerates an unknown common temperature dependence of the dephasing and coupling. Let $\ell=\log T$ and $h=(\log\kappa,b_0)$. Along a smooth device trajectory $h(\ell)$ the temperature score becomes $s_\ell+h'(\ell)^\mathsf{T}s_h$. Removing the span of the two nuisance scores leaves exactly the same efficient score, so the two-gap information bound at that operating point is unchanged. This requires the shared values to remain stable while collecting the two settings of a given sample ensemble. It gives no calibration for independent gap-specific drift. If an external calibration supplies the functions themselves, an ordinary receiver can also use their known temperature dependence.

The setting label is known. Switch 40% of the pairs at the lower gap and 60% at the higher. At each setting form the multinomial Fisher matrix for $(\log\kappa,\log T,b_0)$, add the weighted matrices, and take the Schur complement for $\log T$. The previously unknown dephasing survival is shared across both settings. In the first design $u_1=.32$, $u_2=.96$, $\sqrt{1-g_1}=.94^3$, $\sqrt{1-g_2}=.94$, and the true value is $b_0=.15$. The two longitudinal survivals follow from a single $\kappa t$ because $u_2/u_1=3$. These parameter values specify a neighborhood of a nominal temperature at which the probe gaps can be chosen and then held fixed.

| Design and fitted nuisance parameters | $V$ | Switched $F_{\log T}$ | Upper bound for all ordered designs | Guaranteed FI gain |
|---|---:|---:|---:|---:|
| Commensurate 5:1 gaps, $\kappa,b_0$ | 1 | .00748679 | .005582 | 34.12% |
| Commensurate 5:1 gaps, $\kappa,b_0$ | .95 | .00604510 | .005582 | 8.296% |
| First design, $\kappa$ | 1 | .00919972 | .006351 | 44.85% |
| First design, $\kappa,b_0$ | 1 | .00870160 | .006351 | 37.01% |
| First design, $\kappa,b_0$ | .99 | .00831079 | .006351 | 30.85% |
| First design, $\kappa,b_0$ | .95 | .00696087 | .006351 | 9.60% |

The ideal first design with both nuisances fitted needs about **11,493 pairs** for 10% local temperature precision. An ordinary receiver needs at least **15,746**, even when provided $b_0$. For commensurate gaps choose $\Delta_2=5\Delta_1$, $u_1=1/3$, $u_2=31/33$, and transverse exchange survivals $(.994^{31},.994^{11})$. Choosing $\Delta_1t/\hbar$ to be an integer multiple of $2\pi$ makes free precession an integer number of turns at both gaps. This implements the real transverse channel without a correction pulse about the private axis. The first design assumes compensated precession or an interaction-picture implementation. [Two-gap interval checker](hidden-thermal-certificate/check_two_gap.py) and [rational witnesses](hidden-thermal-certificate/two_gap_witnesses.json).

Independent calibrated longitudinal loss can also be included. After each physical contact, apply an unital relaxation towards a maximally mixed state, with longitudinal survival $e=.9801$ and transverse survival $\sqrt e=.99$ about the same unknown axis. The net longitudinal survival, transverse survival and displacement become $e(1-g)$, $\sqrt e B$, and $egu$, respectively. In the first design, fitting both $\kappa,b_0$ at $V=.99$ gives $F_{\log T}\ge.00638707$ versus an ordinary upper bound of $.005909$, an **8.09%** gain. The checker treats the extra relaxation as a physical map before switching each entire contact.

## Why adaptive ordinary settings are covered

For any ordinary design the temperature information after fitting $\log\kappa$ is at most its Fisher information along $\partial_{\log T}-\lambda\partial_{\log\kappa}$, for **every** $\lambda$. Choose one $\lambda$ shared by both settings and bound that scalar information using a separate two-slot purification gauge at each setting. Their maximum bounds a classical adaptive choice of gap, arbitrary ancillas, feedback and coherent memory between complete pairs. The gauges obey the homogeneous causal normalization conditions, which eliminate cross terms from different specimens. The upper bound grants the ordinary receiver the dephasing strength and perfect readout. The verifier brackets logarithms by rational intervals and checks strict matrix inequalities at the corners of each tangent enclosure. Coherent superpositions of gap choices, extra energies, longer interactions and access to emitted quanta are outside this matched experiment.

## What sets the scale

Let $h_j=2x_j/\sinh(2x_j)$ and $c_j=g_j(1-b_{0,j})/2$. When microscopic coupling is weak and the independent dephasing survives by a fixed factor below one, a rare switch outcome has weight $c_j+O(g_j^2)$ and leading logarithmic score $(1,h_j)$ for $(\log\kappa,\log T)$. Each gap alone is confounded to leading order. The two-gap switch's optimal leading information per pair is
$$
\frac{c_1c_2(h_1-h_2)^2}{(\sqrt{c_1}+\sqrt{c_2})^2}.
$$
The lower-gap fraction is $\sqrt{c_2}/(\sqrt{c_1}+\sqrt{c_2})$. The best ordinary two-gap experiment achieves $9/16$ of this coefficient, even with adaptive gap choice and coherent memory across arbitrarily many fresh specimens. For unknown $0<b_0<1$, the bright outcome has nonzero dephasing sensitivity already at $g=0$; profiling $b_0$ changes the temperature information only at order $g^2$. The resulting weak-limit ratio is **$16/9$**. The absolute temperature information falls linearly with coupling. This family fixes dephasing as longitudinal relaxation weakens; shortening the same apparatus's dwell would generally change both. [Proof and exact rank check](hidden-thermal-certificate/weak-memory.md).

These fixed-duration results assume a cap on each interaction, a shared axis within a specimen, fresh axes across specimens, and independently supplied environmental contacts. Longer ordinary contacts can exceed the fixed-duration switch per unit exposure. When each pair uses a common gap and an equal positive integer multiple of the base duration, a hybrid of short switched and long ordinary contacts reaches $.01023783$ per original pair duration at 95% visibility, against a certified all-ordinary upper bound of $.00975$. Allowing an ordinary half-period contact yields $.01090374$ and surpasses that hybrid. Realizing these timing conditions and preserving cross-order coherence in a naturally occurring reservoir remain experimental questions. [Variable-duration protocols and their scope](../04-comparators/thermal-dwell.md)
