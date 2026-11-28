# Reading the sign of a spatial wavefront correlation

Two local force samples can each have identical power while their relative phase identifies a direction of propagation. With two frozen Gaussian displacement samples, ordinary photon counting matches or exceeds the standard switch for **every degree of correlation** at mean signal occupation $s\le1/4$ or $s\ge1$. At an intermediate occupation, the switch beats every deterministic ordinary Gaussian intermediate control with vacuum input on a zero drive. A finite nonlinear ordinary control surpasses the switch at the same point. These comparisons concern a binary wavefront direction at unit efficiency and equal priors. Both hypotheses contain a signal. Spatial interferometry for ultralight dark matter motivates the correlation being measured. [Foster et al., *Dark Matter Interferometry*](https://doi.org/10.1103/PhysRevD.103.076018)

Take $\alpha,\beta$ jointly proper, zero-mean complex Gaussian with $\mathbb E|\alpha|^2=\mathbb E|\beta|^2=s$ and $\mathbb E[\alpha^*\beta]=\pm im$, where $0\le m\le s$. Put $H=s^2-m^2$. Both receivers get one forward call to each displacement, start with the sensing mode in vacuum, and may retain all accessible outputs. The switch requires the same pair of force values in both order branches. Rotating a calibrated cavity quadrature by a quarter cycle lets ordinary controls treat the hypotheses as real covariances $\pm m$. A practical null-vacuum constraint is counterfactual here: it specifies the receiver's action if both applied forces vanish.

## Exact switched and ordinary readouts

The vacuum switch has the same final coherent state $|\gamma\rangle=|\alpha+\beta\rangle$ in both arms, with relative phase $2\operatorname{Im}(\beta\alpha^*)$. Given $\gamma$, its phase factor has mean $\exp[-H|\gamma|^2/(2s)\pm im|\gamma|^2/s]$. A common phase rotation leaves the ensemble invariant, so final photon number $n$ indexes independent blocks. The two hypotheses have identical diagonal blocks and complex-conjugate order coherences. Measuring the correct path quadrature conditioned on $n$ gives their full trace distance

$$
D_{\rm sw}=\sum_{n=0}^{\infty}(2s)^n\left|
\operatorname{Im}(1+2s+H-2im)^{-n-1}\right|.
$$

The equal-prior success is $(1+D)/2$ for every distance below. The case $s=0$ follows by continuity. A joint quadrature measurement never needs to read the two individual displacements for the following ordinary tests.

- **One accumulated mode.** Apply a fixed quarter-cycle phase rotation between the two forces. The output is thermal with occupation $2s+2m$ or $2s-2m$. A click/no-click decision alone yields $D_{\rm click}=4m/(1+4s+4H)$. Full photon counting can improve this.
- **Two stored modes.** Transfer the first output to a vacuum memory, then collect the second on the sensing mode. Mix the modes on a phase-calibrated balanced hybrid. The two output occupations are $s+m,s-m$ under one hypothesis and swapped under the other. Compare both photon counts. The exact distance is $D_{\rm hybrid}=2m/(1+2s)$, from summing two geometric distributions over the region where the first count is larger.
- **Partial transfer.** Allow any real aligned amplitude transmission $t\in[0,1]$ of the first sample into the second port. The two normal modes now have occupations $(1+t)(s\pm m)$ and $(1-t)(s\mp m)$. They are independent and the output mode basis is the same for both hypotheses. Two photon counts and their likelihood ratio retain all information for this circuit.

For $z=1+2s+H-2im$, use $|\sin(k\phi)|\le k|\sin\phi|$, $\phi=\arg z$, in the series. This gives $D_{\rm sw}\le2m/(|z|-2s)^2\le2m/(1+H)^2$. Thus the ordinary click decision matches or beats the switch whenever $4s\le1+2H^2$, in particular for **all $s\le1/4$**.

For the bright limit, grant the switched receiver the complex sum $\gamma$ as a perfect classical record. The exponential distribution of $|\gamma|^2$ and the conditional phase above give the upper bound

$$
D_{\rm sw}\le \frac{2m}{(1+H)^2+4m^2}
\coth\!\left(\frac{\pi(1+H)}{4m}\right).
$$

Set $a=1+H$, $b=16/\pi^2$, and use $\sinh x\ge x$ to bound this by $2m/W$, where $W=(a^2+4m^2)/\sqrt{1+bm^2/a^2}$. For **all $s\ge1$**, $W$ increases with $H$ at fixed $s$. For $H\ge1$ this follows directly by writing the numerator as $(H-1)^2+4s^2$ and observing that the denominator decreases. For $H\le1$ put $u=1-H$ and $x=s^2$. The sign of $\partial_H W$ equals the sign of $F=b(u+2x)(u^2+4x)-4u(2-u)[(2-u)^2+b(x-1+u)]$. Here $\partial_xF=b(16x-4u+6u^2)>0$, and $F(u,1)\ge8b-\max_{0\le u\le1}4u(2-u)^3=8b-27/4>0$. Consequently $W\ge(1+4s^2)/\sqrt{1+bs^2}\ge1+2s$. The last inequality follows by squaring and using $b\le5/3$. The ordinary hybrid therefore matches or beats the standard switch throughout this bright regime. Any remaining advantage requires $1/4<s<1$.

## A gap for ordinary Gaussian controls

At $s=0.45$ and $m=0.171$, the switched distance is **0.228992236**. Every ordinary deterministic Gaussian intermediate operation maintaining the zero-drive vacuum obeys **$D<0.21645$**, including an arbitrary final measurement and arbitrary retained Gaussian ancillas. A sampled Gaussian receiver attains $D\simeq0.20866$. The upper bound includes all complex phases and memory outputs. The hypotheses differ only through the order coherence, so independent full-pair survival $\eta$ and conditional visibility $v$ give $D=\eta vD_{\rm sw}$. A product above **94.53%** suffices to beat the bound. Below **91.11%** the sampled ideal Gaussian receiver already wins.

To reduce the search, purify the ordinary Gaussian instrument and retain its environment. With zero input displacement, the pure vacuum in the second force's sensing mode factors from its memory. A fixed Gaussian unitary on the memory can bring its pure Gaussian state to vacuum. The whole dilation now maps vacuum to vacuum, so its linear action on a displacement is passive. Given $\alpha,\beta$, the nontrivial output coherent amplitudes, up to a fixed mode basis, are

$$
(t\alpha+\beta,\sqrt{1-|t|^2}\,\alpha).
$$

The Gaussian-intermediate restriction still allows arbitrary, including non-Gaussian, final decoding. Feedback that conditionally implements a different Gaussian unitary based on the data need not define a Gaussian operation overall.

For the continuous-parameter upper bound write $t=\cos\theta\,e^{i\phi}$. Hypothesis interchange, conjugation and a known output phase reduce both angles to $[0,\pi/2]$. At each pair of angles the centered two-mode output with normally ordered covariance $C$ has photon-number blocks $\Gamma_N[Q]/\det(I+C)$, $Q=C(I+C)^{-1}$, where $\Gamma_N$ is the symmetric $N$-particle matrix power. This follows by diagonalizing $C$ into independent thermal modes. The checker sums positive trace-norm upper bounds on both hypotheses' difference blocks through $N=14$. Every larger photon sector contributes at most the sum-probability tail of two geometric modes, each of mean $2s+2m$. Its bound is $0.001093$.

The mesh uses 25 values per angle, with rational sine and cosine and largest angular spacing at most $2/24$. In either angular coordinate, an output coherent amplitude vector $\delta$ has $\|\partial\delta\|,\|\partial^2\delta\|\le|\alpha|$. For each hypothesis, differentiating a coherent-state projector bounds its second derivative in trace norm by $M=2\sqrt s+2(1+\sqrt3)s$. The first-displacement commutator has trace norm $2\|\partial^2\delta\|$. The double commutator on vacuum has trace norm $2(1+\sqrt3)\|\partial\delta\|^2$, obtained in the zero-, one- and two-photon subspace. Bilinear interpolation of density matrices and convexity give an allowance $M/24^2<0.006599$. The largest grid value is $0.208658$. The checker also verifies the spectral residuals and includes a $0.0001$ numerical cushion. On this parameter box the sum of absolute entries of $Q$ is at most $2\|Q\|<1.12$, so the normalized symmetric-power recursion amplifies each block's maximum coefficient error by at most $1.12$ per step.

## What nonlinear ordinary control adds

A simple receiver preserves total photon number on every input. After the first pulse, test whether it contains at most four photons, retaining all coherences within this subspace. For accepted input number $n$, route the photons through a beamsplitter with amplitude transmission $t_n$ chosen coherently from $(1,0.7,0.35,0.25,0)$ for $n=0,\ldots,4$. The resulting isometry sends each $|n\rangle$ to the ordinary two-mode split Fock state for its $t_n$. Different input numbers occupy orthogonal total-number subspaces. Apply the second displacement to the transmitted mode. Read total output number $N$ and implement the two-hypothesis Helstrom measurement in its block for $N\le10$. Return a fair random answer on every other outcome. This rule charges every attempt and injects no extra sensing photons on either hypothesis.

| $s$ | $m/s$ | Finite number-preserving ordinary distance | Standard switched distance |
| ---: | ---: | ---: | ---: |
| 0.60 | 0.50 | 0.311760 | 0.304153 |
| 0.70 | 0.20 | 0.126007 | 0.124973 |

For reproducibility, after rephasing to real covariance, put $B=(1+s)^2-m^2$, $a=(s+H)/B$, $d=m/B$ and
$K=\left(\begin{smallmatrix}a&d&-d\\d&a&1-a\\-d&1-a&a\end{smallmatrix}\right)$.
For first-input numbers $n,p$, transmitted numbers $j,i$, and final sensing numbers $k=N-n+j,\ k'=N-p+i$, the difference kernel vanishes for $n+p$ even. Otherwise it is $2\langle n,k,i|\Gamma(K)|p,k',j\rangle/B$. This follows by integrating the coherent-state generating function against the Gaussian distribution. Its exponent is bilinear, $u^\mathsf{T}K v$, with $u,v$ the three generating variables on each side. The checker evaluates its exact finite coefficient recurrence and sums all retained blocks. Photon-number-selective cavity control has been demonstrated. The specific two-mode conditional splitter and block measurement remain proposed hardware. [Heeres et al., cavity state manipulation](https://doi.org/10.1103/PhysRevLett.115.137002) · [Reproduce the readouts and Gaussian-control bound](check_wavefront_direction.py)

At the same $s=0.45,\ m=0.171$ point as the Gaussian upper bound, a separate finite ordinary circuit attains **$D\ge0.229007202108$**, above the standard switch's **0.228992236071**. It preserves the zero-drive vacuum and uses a pump to populate up to 41 photons on selected excited components. Its mean second-port occupation is **0.36794** per trial, below the switch's 0.45. The mean positive increase in photon number supplied by the intermediate control is **0.13513**. This distinction between peak Fock reach, conditional pump cost and mean incident energy changes the interpretation of the Gaussian-control gap. A proof comparing all fixed-order controls throughout the intermediate brightness interval remains open. [Finite ordinary receiver and verification](wavefront-witness/README.md)

A passive permutation of two continuously driven haloscope cavities also cancels the ideal Weyl phase between the routed mode and its spare. The calculation presupposes a genuinely routable force transducer and stable common samples. [Physical port and exposure comparison](../../03-models/axion-cavities.md)
