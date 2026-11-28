# Measuring a signed angular correlation with two fresh specimens

When two contact pairs are available, entangling their order controls before the contacts reduces the best local summed mean-square error for the real and imaginary parts of a fourfold angular correlation from **1.5000 to 1.4571**. Both numbers allow a joint measurement and arbitrary quantum memory. This finite comparison applies near a material with zero fourfold correlation. A conventional receiver that can implement the same phase channel on its own register attains the same result. [Physical contact model and many-specimen limits](complex-fourfold.md)

Let $z=x+iy=\mathbb E e^{4i(\phi_A-\phi_B)}$. Each fresh specimen supplies two frozen equatorial spin-one inversions. Switching their order returns the spin to its initial extremal population and gives the order control the phase $4(\phi_A-\phi_B)$. Averaging preserves the control populations and multiplies $|1\rangle\langle0|$ by $z$. Denote this channel by $\mathcal D_z$ and its output on $|+\rangle$ by $\tau_z=(I+xX+yY)/2$. The bounds below count two independent specimens, each with one visit to each contact. The resource comparison concerns access to $\mathcal D_z$. It also applies to ordinary receivers with coherent control of the extremal spin levels under the angular law in the linked contact model.

| Use of the two independent specimens | Largest $\operatorname{tr} F$ at $z=0$ | Smallest locally unbiased summed mean-square error |
|---|---:|---:|
| Prepare and read each control separately, retaining classical outcomes | $2$ | $2$ |
| Prepare $|+\rangle$ twice and retain both $\tau_z$ qubits for any joint measurement | $8/3$ | $3/2$ |
| Choose the input of each $\mathcal D_z$ coherently, with arbitrary ancillary memory | $16(3-2\sqrt2)$ | $(3+2\sqrt2)/4$ |

Here $F$ is the ordinary classical Fisher information matrix of the final readout for $(x,y)$. The numbers are for one block, with both Cartesian components assigned unit weight. All three maxima have isotropic attaining measurements. The estimator $F^{-1}\nabla\log p$ at the origin is locally unbiased and attains the listed error there. The experiment with a preselected working point differs from estimating unknown parameters over an entire disk.

## The four possible outcomes

Choose $0<a<1$ and apply the two channels to the respective qubits of

$$
|\psi_a\rangle=
\sqrt{a/2}(|00\rangle+|11\rangle)+
\sqrt{(1-a)/2}(|01\rangle+|10\rangle).
$$

Measure in the basis consisting of the singlet and the following three orthonormal triplet vectors. Write $|T_0\rangle=(|01\rangle+|10\rangle)/\sqrt2$ and take $\theta=0,2\pi/3,4\pi/3$.

$$
|u_\theta\rangle=
\frac{e^{-i\theta}|00\rangle+|T_0\rangle+e^{i\theta}|11\rangle}{\sqrt3}.
$$

At the origin each triplet probability is $(1+a)/6$. Its gradient is $\frac43\sqrt{a(1-a)/2}(\cos\theta,\sin\theta)$. The singlet has probability $(1-a)/2$ and zero gradient. Consequently

$$
F=\frac{8a(1-a)}{1+a}I_2.
$$

The choice $a=1/2$ gives $|+\rangle|+\rangle$ and the middle row. Maximizing over $a$ gives $a=\sqrt2-1$ and the final row. The checker computes the outcome probabilities directly by averaging independent phase rotations on the input vector and verifies both coordinates of the score estimator. [Executable numerical checks](check_complex_orientation.py)

## Why an adaptive two-use receiver reaches the same upper bound

Purify the input and the intermediate operation. For deterministic phase gates $P_{\theta_i}=\operatorname{diag}(1,e^{i\theta_i})$, the final pure state before a fixed decoder expands as

$$
\sum_{s,t=0}^1e^{i(s\theta_1+t\theta_2)}|t\rangle|v_{ts}\rangle .
$$

Here $s,t$ label computational basis components at the two query inputs, and the vectors $v_{ts}$ include the receiver's memory. Give the receiver an extra flag initialized to $|+\rangle$. Conditional on flag value one, apply a known additional $\pi$ phase at both queries. Measuring this flag in the computational basis recovers with equal probabilities the original experiment at $z$ and the same experiment at $-z$. Their Fisher matrices at the origin coincide. Keeping the flag coherent therefore preserves at least the original available information.

In the coherent version each term carries $|+\rangle$ or $|-\rangle$ according to $s+t$ modulo two. Together with the last target value $t$, this makes all four terms orthogonal. A parameter-independent output isometry thus identifies the experiment with two parallel phase channels on a pure four-component input of amplitudes $\|v_{ts}\|$. Ancillas in an initially parallel experiment can likewise be absorbed into four orthogonal output vectors.

Now coherently flag the permutations that swap the two queries or complement both computational labels. Measuring the flag recovers an original experiment with the query labels swapped or $y$ reflected. Both operations preserve the Fisher trace at the origin. Retaining it makes the four input weights their averages over this group, by the same orthogonal-vector reduction. These weights are $a/2$ on $00,11$ and $(1-a)/2$ on $01,10$. Thus it suffices to bound the best measurement on the state used above. The argument uses the fact that the two specimens are fresh and share the same parameter.

At the origin the state and its first derivatives are block diagonal in the singlet and triplet sectors. The singlet carries zero derivative. Resolve these sectors and refine each triplet effect into rank-one terms $w|v\rangle\langle v|$ with $\|v\|=1$, steps that can only increase available information. Write $b=|\langle T_0|v\rangle|^2$. The outcome has probability $w[a+(1-2a)b]/2$. Cauchy–Schwarz on the adjacent triplet amplitudes bounds its contribution to $\operatorname{tr}F$ by

$$
8a(1-a)w\,\frac{b(1-b)}{a+(1-2a)b}.
$$

The fraction has second derivative $-2a(1-a)/[a+(1-2a)b]^3$. Completeness gives $\sum w=3$ and $\sum wb=1$, so concavity bounds the total by $16a(1-a)/(1+a)$. The three Fourier vectors attain equality. Taking $a=1/2$ proves the optimum for two stored $\tau_z$ states as well. For a separate one-pair measurement each outcome has form $p+d_xx+d_yy$ with $\|(d_x,d_y)\|\le p$, since the same phase channel exists for every $|z|\le1$. Summing gives $\operatorname{tr}F\le1$ per specimen, including classical adaptation. At large specimen number stored equatorial qubits can attain the matrix bound $F/N\to I_2$ at the origin through collective readout. [Multiparameter compatibility](https://arxiv.org/abs/1608.02634) · [Optimal estimation of equatorial mixed states](https://arxiv.org/abs/quant-ph/0510158)

## What the imaginary part measures

For a local planar quadrupole write $q=(Q_{xx}-Q_{yy})+2iQ_{xy}=|q|e^{2i\phi}$. Where both magnitudes are nonzero, $z$ is the average of $(q_Aq_B^*/|q_Aq_B|)^2$. Common rotations leave it invariant. A spatial reflection, or exchanging the labeled sites $A,B$, conjugates it. A domain pair with signed twist $\phi_A-\phi_B=+\pi/8$ gives $+i$, while the mirrored twist gives $-i$. Exchange-symmetric sampling erases this imaginary part. A material experiment therefore needs a labeled pair, a fixed viewing normal and a phase-quadrature calibration, for example a reference with known positive twist.

Fourfold orientational order has been measured by particle-resolved imaging in colloidal monolayers. In the smooth angular density $[1+2\operatorname{Re}(ze^{-4i(\phi_A-\phi_B)})]/(2\pi)^2$, an ideal observation of both angles gives $F=2I_2$ per specimen at the origin. The spin protocol would need a physical angle-to-contact coupling and an access constraint, such as an optically unresolved pair, to motivate an experimental comparison. [Colloidal fourfold order and direct orientation measurements](https://www.nature.com/articles/s41467-020-15723-w)
