# Linewidth of a rotating vector field from two fixed-area spin contacts

Two equal-area spin rotations about correlated, hidden directions can estimate the linewidth of an isotropically rotating vector. At a calibrated pulse area, a switch extracts **at least 9.92% more Fisher information per fresh specimen pair** than any single-pair ordinary receiver, even if that receiver chooses a different sampling lag, keeps arbitrary ancillas, and can coherently bypass either contact. If a spin enters each contact and an ordinary receiver instead keeps quantum memory across arbitrarily many fresh pairs, the guaranteed improvement after optimizing its lags is **1.39%**. Both comparisons remain strict at 98% order visibility. They cover different sets of controls.

The result applies to *addressable* realizations of the two rotations. A two-time sample of an evolving field cannot be visited backward in laboratory time. A model experiment can hold both rotations in separately addressable modules correlated by the diffusion law. A frozen spatial field with the same correlation propagator is another possible specimen. The calculation establishes a sensing advantage conditional on these access assumptions. It does not establish a laboratory technique for storing an unobserved magnetic-field snapshot.

## Sensed quantity and preparation

Let \(n,m\) be unit vectors separated by lag \(\tau\) along stationary isotropic rotational diffusion on the sphere with generator \(D\Delta_{S^2}\). A fresh pair starts at a uniformly distributed direction. Write \(z=n\cdot m\), \(x=\exp(-2D\tau)\). The spherical harmonics give
\[
 \mathbb E z=x,\qquad \mathbb E P_2(z)=x^3,\qquad
 y=\mathbb E z^2=(1+2x^3)/3 .
\]
Each Cartesian component has an exponential autocorrelation with angular-frequency half-width \(2D\). Estimating \(\log D\) has the same information as estimating the log half-width. Brownian rotation of a physically rotating magnetic moment supplies a motivation for this law. Internal moment switching, anisotropic diffusion, variations of field magnitude and finite pulse averaging change the model. Single-particle nanorod measurements provide an optical example of determining rotational diffusion through angular correlation harmonics. [Sphere propagator](https://pmc.ncbi.nlm.nih.gov/articles/PMC5453791/) · [Magnetic-particle rotation measurements](https://pmc.ncbi.nlm.nih.gov/articles/PMC11530308/) · [Rotational diffusion measured from optical anisotropy](https://doi.org/10.1021/acsnano.3c03392)

The two contacts have the same physical law, \(U_n=\sqrt{1-q}\,I-i\sqrt q\,n\cdot\sigma\) and \(U_m\) of the same form. Here \(q=\sin^2(\phi/2)\) sets the known rotation angle, with \(0<\phi\leq\pi\). The marginal channel of each contact is identical and independent of \(D\). The two unitary realizations within a pair are correlated. Both coherent histories experience the same pair of unitary realizations.

Send half a Bell pair through the two contacts with a balanced order-control qubit. On exit distinguish the original Bell state from its orthogonal complement and measure the order in the \(X\) basis. Set \(p=1-q\). There are three nonzero bins:

| Registered event | Probability |
|---|---:|
| Original Bell state, either order port | \(S=p^2-2pqx+q^2 y\) |
| Orthogonal Bell sector, symmetric order | \(P=2pq(1+x)\) |
| Orthogonal Bell sector, antisymmetric order | \(K=q^2(1-y)\) |

The scalar part of the product is \(p-qz\). Its order-even vector amplitude is proportional to \(\sqrt{pq}(n+m)\), and its order-odd vector amplitude to \(q(n\times m)\). This is why both orientational moments contribute. For probabilities \(w=(S,P,K)\), the Fisher information in \(x\) is \(\sum_i (\partial_x w_i)^2/w_i\), using \(y'=2x^2\). Multiplication by \(x^2\log^2 x\) converts it to information in \(\log D\) at fixed laboratory lag. A calibrated visibility \(V\) mixes \(P,K\) with crossover probability \((1-V)/2\); \(S\) is summed across ports.

At \(q=11/20\), choose \(x=17/40\) at the nominal linewidth, equivalently \(2D\tau=-\log(17/40)\). The switch achieves \(F_{\log D}=0.2358669046\) at full visibility and \(0.2339670072\) at \(V=0.98\). For local estimation the ordinary receiver can tailor its lag to the same nominal parameter.

| Ordinary controls at this fixed \(q\) | Certified supremum bound on \(F_{\log D}\) per pair over all lags | Guaranteed switch ratio | Guaranteed ratio at \(V=0.98\) |
|---|---:|---:|---:|
| Arbitrary one-pair qubit circuit | 0.213773305 | 1.10335 | 1.09446 |
| Arbitrary one-pair circuit, including coherent vacuum bypass | 0.214574640 | 1.09923 | 1.09037 |
| Occupied qubit contacts, arbitrary coherent memory across consecutive fresh pairs | 0.232631310 | 1.01390 | 1.00574 |

The single-pair rows permit arbitrary memory within the pair and measurement followed by classical adaptation between pairs. The final row allows a collective final measurement, different lags for different pairs and classical selection based on past records. Pairs are completed consecutively. Joint coherent control of the chosen lags and cross-pair coherent memory combined with public vacuum bypass are outside the certified rows.

If the lag itself is fixed, the gaps can be larger. At \(q=11/20,\ x=17/40\), \(F_x=1.78353027\) for the switch versus at most 1.54281659 for any single-pair receiver with bypass, a **15.60%** gain. At \(q=5/8,\ x=1/4\), \(F_x=1.50235884\) versus at most 1.35202175 per pair even with inter-pair quantum memory on occupied-qubit ports, an **11.11%** gain.

**Estimating pulse strength from the same data.** A pulse area fixed by the specimen or apparatus need not be known perfectly. Fit \(q\) and \(x\) jointly from the three bins, using the ordinary two-parameter Fisher matrix \(I_{ab}=\sum_i(\partial_a w_i)(\partial_b w_i)/w_i\). The effective information in \(x\) is \(I_{xx}-I_{xq}^2/I_{qq}\). At true \(q=11/20,\ x=93/200\), the effective \(F_{\log D}\) is 0.21657239 ideally and **0.21521372 at 99.5% visibility**, both above the all-lag coherent-bypass bound 0.21457464 even when the ordinary receiver is given \(q\). At the fixed-lag point \(q=5/8,\ x=1/4\), the switch achieves effective \(F_x=1.46415006\) at **90% visibility**, above the known-\(q\) bounds 1.35202175 for occupied-port coherent memory and 1.44310312 for single-pair coherent bypass. The pulse strength and visibility are stationary here, and the visibility is calibrated.

## Resource checks

* **Half-turns.** At \(q=1\) the symmetric and antisymmetric switch probabilities are \(y,1-y\). An ordinary Bell-return test after \(U_mU_n\) has exactly the same law for every relative-axis distribution. These rotations erase the rank-one moment. The gain above requires the scalar and vector amplitudes of a partial rotation.
* **Tunable pulse areas.** If arbitrary pulse areas cost the same, an ordinary half-turn test at \(x=3/4\) already yields \(F_{\log D}>0.2487\), greater than the highlighted switch's 0.23587. The fixed-area constraint matters.
* **Acquisition time.** A parallel ordinary singlet exposed once to each rotation returns with probability \(p^2+2pqx+q^2y\). For \(\tau\downarrow0\), its information per dimensionless waiting time \(F_{\log D}/(2D\tau)\) tends to \(2q\). At \(q=11/20\) this is 1.1; the indicated switch lag gives about 0.276. The pair-count comparison assumes the specimen or contacts limit acquisition. It does not establish a gain per elapsed second for instantaneous pulses, cost-free resets and unlimited fresh pairs.
* **Temporal and spatial access.** The diffusion law concerns the hidden classical directions. It does not supply routing or storage. Successive pulse times on one continuously evolving specimen require a model of what form of quantum access is available. Fresh random directions across different pairs and a common field realization in both order histories are used throughout.

## Checking the ordinary bound

Use the unnormalized Choi convention and tensor order \(A_i,A_o,B_i,B_o\). Write \(v_{ij}=|\sigma_i\rangle\!\rangle\otimes|\sigma_j\rangle\!\rangle\), with \(\sigma_0=I\). The scalar, antisymmetric and symmetric-traceless sectors of the double-Pauli space have projectors \(P_0,P_1,P_2\). Set \(s=\sum_{i=1}^3v_{ii}\); thus \(P_0=ss^\dagger/12\). The normalized scalar basis is \(v_{00}/2,s/\sqrt{12}\). In this basis the scalar block of \(J\), the averaged two-slot Choi operator, is
\[
 4\begin{pmatrix}p^2&-pqx/\sqrt3\\-pqx/\sqrt3&q^2y/3\end{pmatrix}.
\]
Each single-Pauli pair \(v_{i0}/2,v_{0i}/2\) carries \((4pq/3)\left(\begin{smallmatrix}1&x\\x&1\end{smallmatrix}\right)\). The double-Pauli spin-one and spin-two weights are \(2q^2(1-y)/3,\ 2q^2(3+y)/15\). These are all blocks. In particular \(y-x^2=(1-x)^2(1+2x)/3>0\) at finite positive lag. The checker uses their explicit matrix inverse.

For a tangent \(\dot J\), choose a real skew gauge \(A\) and \(Q=\dot J/2+A\). If the positive performance operator \(H=4QJ^{-1}Q^\dagger\) satisfies \(\mathrm{Tr}_{B_o}H\preceq Y\otimes I_{B_i}\) with \(Y=y_s P_I+y_t(I-P_I)\), \(P_I=|I\rangle\!\rangle\langle\!\langle I|/2\) on the first slot, the two causal trace conditions bound every ordinary Fisher information by \((y_s+3y_t)/2\). To see the metric bound, purify \(J=CC^\dagger\) with tangent \(\dot C=Q(C^{-1})^\dagger\). For any normalized tester, tracing over the inaccessible purification cannot raise the output Fisher information, which is bounded by the tester contraction of \(4\dot C\dot C^\dagger\). For tensor products of consecutive pairs, choosing \(\mathrm{Tr}_{B_o} Q=0\) cancels the off-diagonal inner products between derivative placements. Contract the normalized continuation after the later placement, then trace its final output. Each surviving diagonal term obeys the one-pair bound for its own lag and input memory. The same argument works conditionally with a classical lag register.

For coherent bypass use a qutrit vacuum with unit transmission phase outside the occupied spin and the calibrated active \(SU(2)\) phase. The local Choi lift \(L\) leaves the three Pauli vectors embedded in the signal and sends the signal identity Choi vector to \(|I\rangle\!\rangle+|vv\rangle/\sqrt p\). Qutrit performance is the congruence of \(H\) by \(L\otimes L\). The vacuum second-input block requires the extra inequality \(Y\succeq ZHZ^\dagger/(4p)\), where \(Z=I_4\otimes\langle\!\langle I|\). The first-input dual gains the vacuum cost \(y_s/(2p)\). The checker takes the larger of this cost and the active-input cost. All extra constraints are checked for the bypass rows.

**How the continuum of lags is certified.** On each subinterval \([a,b]\) of \(x\in[0,19/20]\), concavity gives \(-x\log x\leq c+x(\ell-1)\), where \(c=(a+b)/2\) and the rational number \(\ell\) bounds \(-\log c\) from above. The checker verifies the log bound using its convergent atanh series with a rational remainder. The pair \((J,[c+x(\ell-1)]J'_x)\) is a cubic polynomial in \(x\), so it is a convex combination of four explicitly computed Bernstein control pairs on that interval. The same skew gauge and dual matrix work for all four control pairs. Matrix fractional convexity of \(QJ^{-1}Q^\dagger\) then proves the bound for every intermediate \(x\), as does the equivalent Schur-complement inequality. Rescaling the tangent and gauge downward yields the physical log-linewidth tangent with the same bound. There are 13 intervals for a reset qubit, 25 for a reset coherent-bypass port and 36 for the coherent-memory bound.

For \(x\in[19/20,1)\), a single analytic gauge bounds the tail. In the checker notation set \(A=pq(K_0+K_1)/6\), where \(K_0=v_{00}s^\dagger-sv_{00}^\dagger\) and \(K_1=\sum_i(v_{i0}v_{0i}^\dagger-v_{0i}v_{i0}^\dagger)\). It has zero last-output trace. Substituting the scalar and vector blocks above with the \(x\)-tangent gives the only nonzero eigenvalues of \(H\):
\[
 \frac{16q^2}{3}\!\left(1+\frac{3x^2}{1+2x}\right),\quad
 \frac{16pq}{3(1-x^2)},\quad
 \frac{4q^2x^4}{1-x^3},\quad
 \frac{8q^2x^4}{15(3+y)}.
\]
The ordinary tester's trace is four. The same factor bounds its contraction with the lifted identity under bypass because \(\|\mathrm{Tr}_{\rm out}LL^\dagger\|=\max(2,1/(2p))=2\) here. Multiplying four times the largest eigenvalue by \(x^2\log^2 x\leq(1-x)^2\) bounds the whole tail below 0.136. At \(\tau=0\) the two rotations coincide and the outcome distribution is independent of \(D\).

The [exact checker](check_coherent_rotational_linewidth.py) uses Python's standard library, the [rational witness data](rotational_linewidth_witnesses.json), and the package's [sparse matrix routines](../../03-models/check_elliptical_filter_axes.py). It verifies the order bounds by rational positive-semidefinite tests. Numerical gauge optimization was used only to find candidate witnesses.
