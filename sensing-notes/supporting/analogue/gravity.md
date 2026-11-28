# Can a switch measure laboratory gravity or a curvature holonomy more efficiently?

**The closest direct experiment is atom-interferometric gradiometry.** A fixed-order atom-interferometer protocol senses a static tidal potential with one visit to each of two regions and exactly the requisite mixed spatial difference. A switch of the two frozen potential phases gives a dark-port probability of zero for every value of the gradient. There is a separate, viable application to correlated fluctuations of two quadratic transducers. Newtonian gravity can supply one term of that model, but the data and controls in existing gravity experiments do not give its two correlated, coherently routable channels.

## Static gravity and the actual resource

Take one atom of mass \(m\), two regions centered at \(z,z+b\), interrogation time \(T\) in each, and interferometer arm separation \(\ell\). In the frozen-position limit the gravitational operation in region \(i\) is \(A_i=\exp[-imT\Phi(z_i+X)/\hbar]\). Both operations are functions of the same position operator, even if the two potential profiles are unknown. They commute exactly. Stationary classical randomness in the potential profiles preserves this conclusion conditionally on each realization.

Prepare a superposition of two narrow packets at local positions \(0,\ell\). Exchange their positions between the two exposures and recombine at the end. In fixed order this gives the phase, up to the port sign,

\[
\phi=\frac{mT}{\hbar}\{\Phi(z+b+\ell)-\Phi(z+b)-\Phi(z+\ell)+\Phi(z)\}.
\]

For \(\Phi(z)=\Phi_0+g_0z+\Gamma z^2/2\), this is exactly \(mT b\ell\,\Gamma/\hbar\). At quadrature, the per-detected-atom Fisher information about \(\Gamma\) is \(V^2(mTb\ell/\hbar)^2\) for fringe visibility \(V\). The constant and linear potential are rejected by the same experiment. This uses the same two region encounters as the switch, one atom and \(2T\) of field exposure. The calibrated packet-splitting, transport and recombination pulses and the occupied baseline must be charged in a clock-time or physical-size comparison. In a freely propagating light-pulse instrument the arm separation is time dependent, with the phase obtained by integrating the potential difference.

Asenbaum and colleagues measured a tidal phase with a 16 cm spatial superposition in a dual light-pulse interferometer. Rosi and colleagues compared three equally spaced atom clouds to measure a difference of adjacent gravity gradients. The latter paper's term *gravity-field curvature* denotes a second spatial derivative of acceleration. The Newtonian tidal tensor is the first derivative of acceleration, or the Hessian of the potential up to the sign convention. These are different physical observables. [Asenbaum et al.](https://doi.org/10.1103/PhysRevLett.118.183602) · [Rosi et al.](https://doi.org/10.1103/PhysRevLett.114.013001)

**Free-flight check.** Keeping kinetic energy can give order interference. For locally uniform accelerations with Hamiltonians \(P^2/(2m)+mg_iX\) and equal durations \(T\), write \(\Delta=g_A-g_B,\ \bar g=(g_A+g_B)/2\). With \(U_{g}\) the indicated propagator, the switch coherence for the overlap \((U_AU_B)^\dagger U_BU_A\) is

\[
C=e^{-imT^3\bar g\Delta/\hbar}
       \operatorname{Tr}\!\left[\rho\,e^{iT^2\Delta P/\hbar}\right].
\]

To verify this, factor each propagator into a Weyl displacement by \((-gT^2/2,-mgT)\), followed on the right by free propagation. The products' Weyl composition phases proportional to \(g_Ag_B\) coincide. Their final momenta coincide and their final positions differ by \(-T^2\Delta\). The remaining overlap phase is \(-mT^3\bar g\Delta/\hbar\). For known \(\bar g\) this is a mixture, over the prepared momentum distribution, of ordinary differential accelerometer phases \(mT\ell(P)\Delta/\hbar\) with signed arm separation \(\ell(P)=T(P/m-\bar gT)\). This is a comparator when those spacetime areas and trajectories are available. A measured nonzero fringe from the free-flight model alone establishes neither a fixed-order lower bound nor a gain over an optimized gradiometer.

## What a closed transport loop measures

Let \(U_x(z)\) and \(U_y(z)\) transport a state from location \(z\) along adjacent sides of a rectangle of widths \(a,b\). The two routes use \(U_y(z+a\hat x)U_x(z)\) and \(U_x(z+b\hat y)U_y(z)\). The links in second position are evaluated at displaced base points. The small-loop curvature includes both the derivatives of the connection and its commutator. A fixed-box group commutator \(B^\dagger A^\dagger BA\) gives the physical plaquette only under suitable translation and frame identifications. A constant Abelian field is a counterexample: in the gauge \(\mathcal A_x=0,\mathcal A_y=Bx\), both base-point links at \(x=0\) have trivial transport, but the closed rectangle has flux \(Bab\). Likewise, a local freely falling frame can set the gravitational connection to zero at a point with nonzero Riemann curvature. A physical two-path loop already compares the transports around the actual sides. A four-link fixed-order traversal is a valid alternative when inverse links are available, with every traversal counted.

For a **translation-invariant synthetic SU(2) experiment** where the two fixed links do define the intended loop, write \(A=a_0 I-i\mathbf a\cdot\boldsymbol{\sigma}\), \(B=b_0I-i\mathbf b\cdot\boldsymbol{\sigma}\). The switched dark-port probability is

\[
p_{\rm sw}=\tfrac14\operatorname{Tr}\rho[A,B]^\dagger[A,B]
           =|\mathbf a\times\mathbf b|^2 .
\]

If the two rotation axes are confined to a known plane, pass half of one Bell pair through \(BA\) in ordinary order. Project onto the Bell vector associated with the Pauli operator normal to that plane. The Pauli-vector component of \(BA\) is \(a_0\mathbf b+b_0\mathbf a+\mathbf b\times\mathbf a\), so the click probability is **exactly** \(p_{\rm sw}\) for all angles and all in-plane axes. This is an equality of finite-parameter likelihoods with one call to each unknown device, no inverses and an ancilla qubit. If the two axes have unrestricted orientation, use an independent Bell probe for each device and project their two Choi vectors onto the antisymmetric subspace of the traceless-Pauli sector. The probability becomes \(p_{\rm sw}/2\), since the squared antisymmetric norm is \((|\mathbf a|^2|\mathbf b|^2-(\mathbf a\cdot\mathbf b)^2)/2\). For testing zero versus small \(p_{\rm sw}\), that ordinary scheme needs at most about twice as many pairs in the rare-click limit. It is not a uniform Fisher-information bound near \(p_{\rm sw}=1\), nor a bound for an arbitrary joint target/control readout. The 2021 cold-atom Yang-monopole experiment measured a synthetic non-Abelian holonomy through controlled cycles in parameter space. [Sugawa et al.](https://doi.org/10.1038/s41534-021-00483-2)

## A physically identifiable bridge to a quadratic transducer

For two small longitudinal displacements \(x_b,x_c\) of masses separated by \(R\), expansion of \(-Gm_bm_c/(R+x_c-x_b)\) contains \(+2Gm_bm_c x_bx_c/R^3\) as well as equilibrium and local terms. In units \(x_j=\sqrt{\hbar/(m_j\omega_j)}\,Q_j\), the cross coupling has strength \(\lambda_g=2G\sqrt{m_bm_c}/[R^3\sqrt{\omega_b\omega_c}]\) in \(H/\hbar=\lambda_g Q_bQ_c\). A known quarter-period rotation of oscillator \(b\) conjugates \(Q_bQ_c\) to \(P_bQ_c\), up to sign. This is the right operator algebra for the Gaussian QND model. [Krisnanda et al.](https://doi.org/10.1038/s41534-020-0243-y)

The positive model needs the correlation between weak couplings in **two separately addressable visits**. It also needs a shared hidden active mode, a large carrier \(L\) precisely at that mode, the same realization across both alternative routes, and time and energy sufficient to implement the gates. If only one gravitational chamber is supplied and the other device is a calibrated transducer, controlled application of that known device before or after an unconditional single gravity exposure exactly simulates the switch. If two identical source distributions are measured with known accessible quadratures, the strongest ordinary comparator includes differential readout and deliberate nonclassical excitation. The exponents for many hidden oscillator pairs cannot be assigned to the few independent entries of a local three-dimensional tidal tensor.

Gravitational coupling has been measured between driven resonant beams. A November 2026 preprint reports a microwave optomechanical force measurement using an 87 mg source mass and a 1.3 mg test mass. These are direct gravitational force measurements with driven sources and identified detector modes. A synthetic switch of parametric oscillator gates would test a different physical access model. [Brack et al.](https://doi.org/10.1038/s41567-022-01642-8) · [Herbst et al., preprint](https://arxiv.org/abs/2611.08619)

## The analogue black-hole experiment

The acoustic-horizon experiment measured the correlation spectrum of emitted Hawking phonons and their partners. For an ideal single lossless frequency bin with two-mode squeezing parameter \(r\), the occupation of one output has geometric distribution with mean \(\sinh^2r\). Counting that single mode achieves \(F_r=4\) for \(r>0\), the pure-state quantum Fisher information of the pair. Two identical, coherently accessible squeeze gates commute and give \(S_2(2r)\) in either order, with \(F_r=16\) on vacuum. A laboratory state source supplies emitted samples, not automatically two reversible scattering gates. A new experiment could compare correlations of separately controlled mode-mixing sections, but neither a faster estimate of the Hawking spectrum nor a direct gravitational advantage follows from their analogy. [Muñoz de Nova et al.](https://doi.org/10.1038/s41586-019-1241-0)
