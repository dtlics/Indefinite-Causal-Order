# Can a switch measure an angle inside a randomly oriented molecule?

A molecule in a powder supplies a genuine unknown three-dimensional orientation. The sensing result depends on what the probe couples to. **Electric quadrupole evolution admits an exact ordinary simulation. Two independently gated, unread magnetic moments can retain a finite switch advantage.** A radical between two magnetic ions is a candidate for the magnetic geometry. Independent, coherently orderable gates on a single such molecule remain an experimental requirement. [Calculations](check_powder_axes.py) · [Existing magnetic alignment certificate](../02-open-systems/spin-axes.md)

## Electric quadrupoles give an exact comparison

Let \(S\) be a spin-\(3/2\) nucleus in zero applied magnetic field. A static axial electric-field gradient of director \(n\) gives a Hamiltonian proportional to

\[
Q_n=(n\cdot S)^2-\tfrac54I .
\]

This is a physical rotation of the gradient relative to a nuclear spin. In particular \(Q_{-n}=Q_n\). The spin-\(3/2\) Clifford identity gives

\[
Q_n^2=I,\qquad \tfrac12\{Q_n,Q_m\}=yI,\qquad y=P_2(n\cdot m)=\tfrac12[3(n\cdot m)^2-1].
\]

For \(|y|<1\), \(Q_n\) and \((Q_m-yQ_n)/\sqrt{1-y^2}\) are anticommuting involutions. They act as two Pauli matrices with twofold multiplicity. Thus the molecule supplies an exact effective qubit for this pair, but with overlap \(y\) between *rank-two* couplings. A single isolated spin \(1/2\) has no electric quadrupole moment. Spin-\(3/2\) nuclear quadrupole resonance has been measured in both powder and single-crystal potassium chlorate. [Spin quadrupoles and time reversal](https://doi.org/10.1103/PhysRevLett.61.1329) · [Potassium chlorate measurements](https://arxiv.org/abs/2507.12279)

Suppose a receiver can choose the order of two static gradient configurations, receiving each for the same calibrated duration on both paths. For pulses \(A=(I-iQ_n)/\sqrt2,\ B=(I-iQ_m)/\sqrt2\), a switch with a maximally entangled spin probe gives the Bell-return, symmetric traceless and antisymmetric outcome probabilities

\[
(1-y)^2/4,\qquad (1+y)/2,\qquad (1-y^2)/4 .
\]

An ordinary receiver gets this **same distribution at each individual orientation**. With \(J=e^{-i\pi S_y}\), put \(\mathcal R(M)=JM^TJ^\dagger\) in the \(S_z\) basis. This linear transposition reverses multiplication and sends each \(S_i\) to \(-S_i\). Consequently \(\mathcal R(U)=U\) for evolution under any one static electric quadrupole, including a biaxial one. Write \(C=BA\), so \(\mathcal R(C)=AB\). Sending half a maximally entangled pair through \(A\) followed by \(B\) supplies the normalized operator vector \(|C\rangle\!\rangle\). A swap of its two spins realizes transpose, and two known single-spin rotations implement the \(J\) factors. Controlled on a route qubit, these operations produce both order amplitudes. This costs one forward encounter with each gradient and one spectator spin.

For a fresh isotropic orientation, this ordinary receiver can also simulate the *entire averaged switch channel*, acting on an arbitrary spin, route and memory. Apply the controlled vector transformation above to the program using the actual input route as control. Teleport the actual spin through it using the covariant Bell measurement with effects \(d^2|D(g)\rangle\!\rangle\langle\!\langle D(g)|\,dg\), where \(d=2S+1\) and \(D(g)\) is the irreducible spin rotation. Schur orthogonality resolves the identity. Choose the conjugate Bell-basis convention so outcome \(g\) inserts \(D(g)\) on the input. Undo that rotation on the output. This conjugates both order amplitudes by the same physical rotation, which preserves the powder ensemble. For spin \(3/2\), the 24 rotations of a cube already give a finite Bell measurement; the verifier checks its resolution of identity. Independent captures thus allow arbitrary coherent memory. A single crystallite reused throughout a coherent run has a different joint distribution. The pointwise Bell-probe result still holds there.

## How an ordinary spectrometer observes the angle

Deuterium is spin 1. Two-dimensional exchange NMR measured two-site reorientation in dimethyl sulfone and six-site reorientation in hexamethylbenzene using the ridges of the powder spectrum. In the axial high-field approximation a gradient produces frequency \(d_i P_2(e_z\cdot Rn_i)\). For a common, randomly oriented crystallite its cross moment is

\[
E_R[P_2(e_z\cdot Rn)P_2(e_z\cdot Rm)]=P_2(n\cdot m)/5 .
\]

This ordinary two-time observable is linear in the same structural parameter \(y\). A natural molecular jump changes the configuration chronologically and has a stochastic dwell. Giving a switch both stationary configurations in either order is additional control. A powder contains many orientations in parallel, while independently refreshed single-specimen trials require new crystallites or documented reorientation between trials. Rotation during a gate changes the propagator. The NMR measurement used an ensemble and a pulse sequence, so its spectra do not determine a one-spin runtime comparison. [Deuteron exchange NMR](https://www.sciencedirect.com/science/article/pii/0022236488902193) · [Dimethyl-sulfone exchange kinetics](https://pubmed.ncbi.nlm.nih.gov/8784956/)

The analogous optical observable has been measured. For real transition dipoles \(n,m\) let \(q=(n\cdot m)^2\), and for the two laboratory polarizations let \(u=(e\cdot f)^2\). Isotropic averaging gives

\[
E_R[(e\cdot Rn)^2(f\cdot Rm)^2]=[2-q+(3q-1)u]/15 .
\]

Parallel and perpendicular settings therefore give cross-peak anisotropy \((3q-1)/5\) for the corresponding isolated pathway. Polarized 2D infrared spectroscopy of a dipeptide in water reported two possible carbonyl transition-dipole angles, \(49^\circ\) and \(131^\circ\). An optical transition dipole's sign depends on the phase convention for the molecular eigenstates. A dipole coupling projects a real-space vector onto the electric field; it does not rotate a photon's Bloch vector about that real-space axis. Comparing the photon dose of a hypothetical switch to this measurement would require its collection efficiency, nonlinear response and pulse intensities. [Dipeptide experiment, Table 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC1304930/) · [Polarization-selected 2D IR pathways](https://pmc.ncbi.nlm.nih.gov/articles/PMC58718/)

## A magnetic spin-\(1/2\) target that can retain the gain

Consider a central spin coupled sequentially to two body-fixed Ising doublets through \(H_i=\hbar g_i\,\sigma_{n_i}\otimes Z_i\). The hidden doublet eigenvalues are \(s_i=\pm1\). For a dipolar source oriented along \(u_i\) at displacement \(r_i\), the field direction is proportional to \((3\hat r_i\hat r_i^T-I)u_i\). It rotates with the body in ordinary three-dimensional space. The measured angle is between the **local fields**; conversion to a bond angle needs the two coupling tensors. Assume independent balanced signs, fixed for both possible orders, no direct readout or reversal of these signs, and one compulsory, separately selectable window per source. At \(g_i t_i=\pi/4\), tracing the doublet gives \((\rho+\sigma_{n_i}\rho\sigma_{n_i})/2\). This is exactly the qubit case of the alignment certificate. At \(\theta=45^\circ\) the one-pair switch alarm is **12.5%** versus **7.03125%** for the optimal ordinary detector, both with zero false alarms on aligned axes. A coherent bypass of the physical interaction, if available, needs its own calibrated channel model. [Exact two-query theorem and interface](https://github.com/dtlics/Indefinite-Causal-Order/blob/358bc83a999e6f9e406d2716cae73f935017d8ed/research/topics/nr-noisy-recovery/alignment.md)

There is a finite allowance for source correlations. Suppose the sign law is \((1+\gamma s_A s_B)/4\), independent of the common powder frame and the structural hypothesis. This is a mixture of the independent law with weight \(1-|\gamma|\) and a residual with weight \(|\gamma|\). The switched dark probability \(\sin^2\theta/4\) holds for all four sign choices. Any zero-false-alarm ordinary strategy must stay dark under both mixture components on the aligned specimen. On the residual branch, give it the signs and the common reference rotation. Only the second unitary changes between the aligned and tilted alternatives. Its relative eigenphases have cosine \((1+\cos\theta)/2\), so one use has unambiguous alarm probability at most \(1-[(1+\cos\theta)/2]^2\). The ordinary upper bound is the weighted sum of that number and \(9\sin^2\theta/64\). Thus the switch retains a strict gain whenever

\[
|\gamma|<\frac{7(1+\cos\theta)}{39+7\cos\theta}.
\]

For \(45^\circ\), the threshold is **27.19%**. At 20% correlation the ordinary upper bound is **11.054%** against the same 12.5% switch. This is a sufficient tolerance under the specified contact model.

A radical-bridged dysprosium dimer provides a real unpaired electron coupled to two magnetic ions. The reported strong antiferromagnetic exchange also makes independence a material question. Muon spin measurements in helicoidal dysprosium show that a genuine spin \(1/2\) can sample successive local-field directions as it hops. The cited experiments supply magnetic coupling and orientational sensitivity. Neither demonstrated independent order control on two calibrated contacts of one random specimen. [Radical-bridged dimer](https://pmc.ncbi.nlm.nih.gov/articles/PMC12498250/) · [Site-dependent local fields in dysprosium](https://www.jetp.ras.ru/cgi-bin/dn/e_064_01_0174.pdf)

If the two equal-strength sources act **simultaneously**, an ordinary Bell probe has frequencies proportional to \(\sqrt{2\pm2\cos\theta}\). With independent balanced signs and \(gt=\pi/2\) its alarm is exactly dark on aligned fields and fires with probability

\[
\tfrac12\{\sin^2[\pi\cos(\theta/2)]+\sin^2[\pi\sin(\theta/2)]\}.
\]

At \(45^\circ\) this gives **46.315%**. It spends twice as much interaction area on each source as the switched protocol, but occupies the same elapsed sample dwell as two serial quarter contacts. This comparison matters for magnets whose two couplings are always present and for experiments where acquisition time sets the cost.

## Adding a weak signed magnetic field to a quadrupole

In the spin-\(3/2\) model, add a co-rotating magnetic field collinear with each gradient axis: \(U_n(a,b)=\exp[-iaQ_n-ib\,n\cdot S]\), with dimensionless areas \(a,b\). Now \(\mathcal R(U_n(a,b))=U_n(a,-b)\). A pulse with \(b=k\pi\) changes by only a known scalar under reversal, allowing the exact ordinary simulator after a route-phase correction. Reversing an arbitrary unknown field is an extra physical operation. The Wigner antiunitary itself also conjugates \(i\); the Bell-vector circuit implements the linear matrix transposition \(\mathcal R\), without applying an antiunitary to a probe.

Write \(C_\pm=B_\pm A_\pm,\ D_\pm=A_\pm B_\pm\) using the two simultaneous signs of the magnetic terms. The ordinary simulator generates \(C_+,D_-\). A proper spatial half-turn sends both axes to their negatives, so the isotropic distribution also contains the sign-reversed realization. The average diagonal route blocks agree exactly. For input off-diagonal route block \(X\), the difference of the two average off-diagonal outputs is

\[
\tfrac12 E[(C_+-C_-)X(D_+-D_-)^\dagger].
\]

Since \(\|X\|_1\le1/2\) for a density matrix, the worst trace distance, including any external entanglement, is at most \((d_A+d_B)^2/4\), with \(d_i=2\max_{m_z}|\sin(b_i m_z)|\). For small magnetic areas it is at most \( (3/2)^2(|b_A|+|b_B|)^2\). Parallel axes with equal \(b\) show the quadratic order for this receiver: the true dark probability is zero, while its simulation gives \([1-(\cos2b+\cos6b)/2]/2=5b^2+O(b^4)\), or 4.865% at \(b=.1\).

There is also a limitation of *every* receiver that saves only the unsplit forward Bell product \(|BA\rangle\!\rangle\). At \(a=\pi/4,\ b=.1\), parallel axes give a full-rank powder-averaged forward program. Indeed the diagonal of \(U_z^2\) has nonzero components in each of the operator tensor ranks \(0,1,2,3\), whose rotation orbits span all 16 dimensions. Any positive measurement effect on this program with zero nominal dark probability must vanish. At perpendicular axes the true switch dark probability is **18.755%**. An ordinary receiver can instead save each individual gate's Bell output and compare the two by a swap test. The antisymmetric outcome has probability \((1-|\operatorname{Tr}(A^\dagger B)/4|^2)/2\), zero for aligned axes and **46.952%** for this same perpendicular pair. The single-product obstruction therefore does not demonstrate an operational advantage. Whether another signal or readout gives a general switched advantage for this hybrid spin-\(3/2\) sensor remains open.
