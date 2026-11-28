# Measuring the relative axes of two elliptical retarders per absorbed photon

At 95% transmission per film, a quantum switch obtains **at least 6.29% more local information per absorbed photon** about the angle between two polarization axes than any one-pair definite-order receiver in the model below. The ordinary receiver can put the photon in a coherent bypass at each film, use arbitrary ancillas, and choose its second input after the first traversal. A finite two-angle test also gives a **4.54% gain in reduction of mean squared error per absorbed photon**. [Exact certificate](check_quarter_wave_dose.py)

## Film model

Each film has a known positive quarter-turn retardance on the Poincaré sphere. Its Jones matrix is \(U_n=(I-i\,n\cdot\sigma)/\sqrt{2}\) or \(U_m=(I-i\,m\cdot\sigma)/\sqrt{2}\). Their eigenpolarizations may be elliptical. The signal \(x=n\cdot m\) is signed, with calibrated fast-axis conventions. Each fresh film pair shares a hidden, uniformly random three-dimensional rotation of \((n,m)\). The parameter \(x\) stays fixed across pairs in the local estimation experiment. Each film admits one forward opening with at most one incident photon and a public, phase-coherent bypass with action \(1\oplus U\). Known path phases can be corrected. Both receivers may use a polarization reference.

Linear retarders whose axes lie in a known plane admit a forward Bell-probe simulation. A fixed film pair with a learnable frame also changes the comparison. The present model requires genuinely dispersed elliptical eigenaxes, equal pairwise framing, and a new inaccessible orientation before the next pair. A photonic switch experiment used quarter- and half-wave-plate assemblies to implement polarization transformations and studied reverse passage. A backward port available for probing would extend the allowed experiment. [Known-plane simulation](../../03-models/geometric-curvature.md) · [Polarization switch and propagation direction](https://doi.org/10.1103/PhysRevLett.131.060803)

## Information per opening and per traversal

Prepare a Bell state on target and reference, prepare the order control in \(|+\rangle\), and measure the control sign and Bell return. The three probabilities, in order of Bell return, positive sign with orthogonal Bell outcome, and negative sign, are

\[
p_I=(1-x)^2/4,\qquad p_+=(1+x)/2,\qquad p_-=(1-x^2)/4 .
\]

The commutator produces the negative sign. Its probability alone has zero slope at orthogonality. Using all three outcomes gives Fisher information \(F_x=3/2\) at \(x=0\). Plain forward composition followed by a Bell-return test attains \(4/3\), the exact ordinary maximum per offered pair. At a half-wave retardance the forward Bell return already has probability \(x^2=1-p_-\). Optical incompatibility measurements previously used the commutator port of a switch. [Quantum incompatibility measurement](https://doi.org/10.1103/PhysRevLett.130.170201)

Let \(p_A,p_B\) be the probabilities that the photon actually traverses each lossless retarder, including path superpositions and conditional choices. The stronger ordinary bound is

\[
F_x^{\rm ord}\le\frac{11}{16}(p_A+p_B).
\]

The switch gives \(3/4\) per traversal. The coefficient \(11/16\) is a certified upper bound. At orthogonality \(x=\cos\theta\) has unit slope magnitude in radians, so the local comparison also holds for the angle \(\theta\).

## Damage and a finite two-angle decision

Suppose the films have equal, calibrated, polarization-independent **intensity** transmission \(\tau\) and all light lost in a film is absorbed there. Separate scattering or detector loss requires separate accounting. Scalar pure loss commutes with the retarder, including on coherent bypass amplitudes. To simulate an ordinary physical traversal, put this loss before its ideal retarder. For incoming active-arm probabilities \(p_A,p_B\), the ideal simulation then makes \(\tau(p_A+p_B)\) expected active traversals. The physical absorbed dose is \(D=(1-\tau)(p_A+p_B)\). Thus

\[
\frac{F_x^{\rm ord}}{D}\le\frac{11\tau}{16(1-\tau)},\qquad
\frac{F_x^{\rm sw}}{D}\ge\frac{3\tau^2}{2(1-\tau^2)} .
\]

The switch sends a photon through both films. It retains a usable readout with probability \(\tau^2\) and pays \(1-\tau^2\) absorbed photons per launch. The ratio exceeds one for \(\tau>11/13\). At \(\tau=0.95\) the switch gives \(13.8846\) and the ordinary upper bound gives \(13.0625\) units of information per absorbed photon. Calibrated order-bit visibility \(V=0.9\), modeled as independent symmetric bit flips, replaces \(3/2\) by \(12/(9-V^2)\) and leaves a certified gain of 3.83%. The local result adds over measured repetitions with classical inter-pair feedback, charging each chosen strategy's expected dose. A coherent memory spanning different pairs falls outside this certificate.

For a **single pair**, give \(x=\pm h\) equal prior probabilities and allow any real-valued estimate. The prior variance is \(h^2\). A measurement reduces its posterior-mean squared error by \(h^4 I_h\), where \(I_h\) is the Fisher expression for the mean probabilities and their normalized differences \([p_y(+h)-p_y(-h)]/(2h)\). This follows by computing the conditional posterior mean for each outcome and applying the variance decomposition. The switch gives \(I_h=1/(1+h^2)+1/2\) conditional on survival.

The averaged two-slot Choi operator \(J(x)\) is quadratic in \(x\). To see this, write \(m=xn+\sqrt{1-x^2}\,u\), where \(u\) is uniform on the circle orthogonal to \(n\). The first and second conditional moments of \(m\) are at most quadratic in \(x\), and each channel Choi operator is at most quadratic in its own axis. Hence the mean ensemble at \(\pm h\) equals \((1-h^2)J(0)+h^2[J(+1)+J(-1)]/2\), and the normalized difference is \(J'(0)\). Every mean outcome probability is at least \(1-h^2\) times its value at \(x=0\). The ordinary information upper bound therefore increases by at most \(1/(1-h^2)\) for this normalized difference. The probability of entering the second film depends only on the first marginal, which is identical at every \(x\). Its incoming dose is also the prior-averaged dose.

At \(h=0.1\), \(\tau=0.95\), the ratio of risk reductions per absorbed photon is at least

\[
\frac{16}{11}\frac{\tau}{1+\tau}(1-h^2)
\left[\frac{1}{1+h^2}+\frac12\right]=1.04536 .
\]

One switched launch has prior variance \(0.01\) in \(x\), absorbed dose \(0.0975\), and risk reduction \(0.00013448\). An ordinary one-pair receiver with that dose has reduction at most \(0.00012865\). Expressing the two possibilities as angles \(\pi/2\mp\arcsin h\) multiplies both risk reductions by \((\arcsin h/h)^2\), preserving their ratio. For a binary sign decision, the plain forward Bell-return test matches this switch's equal-prior success.

## Certificate

In the active-qubit Choi basis the verifier constructs \(J\), its derivative \(J'\) at \(x=0\), and \(J^+\) from the rotationally invariant sectors. For a certified tangent \(M\) it checks \(M+M^{\mathsf T}=J'\) and that \(M\) annihilates the right kernel. The purification information operator is \(4MJ^+M^{\mathsf T}\).

The lift \(L|U\rangle\!\rangle=|U\rangle\!\rangle_{\rm active}+|00\rangle\,\operatorname{Tr}(U)/\sqrt{2}\) includes the public vacuum amplitude, since each retarder has trace \(\sqrt{2}\). Apply \(L\otimes L\) to both sides of the information operator by congruence to obtain \(H\). Let \(J_A\) be the single lifted marginal, \(P\) the active-input projector and \(k=11/16\). The verifier checks

\[
\operatorname{Tr}_{B_o}H\preceq Y\otimes I_{B_i}+kJ_A\otimes P_{B_i},
\qquad \operatorname{Tr}_{A_o}Y\preceq kP_{A_i}.
\]

Chronological tester normalization turns these two resources into \(kp_A\) and \(kp_B\). A separate witness proves the per-offered-pair bound. A diagonal congruence on the vacuum inputs makes all entries rational. Exchanging the names of the films covers the other ordinary order. The verification uses only the Python 3 standard library. [Verification code](check_quarter_wave_dose.py)

