# Can switched kicks distinguish rotation from a changing gravity gradient?

Two successive **symmetric, nonrotating tidal fields** can produce an antisymmetric mechanical response. At a single delay this can give the same recoil-phase signal as physical rotation. In one dimension, a different ambiguity holds exactly: a gradient waveform and its time reverse have the same momentum-to-position response at any strength. Both facts limit what can be inferred from a quantum-switch phase-space loop. A chronological interferometer with state-dependent recoils reproduces the full switched experiment at the same kick strengths and dwell. [Exact transfer-matrix and finite-decision verifier](../supporting/analogue/check_tidal_reciprocity.py)

## What the motion measures

Write the local equation in the instrument frame as \(\ddot{\mathbf x}=G(t)\mathbf x+\mathbf a(t)\), with real symmetric \(G(t)\). It can contain a gravitational tidal tensor \(-\nabla\nabla\Phi\) and calibrated trap curvature. A spatially uniform acceleration is in \(\mathbf a(t)\). Write the transfer on position and velocity as

\[
 \binom{\mathbf x_T}{\mathbf v_T}=
 \begin{pmatrix}A&B\\ C&D\end{pmatrix}
 \binom{\mathbf x_0}{\mathbf v_0}+\binom{\mathbf d}{\mathbf e}.
\]

For a quantized test mass \(m\), \([x_i(0),x_j(T)]=i\hbar B_{ji}/m\). A Weyl group commutator of endpoint momentum-kick operators measures the corresponding \(B_{ji}\) as a scalar recoil phase. Uniform acceleration cancels from the commutator. A literal two-slot switch instead compares two *chronological* histories and can also depend on the final displacement and its fluctuations. In one dimension, for wave-number kicks \(a,b\) at times \(0,T\), its order coherence is, up to conjugating the readout convention,

\[
 C_{\rm sw}=\exp[-i\hbar(a^2-b^2)B/(2m)]\,
     \left\langle e^{i(a-b)(x_0-x_T)}\right\rangle .
\]

This distinction matters physically. Treating an interaction-picture operator at \(T\) as available before the operator at 0 requires additional hardware. Reversing both kick signs *between equivalent packets* conjugates the characteristic factor and preserves the recoil phase, allowing a phase estimate when the remaining contrast is nonzero. [Timed-kick derivation and two-coordinate phase readout](dynamical-mechanical-susceptibility.md)

## One-dimensional AC fields have an exact time-direction ambiguity

For waveform \(G(T-t)\), time reversal changes the sign of velocity. With \(R=\operatorname{diag}(I,-I)\), its homogeneous transfer is \(S_{\rm rev}=R S^{-1}R\). Symplecticity then gives \(B_{\rm rev}=B^{\mathsf T}\) in any dimension. In one dimension **\(B_{\rm rev}=B\)** for every waveform, including rapidly varying and strong gradients. Near free flight the explicit first-order filter is

\[
 B=T+\int_0^T t(T-t)G(t)\,dt+O(G^2).
\]

The kernel is even about the midpoint. An exactly time-antisymmetric gradient and its sign reversal give the same \(B\) to all orders. In an isotropic harmonic trap the factors \(t\) and \(T-t\) become \(\sin(\omega t)/\omega\) and \(\sin(\omega(T-t))/\omega\), and the time-reversal identity still holds.

For an example that also hides the sign from the **entire order readout**, apply a thin gradient of integrated strength \(h g\) at time 0 and \(-h g\) at \(T\), where \(h=\pm1\). The free-flight transfer is exactly

\[
 S_h=\begin{pmatrix}1+h gT&T\\-g^2T&1-h gT\end{pmatrix}.
\]

For centered Gaussian motion with zero position–velocity covariance and no uniform drive, \(x_T-x_0=h gT x_0+T v_0\) has the same distribution for both signs. The scalar recoil phase is also equal. Any number of independent repetitions of the order-meter measurement alone therefore leaves the equal-prior sign success at **50%**.

A chronological receiver can break the ambiguity with the same two known recoils and final momentum readout. Apply a velocity kick \(v_{\rm rec}\) at 0, apply the second calibrated kick at \(T\), and subtract the known late kick when reading the final velocity. The resulting mean is \((1-hgT)v_{\rm rec}\). With \(gT=1/4,\ \sigma_x=T\sigma_v,\ v_{\rm rec}=4\sigma_v\), a threshold at \(v_{\rm rec}\) gives **84.7943%** success in one packet. The example allows a physical Gaussian state satisfying \(m\sigma_x\sigma_v\ge\hbar/2\). A switch retaining access to the final motion can also exploit this information. This finite comparison identifies information discarded by its order-only readout.

## Two axes can imitate a gyroscope

In two dimensions insert thin gradient pulses \(G_1,G_2\) at \(t_1<t_2\) between free flights. They act as \(\mathbf v\mapsto\mathbf v+G_i\mathbf x\); the integrated gradients have units of inverse time. Multiplication gives the exact response

\[
 B=T I+t_1(T-t_1)G_1+t_2(T-t_2)G_2+
            t_1(t_2-t_1)(T-t_2)G_2G_1.
\]

Only the product can generate an antisymmetric part. Choose \(t_1=T/3,\ t_2=2T/3\), \(G_1=g_1\operatorname{diag}(1,-1)\) and \(G_2=g_2\begin{pmatrix}0&1\\1&0\end{pmatrix}\). These are quadrupoles whose principal axes differ by \(45^\circ\). Each can be embedded in a three-dimensional trace-free Newtonian tidal tensor by setting its third eigenvalue to zero. The observable

\[
 B_{yx}-B_{xy}=2g_1g_2T^3/27
\]

changes sign on reversing their order and is invariant under a common proper planar rotation. A path experiment can extract it by comparing the two orthogonal recoil-and-readout directions and cycling kick signs. An ordinary apparatus in free flight viewed in axes rotating at rate \(\Omega\) has \(B=T\,\mathrm{Rot}(-\Omega T)\). Its antisymmetric readout is identical when \(\sin(\Omega T)=-g_1g_2 T^2/27\), whenever the right-hand side is in \([-1,1]\). This matches one observable at one delay. Other transfer blocks, independent rotation sensing and changes to the sequence can distinguish the mechanisms. Successive noncommuting symmetric shears also generate image rotation in the distinct problem of gravitational lensing. [Cooray and Hu, second-order gravitational lensing](https://arxiv.org/abs/astro-ph/0202411) · [Pen and Mao, rotation in gravitational lenses](https://academic.oup.com/mnras/article/367/4/1543/1746968)

## Chronological controls and experimental scale

If the gradient acts during one fixed interval and the kicks are programmable, an ordinary internal-state interferometer can impose the early waveform \((F_A+F_B)/2+Z(F_A-F_B)/2\) and reverse the sign of the \(Z\) term for the late waveform. Each internal-state branch experiences precisely one original force at each time. The full channel on motion and qubit, the pathwise recoil, the squared force integral and the dwell thus match the switched experiment for any unknown gradient history. This equality prices the force on each occupied branch. The total laser power or number of drive beams required to synthesize both conditional forces is an apparatus cost. The comparator requires the ability to deliver them in the proper slots. It also covers distributed phase noise only if the apparatus reproduces the same local pulse phases on the two histories. Sealed force sources may have different access constraints.

For direct classical calibration, add initial velocities \(\pm v_{\rm rec}\mathbf e_i\) on otherwise matched shots and difference their final mean positions. Dividing by \(2v_{\rm rec}\) returns column \(i\) of \(B\), including the antisymmetric signal. A common additive acceleration cancels if the two shots share its displacement or use simultaneous matched clouds. The cost of the position reference, the extra shot or cloud, and its readout resolution enter a sensitivity comparison.

An ordinary three-pulse Mach–Zehnder also has a different AC filter. With pulses at \(0,t_p,2t_p\), put \(H(t)=\min(t,2t_p-t)\). The unperturbed arms have separation \(v_{\rm rec}H(t)\) and mean recoil displacement \(v_{\rm rec}t/2\), where \(v_{\rm rec}=\hbar k/m\). The first-order action of \(-mG(t)x^2/2\), averaged over \(+k\) and \(-k\) settings with matched launches and calibrated laser phases, gives \(\hbar k^2(2m)^{-1}\int_0^{2t_p}tH(t)G(t)\,dt\). Uniform acceleration and the unperturbed mean launch trajectory contribute terms odd in \(k\). For \(G=+G_0\) in the first half and \(-G_0\) in the second, the integral is \(-G_0t_p^3/3\). Reversing this waveform flips the ordinary recoil-even phase, while the endpoint Weyl area is identical at arbitrary strength. This comparison prices three light pulses, two recoil settings, and a total interrogation time of \(2t_p\) per setting.

Asenbaum and colleagues measured a recoil-dependent tidal phase with an 84 kg source mass and atom-wavepacket separations up to 16 cm. For a uniform gradient, their recoil-even term is proportional to \(\hbar k_{\rm eff}^2\Gamma T^3/(2m)\). Perrin and colleagues implemented a single-cloud double-loop gravity gradiometer. Periodic laboratory gravity sources have also driven a classical mechanical mode. These are conventional physical benchmarks. The two rapid, differently oriented tidal lenses above are a proposed control sequence, with optical or electrostatic trap gradients supplying a direct analogue. Assigning the inferred curvature to gravity requires independent calibration of those forces. The quantum model quantizes the probe motion and takes the source field as classical. [Asenbaum et al., phase shift in a tidal field](https://doi.org/10.1103/PhysRevLett.118.183602) · [Perrin et al., single-cloud gravity gradiometer](https://doi.org/10.1103/PhysRevA.99.013601) · [Dynamic gravitational coupling to a resonator](https://doi.org/10.1038/s42005-023-01389-5)
