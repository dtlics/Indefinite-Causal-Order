# Can a pair of linear films measure misalignment more efficiently in a switch?

Consider two dichroic films whose relative linear transmission axes are aligned or misregistered by \(45^\circ\), with unknown common laboratory orientation. **A forward receiver can reproduce the switched data at the same total sample absorption.** For an unsigned misregistration and a fresh uniformly oriented specimen per trial, this holds for arbitrary polarization inputs, external quantum memory, adaptive choices across specimens, and collective readout. One photon traverses each film once whenever it survives the first encounter. The receiver also needs a local polarization reference qubit and joint operations outside the sample.

The optical model here has linear eigenpolarizations in a known laboratory plane. The two order histories implement the same forward Jones matrices, with matched transmission modes. If the sample absorbs the photon carrying the polarization and route, the instrument reports an erasure. A separate material record of which film absorbed it, a monitor of scattered light, or a persistent order qubit that stays readable after absorption changes the available signal. Elliptical eigenpolarizations in a genuinely unknown three-dimensional frame yield a different result. [Positive quarter-wave comparison per absorbed photon](quarter-wave-dose.md)

## A forward measurement of both products

Write \(A=R_\phi\,{\rm diag}(a_1,a_2)R_\phi^T\) and \(B=R_{\phi+\delta}\,{\rm diag}(b_1,b_2)R_{\phi+\delta}^T\), with \(R_\phi\) a real plane rotation. Complex principal amplitudes allow both retardance and loss. Each film is symmetric in this common polarization basis. Hence \(C=BA\) and the reverse product is \(AB=C^T\). This algebra assumes the specified single-pass matrices; actual reversals of direction or changes of transverse coordinate convention in an interferometer must be calibrated. [Bhandari, transpose relations for optical stacks](https://opg.optica.org/ol/abstract.cfm?uri=ol-33-8-854)

Prepare a Bell pair \(|\Phi\rangle=(|00\rangle+|11\rangle)/\sqrt2\), retain one member outside the specimen, and send the other through \(A\) and then \(B\). Upon transmission the pair is \((C\otimes I)|\Phi\rangle\), unnormalized. Swapping its two qubits gives \((C^T\otimes I)|\Phi\rangle\). A controlled SWAP therefore recreates the switched output, including interference between the two orders, for a Bell polarization probe. This identity holds separately at every fixed orientation and in the presence of attenuation. Its success probability is \({\rm Tr}(C^\dagger C)/2\), the same for either order. The result extends an existing planar comparison for lossless spin rotations. [Planar spin-rotation comparison](../../03-models/geometric-curvature.md)

For example, take identical films with amplitude transmissions \(1,1/2\). The following probabilities include every incident signal photon.

| Relative linear axis angle | Probability of transmission | Probability of transmission and a dark order port |
|---|---:|---:|
| \(0^\circ\) | \(17/32\) | \(0\) |
| \(45^\circ\) | \(25/64\) | \(1/256\) |
| \(90^\circ\) | \(1/4\) | \(0\) |

At \(90^\circ\) the linear eigenaxes correspond to antiparallel Stokes vectors. Both products commute there, even though the attenuation changes substantially from the aligned case. At \(45^\circ\) a forward Bell measurement projects onto the antisymmetric polarization component and reproduces the dark result. The expected total number of absorbed photons per launch is one minus the transmission probability. For a balanced optical switch, choosing the ordinary physical order by an independent fair coin also matches the dose separately on each film, while the receiver uses the known physical order to choose which route controls its SWAP.

## Why arbitrary input polarizations and quantum memory do not help for unsigned tilt

For a specified unsigned \(|\delta|\), draw \(\phi\) uniformly and draw the two signs of \(\delta\) with equal probability. An aligned hypothesis needs only the uniform \(\phi\). The pair law for each hypothesis is invariant under conjugation by all real orthogonal two-dimensional transformations. In particular, \(I,X,iY,Z\) implement the four Pauli conjugations. Let the transmitted controlled matrix be
\[
 V(C)=|0\rangle\langle0|\otimes C+|1\rangle\langle1|\otimes C^T .
\]
Conjugating the input polarization by any Pauli \(P\) conjugates the output polarization by the same \(P\) in the averaged transmitted map. It acts on neither the route nor the receiver's reference. The averaged loss effect is \((1-s)I\) on route and polarization because each diagonal route transmission effect Pauli-twirls to \(sI\), and both have the same \(s={\rm Tr}(C^\dagger C)/2\).

The forward receiver first obtains its transmitted Bell pair. It uses the actual input route as the control for the SWAP, then teleports the actual input polarization through the pair. A Bell outcome inserts a known input Pauli. Conjugating the output with that Pauli removes its effect by the covariance just proved. Summing all four Bell outcomes produces the desired transmitted quantum map on an arbitrary input, even one entangled with a retained memory. If the forward photon was absorbed, discard the simulated input route and polarization and issue the erasure. Their external reference then has exactly the required unnormalized state \((1-s)\rho_{\rm ref}\). This is an instance of simulation by teleportation covariance. [Pirandola et al., Proposition 2](https://doi.org/10.1038/NCOMMS15043)

The resulting channel and its total absorption agree for each angular hypothesis. Replacing each switch call in a circuit by this receiver therefore works for any finite number of independent fresh frames, including coherent returns to the receiver's own memory and stopping decisions based on previous data. For one persistent unknown common frame across an entire run, the specimen-averaged channel generally does not factor across calls. At a specified fixed frame the surviving Bell-input identity above continues to hold.

## Signed angles and the fate of the order register

Uniform rotation of the frame alone leaves a signed relative angle unchanged. A reflection reverses it. Consequently the Pauli teleportation argument can fail for this different estimation task. There is still an exact forward statistical simulation for **one-shot measurements of purely dichroic films**, whose matrices \(C\) are real up to a common scalar phase. For any chosen switched input \(\rho\), including an ancilla, and readout effects \(M_y\), form the real quadratic forms
\[
 Q_y(X)=\int {\rm Tr}\!\left[M_yV(R_\phi X R_\phi^T)\rho
 V(R_\phi X R_\phi^T)^\dagger\right]d\phi
   =\tfrac12\,{\rm vec}(X)^T G_y\,{\rm vec}(X)
\]
for arbitrary real \(2\times2\) matrices \(X\), with normalized rotation measure. Each real symmetric \(G_y\) is positive because its quadratic form is nonnegative on every real vector. Averaging \(R_\phi X^TX R_\phi^T\), or \(R_\phi XX^T R_\phi^T\), gives \({\rm Tr}(X^TX)I/2\) because these are real symmetric matrices. Thus \(\sum_yG_y=I\). Measuring these effects on the forward transmitted Bell state gives the same statistics, since \(Q_y\) is rotation invariant. Absorption has input-independent probability in this averaged model. This construction gives a receiver for each chosen measurement and allows classical adaptation between specimens. It leaves coherent multi-specimen processing of a signed-tilt signal open.

If an external order qubit remains accessible after the photon is absorbed, the loss record can contain extra information. In the vacuum-preserving model with independent loss ports let \(D_A=I-A^\dagger A,\ D_B=I-B^\dagger B\). For maximally mixed incident polarization, the lost order coherence is multiplied by \(\mu={\rm Tr}(B^\dagger D_A+D_B A)/2\). In the numerical example its conditional visibility \(\mu/(1-s)\) is \(0.8\) for parallel films and \(12/13\) for a \(45^\circ\) offset. An accessible stored order qubit therefore requires an ordinary comparison that models this extra readout.

The standard-library verifier checks the transpose preparation, averaged teleportation identity, signed-angle measurement normalization, the table, and the retained-control loss coherence. The dose column assumes that all missing signal photons are absorbed in the films. Reflection, scattering and detector loss need separate accounting in a physical measurement. [Verification code](check_film_axes.py)

