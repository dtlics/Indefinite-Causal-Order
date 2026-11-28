# Sensing a signed force with a mixed double-well probe

A force tilts two wells while the atom tunnels between them. In the model below, a router chooses the order of two tunnelling settings without first touching the atom's left–right state. At a weak test tilt, a joint measurement identifies the force sign with **62.58%** success. The best ordinary one-packet experiment reaches **56.34%** if it first receives access to the doublet *after* the first exposure. Giving the ordinary receiver coherent access before that exposure changes the conclusion completely. Two controlled site-phase pulses then reproduce the whole switch with the same two force exposures.

## The measurement

The localized states are separated by \(d\). Write \(X,Y,Z\) for their Pauli operators, with position \(dZ/2\). Each packet undergoes two exposures of equal duration \(\tau\). Both contain the same unknown force with equal prior signs, and have opposite real tunnel couplings \(J\) and \(-J\). The doublet enters in \(I/2\), independent of the receiver. There is one compulsory full visit to each setting. The balanced routing qubit can select which setting the packet encounters first. The conventional receiver can choose either order, store a quantum memory, measure, reset or replace the doublet between the exposures, and perform any final measurement. Uncounted evolution under the unknown force outside these windows would change this budget.

\[
 A_f=e^{-i(jX+fZ)},\qquad B_f=e^{-i(-jX+fZ)},\qquad
 j=J\tau/\hbar,\quad f=Fd\tau/(2\hbar).
\]

Put \(R=\sqrt{j^2+f^2}\), \(a=j\sin R/R\), \(b=f\sin R/R\) and \(c=\cos R\), using the continuous value at zero. The chronological products are

\[
 U=B_fA_f=kI-i(\ell Y+t Z),\qquad
 V=A_fB_f=kI-i(-\ell Y+t Z),
 \qquad k=1-2b^2,\quad \ell=2ab,\quad t=2cb.
\]

For a tracial input, the switched state's diagonal route blocks are \(I/4\) and its upper off-diagonal block is \(UV^\dagger/4\). In \(UV^\dagger\) only the \(Y\) coefficient changes sign with \(f\), and that coefficient is \(-2ik\ell\). Measuring \(Y\) on each output and multiplying the two signs is Helstrom optimal. Either output alone gives no force-sign information for this input. Writing \(D=\|\rho_+-\rho_-\|_1/2\), so success is \((1+D)/2\), gives

\[
 D_{\rm sw}=4|ab(1-2b^2)|,\qquad
 D_{\rm ord}=2|b|\sqrt{1-b^2}.
\]

The ordinary equality follows because any compulsory first unitary leaves \(I/2\) unchanged. Even a freely entangled second probe can only test one pulse. The two eigenvalues of its relative unitary are conjugate points on the unit circle with real part \(1-2b^2\). Their equal superposition minimizes output overlap and gives \(D_{\rm ord}\).

| Pulse settings | Best switched success on \(I/2\) | Best ordinary success on compulsory \(I/2\) |
|---|---:|---:|
| \(j=\pi/2,\ |f|=0.1\) | 0.625785 | 0.563405 |
| \(j=(\pi/2)\cos(\pi/8),\ |f|=(\pi/2)\sin(\pi/8)\) | 1.000000 | 0.853553 |

At fixed \(j=\pi/2\), the ratio \(D_{\rm sw}/D_{\rm ord}\) tends to 2 as \(f\to0\). At \(R=\pi/2\), choosing \(\theta=2\arcsin |b|\le\pi/4\) gives \(D_{\rm ord}=\sin\theta\) and \(D_{\rm sw}=\sin(2\theta)\). A receiver given two independent packets can save a pure logical probe between their respective *second* exposures and attain \(\sin(2\theta)\) by aligning the two relative rotations. The counts here concern one packet and a specified binary magnitude.

## Polarization and route visibility

The same \(Y\otimes Y\) readout retains its stated signal for *any* initial doublet density matrix. In fact the anti-Hermitian part of \(V^\dagger YU\), divided by \(i\), is \(-2k\ell I\). Suppose that the compulsory ordinary input has a known, force-independent Bloch length \(r\) and remains uncorrelated with the receiver. Write \(\theta=\arccos |1-2b^2|\). Its two possible states after one pulse have root fidelity at least \(\sqrt{1-r^2\sin^2\theta}\). This follows from the qubit fidelity identity for states of equal Bloch length and their maximum Bloch-vector separation \(2r\sin\theta\). The Bures-angle triangle inequality, contractivity under intermediate processing and the last one-pulse angle \(\theta\) then imply

\[
 D_{\rm ord}\le
 \sin\!\big[\min\{\pi/2,\,\theta+\arcsin(r\sin\theta)\}\big].
\]

Consequently at the retuned settings \(0<\theta\le\pi/4\), every \(r<1\) retains a strict ideal gap under the stated first-contact constraint. Route dephasing that multiplies the off-diagonal blocks by calibrated real visibility \(v\) multiplies the measured signal by \(v\). At \(j=\pi/2,\ |f|=0.1\), \(v>0.504072\) suffices for \(r=0\) and \(v>0.753059\) suffices for \(r=0.5\). Exposure to the force during preparation, retained side information about the initial state, and force-dependent loss require separate models.

## A chronological circuit with identical output

Because \(B_f=ZA_fZ\), \(Z(B_fA_f)Z=A_fB_f\) for every force, including detuned pulses obeying that symmetry. Put a controlled \(Z\) before the first and after the last exposure of an ordinary \(A\)-then-\(B\) sequence. On route 0 its action is \(B_fA_f\); on route 1 it is \(A_fB_f\). This implements the full switched unitary on any input. Even though an initially mixed atom's marginal stays \(I/2\) through the first controlled pulse, the receiver now holds a correlated register. This illustrates precisely why a specified marginal temperature cannot establish an order advantage. At \(R=\pi/2\), just preparing the atom at a known site also lets the unmodified ordinary product attain the switched sign distance.

With unrestricted input preparation, every known pair of binary unitary signatures admits an optimal ordinary parallel receiver, including asymmetric choices of the two tunnel couplings. For two qubit exposures even one pure probe and a calibrated intermediate rotation suffice. The rotation aligns the two relative rotation axes, or chooses their angle to obtain orthogonal outputs. [General binary sensing bound](../../04-comparators/binary-unitary-sensing.md)

## What an atom experiment establishes

Kaufman and colleagues independently prepared atoms in optical tweezers, controlled the relative bias of a double well, and measured coherent tunnelling. They reported damping on a roughly \(10\) ms scale for \(J/(2\pi\hbar)=262\) Hz. At that tunnel frequency \(j=\pi/2\) takes \(0.954\) ms. Struck and colleagues separately controlled the phase of tunnelling in a driven atomic lattice. These provide measured scales and control mechanisms for the model. Coherent routing of the *same* double-well state through both orders, a compulsory inaccessible first contact, and route visibility during force sensing are extra experimental ingredients. Shaken-lattice interferometry has also measured the sign of applied acceleration using ordinary chronological control. Force noise from the drive and any impulse during a change of its phase must be included in a physical comparison. [Tunnel-coupled tweezers](https://doi.org/10.1126/science.1250057) · [Peierls-phase control](https://doi.org/10.1103/PhysRevLett.108.225304) · [Ordinary signed-acceleration experiment](https://doi.org/10.1103/PhysRevLett.120.263201)

The numerical check constructs the force pulses and the full switched density matrices, verifies the fixed-basis readout at several polarizations and compares both complete unitaries for 221 settings. [Double-well check](check_double_well_force.py)
