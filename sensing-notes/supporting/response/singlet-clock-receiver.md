# A chronological singlet receiver matches the three-route jump-direction test

With the same total Poisson dwell and three native qutrit clock contacts, an ordinary receiver can match the ideal three-route switch **exactly for a single binary decision**. Give the full noisy dwell to the first contact and leave two clean clock contacts afterward. At total mean \(\mu=\pi/(3\sqrt3)\), the two receivers both identify the direction with **61.65595% success**. The singlet receiver works for every fixed hidden frame. The equal-duration experiment still has the definite-order bound derived for three identical noisy calls. [Equal-duration model](../../02-open-systems/poisson-qutrit-noise.md)

## Extract a relative phase with three physical qutrits

Write \(A=HZH^\dagger\) for the native clock, with \(Z|k\rangle=\omega^k|k\rangle\) and \(\omega=e^{2\pi i/3}\). The first encounter is \(B_s=HZX^sH^\dagger\), where \(X|k\rangle=|k+1\bmod3\rangle\) and \(s=hN\bmod3\) is the signed accumulated jump residue. Prepare three registers in the fully antisymmetric qutrit singlet. In the unknown clock eigenbasis it is the signed, equal-amplitude sum over the six permutations \((i,j,k)\) of \((0,1,2)\). A common basis change only multiplies the singlet by a global phase.

Apply \(B_s\) to register 1. Each component is now \((i+s,j,k)\) up to a phase. For \(s=\pm1\), one of registers 2 and 3 matches register 1. The remaining register \(m\) differs from register 1 by \(-2s=s\bmod3\). Coherently swap the register selected by a three-valued address into the input of the next \(A\) contact, apply it once, and undo the swap. On each component this implements the diagonal address gate

\[
O=\operatorname{diag}(1,\omega^{s[m=2]},\omega^{s[m=3]})
\]

up to a phase common to all addresses. Every history sends one physical qutrit through the contact. The other copy of \(A\) works the same way. Both queries retain the underlying eigenlabels, so the readout below works when the address is entangled with the three registers.

## Two clean clock contacts resolve either nonzero residue

Start the address in \((1,1,1)/\sqrt3\), use the first clean clock, and apply the known isometry \(|v\rangle\mapsto\sum_j|j\rangle\otimes\sqrt{E_j}|v\rangle\), where

\[
E_2=\tfrac14\begin{pmatrix}1&-1&0\\-1&2&0\\0&0&1\end{pmatrix},\qquad
E_3=P_{23}E_2P_{23},\qquad E_1=I-E_2-E_3.
\]

Here \(P_{23}\) swaps the second and third address labels. Use the second clean clock on the new address \(j\). For \(o\) the diagonal of \(O\), the joint address–memory state is \(v(o)=\sum_j o_j|j\rangle\sqrt{E_j}o/\sqrt3\), treating \(o\) on the right as a column vector. In the order \((s,m)=(+1,2),(+1,3),(-1,2),(-1,3)\), its Gram matrix is

\[
\begin{pmatrix}1&1/4\\1/4&1\end{pmatrix}\oplus
\begin{pmatrix}1&1/4\\1/4&1\end{pmatrix}.
\]

The two sign subspaces are orthogonal. Project onto these subspaces to recover every nonzero signed residue with certainty. At \(s=0\) the two possible diagonal rows are \((1,\omega,\bar\omega)\) and its conjugate. Each puts probability \(9/20\) into each sign subspace and \(1/10\) into the orthogonal remainder. Reporting a fair sign on that remainder gives identical error rates under either direction. Keeping the remainder as a flag identifies one tenth of the zero residues.

## The noisy contact can also go in the middle

The chronological sequence \(A,B_s,A\) attains the same binary limit. For \(s=\pm1\), a common change of basis puts the gates in the form \(A=X,\ B_s=Z^t\), with \(t=-s\) and an irrelevant overall phase for each gate. The two pairs have the same Weyl commutation phase. The change of basis can depend on \(s\) in this calculation because singlet preparation, register swaps and the address readout are invariant under a common rotation of all target registers. The receiver uses the same operations for both possibilities.

Let \(|j,d,x\rangle=3^{-1/2}\sum_m\omega^{xm}|m,m,m\text{ with rail }j\text{ at }m+d\rangle\). Applying the first \(A\) to register 1 of the singlet leaves a superposition of \(|j,+1,0\rangle\) with \(j=2,3\). Routing the middle \(Z^t\) to the rail selected by address \(k\) multiplies the state by \(\omega^{t[j=k]}\) and takes \(x=0\) to \(x=t\). This supplies the first address query. Apply the same known isometry as before. Route the final \(X\) to rail \(k\) on the new address. If \(\pi_k\) exchanges the two rails other than \(k\), then

\[
X_k|j,+1,t\rangle=\omega^{-t}\omega^{t[j=k]}|\pi_k(j),-1,t\rangle.
\]

Apply the known swap \(\pi_k\) controlled by that address. It restores the virtual label \(j\), leaving the second signed address query and an address-independent phase. The same measurement resolves \(t\) exactly. When the middle jump residue is zero, all three gates are the same clock. In the basis where they are real cyclic shifts, the resulting address state is real and the two sign projectors are complex conjugates. The fair remainder rule again gives a balanced binary decision. A full circuit simulation reproduces all three distributions. A separate exact chronological-tester certificate verifies perfect separation of the two nonzero-residue ensembles in this schedule. [Circuit simulation](singleton-clock-middle/check_circuit.py) · [Exact middle-contact certificate](singleton-clock-middle/check.py)

## Performance and residual noise in the clock references

Put \(J(\mu)=P(N=1\bmod3)-P(N=2\bmod3)=(2/\sqrt3)e^{-3\mu/2}\sin(\sqrt3\mu/2)\). Exchanging directions swaps the two nonzero residue probabilities and leaves the zero-residue distribution unchanged. Their classical total variation is \(|J(\mu)|\). The receiver attains it, saturating the bound from being given the accumulated residue in this dwell schedule. At \(\mu=\pi/(3\sqrt3)\) its optimal binary success is \((1+|J|)/2=0.61655955\). The three-route Fourier readout also identifies all zero residues, which matters for tasks such as collecting a trit on every trial.

The comparison survives short reference dwells. Give each of the last two contacts mean jump count \(u\), with first-contact mean \(\mu-2u\). With probability \(e^{-2u}\) both references have zero jumps. Allowing every other event to reverse the decision bounds the signed decision bias below by

\[
e^{-2u}J(\mu-2u)-(1-e^{-2u}).
\]

At the operating point above with \(u=0.01\), each reference lasts 4.96% of one nominal equal dwell. The bound gives ordinary success **at least 60.42809%**. At the same total dwell the ideal two-route switch gives 60.09435%, and the three-route test with 90% survival and 90% global visibility gives 59.44132%. The singlet comparison charges three forward contacts, one register per contact, and the summed jump dwell. It assumes noiseless local routing, two stored spectator qutrits, and a common eigenframe across the contacts. [Exact Gram and readout checks](check_singlet_clock_receiver.py)
