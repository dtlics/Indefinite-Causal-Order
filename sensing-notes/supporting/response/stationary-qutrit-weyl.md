# Can two stationary qutrits read a commutation phase?

A mobile qutrit that traverses two three-mode gates in a superposition of orders reads the sign of a commutation phase with **93.30%** success in one packet. A receiver that can send its entire quantum memory from one gate to the next in a definite order achieves at most **78.87%**, and this bound is attainable. The best pair of stationary probes achieves **75%** when neither can receive information from the other contact before its own. Both conventional receivers may use entanglement, coherent choices of pulse polarity and a joint final measurement. The phase sign is a discrete material or device parameter in this model. Its exact algebra and its fresh random basis are substantial experimental requirements.

| Equal-prior task | Mobile switch | Stationary probes |
|---|---:|---:|
| One packet | \((2+\sqrt3)/4\) success | \(3/4\) success, optimal |
| At least 95% success | 2 packets | 4 packets, optimal |
| Zero error | 2 ideal packets | Positive error for every finite packet count |

## What each probe encounters

Write \(\omega=e^{2\pi i/3}\), \(Z|j\rangle=\omega^j|j\rangle\), and \(X|j\rangle=|j+1\bmod3\rangle\). The unknown sign \(h=\pm1\) persists across the experiment. In each packet draw an independent Haar \(H\in SU(3)\). The two static sites implement \(A=HZH^\dagger\) and \(B_h=HX^hH^\dagger\), with one available contact each. The two sites share the same \(H\) within that packet, and the receiver has no calibration record of it. Known input and output mode transformations are free.

The relation \(AB_h=\omega^h B_h A\) factors the switched evolution into the target operation \(B_h A\) and the control gate \(\operatorname{diag}(1,\omega^h)\). The target's averaged channel is independent of the sign because \(X^{\pm1}Z\) are both traceless, and the conjugation twirl of a unitary channel depends only on its squared trace modulus. An equal superposition of orders gives trace distance \(\sqrt3/2\). Two ideal packets give zero error by assigning equal amplitudes to control strings \(00,01,11\). The inner product of the two possible outputs is \((1+\omega+\omega^2)/3=0\). Switch experiments have tested commutation promises with photonic gates, and programmable interferometers provide control of three or more modes. This specific paired ensemble and its sensor performance are theoretical. [Procopio et al.](https://www.nature.com/articles/ncomms8913) [Carolan et al.](https://arxiv.org/abs/1505.01182)

For a one-packet calibration, a heralded detection efficiency \(\eta\) independent of the sign and an equatorial visibility \(v\) at detection give success \(1/2+\eta v\sqrt3/4\) per attempted packet. This exceeds the ideal stationary optimum when \(\eta v>1/\sqrt3\), and the ideal sequential optimum when \(\eta v>2/3\). The calculation assumes an uninformative erasure flag and a purely multiplicative loss of control coherence.

## Two static pulses with uncertain analogue areas

Take a three-mode pulse with eigenvalues \(1,e^{ix},e^{-ix}\) in the eigenbasis of \(Z\). The second pulse has eigenvalues \(1,e^{ihy},e^{-ihy}\) in the corresponding eigenbasis of \(X\), where \(h=\pm1\) is the unknown circulation direction. Both are expressed in the same unknown external mode frame \(H\). The pulse areas \(x,y\) are positive, can be different and need only lie in specified intervals. These are two static gates on the particle in either order. At \(x=y=120^\circ\) they give the ideal pair used above. At other angles their commutator generally acts nontrivially on the target.

Write \(A(x)=\sum_n a_n(x) Z^n\), \(B_h(y)=\sum_m a_m(y) X^{hm}\), up to common basis conjugation, with indices \(0,1,-1\) and \(a_n(x)=[1+2\cos(x-2\pi n/3)]/3\). With a mixed target the observable is \(L_h=\mathrm{Tr}[(BA)^\dagger AB]/3\). Orthogonality of the nine Weyl matrices under the trace gives

\[
 L_h=\sum_{n,m}|a_n(x)|^2|a_m(y)|^2\,\omega^{hnm},\qquad
 h\,\mathrm{Im}\, L_h=\frac{\sqrt3}{2}D(x)D(y),\qquad
 D(x)=\frac{4\sqrt3}{9}(1-\cos x)\sin x .
\]

Measure the imaginary path quadrature once and report the corresponding direction. On the ranges below \(D(x)\) increases up to \(120^\circ\) and then decreases. Comparing its two endpoint values gives the following uniform one-packet guarantees. Loss is independently flagged and an erasure is answered by a fair coin.

| Allowed area of **each** pulse | Visibility times survival | Worst-case routed success, at least | Best definite-order worst-case success, at most |
|---|---:|---:|---:|
| 100°–140° | 1 | 83.0670% | 78.8676% |
| 96°–144° | 1 | 79.0121% | 78.8676% |
| 110°–130° | 0.72 | 79.2590% | 78.8676% |

The ordinary minimax ceiling follows because each uncertainty range contains the pair at \(120^\circ\) whose chronological optimum is calculated below. It is an upper bound on the guaranteed performance over the whole range. A receiver calibrated to some other particular pair of angles could do better there. The routed test works for every common orientation even if that orientation is adversarial; the Haar distribution gives a hard instance for a receiver required to work without a calibration record. This is a single unknown specimen decision. A multi-packet conclusion would need a physical law for how the orientation and pulse areas evolve. The model assumes access to the two sealed gates and their common but unknown three-mode orientation. An exposed eigenbasis or separately accessible components change the inference problem. [Pulse-area interval and matrix checks](check_qutrit_pulse_areas.py)

## What changes for two independent calls of one noisy device?

Let one device independently apply \(A=HZH^\dagger\) with probability \(p\) and \(B_h=HX^hH^\dagger\) otherwise, for the same unobserved mode frame through a run. Consider its ordinary unitary mixture channel and an inaccessible record of which kick occurred. Its two independent calls comprise \(AA,BB,AB,BA\). Under a Haar common frame the \(AA\) and \(BB\) ensembles have identical laws for either sign. The ordered pair \(BA\) under one sign has exactly the law of \(AB\) under the other. Indeed, in the basis of the first Weyl gate, the second cyclically shifts its three eigenvectors in the direction prescribed by their commutation phase. The weights of \(AB\) and \(BA\) are equal for two independent calls. Their signal cancels **for every two-slot test**, including the quantum switch of this channel with itself. If the two captured calls have different calibrated probabilities \(p_1,p_2\), the entire two-slot output difference is multiplied by \(p_1-p_2\) relative to the pure \(AB\) model. This last case uses two different channel settings.

With **three** independent calls of the identical noisy device, coherently order one call relative to the *block of the other two*. The two branches share the three underlying Kraus indices in the switch. The resulting route fringe is

\[
 p[p+(1-p)\omega^h]^2+(1-p)[(1-p)+p\omega^{-h}]^2 .
\]

At \(p=(1+1/\sqrt3)/2\), its imaginary quadrature is \(h/4\). A single three-call shot determines the sign with **62.5% success**. The frame may be fixed across the three calls since conjugation cancels. This proves that grouping calls can recover directional information erased by the independent two-call experiment. The optimal fully chronological receiver achieves between 61.3835% and 61.3842% success with the same three calls. [Certified three-call comparison](three-kick-current.md) Any coherent access to a physical record of the chosen kick would change this channel model. [Direct three-call matrix check](check_qutrit_pulse_areas.py)

## Stationary access, including reversed pulses

The two stationary sites may share an arbitrary input, ancillas and entanglement. After both calls the receiver can join and measure all quantum registers. Each site may coherently select direct, inverse or bypass action on its probe, with exponents in \(\{+1,-1,0\}\), and choose a local time bin. The choice at a site can be encoded in a local clock entangled with the other clock. For static gates, routing a selected local time bin through the single contact implements the same gate on that routed mode. Local known processing before and after the contact is included in the receiver. The bound also allows arbitrary global preparation and inter-packet feedback.

To see why pulse polarity does not raise the optimum, right-multiply the hidden \(H\) by \(X^uZ^v\). Haar measure is unchanged. This multiplies \(A,B_h\) by \(\omega^{-u},\omega^{hv}\), respectively. Independent uniform \(u,v\in\{0,1,2\}\) eliminate every coherence between distinct pairs of exponents. This averaging is already in the specimen law. Within a fixed exponent pair the time-bin and ancilla coherences remain available. Skipping either gate gives identical single-site ensembles. For nonzero exponents, simultaneously conjugating the reference gates by \(|j\rangle\mapsto|-j\rangle\) changes both exponent signs. The four fixed polarity choices therefore have the same distinguishability up to relabeling \(h\). Giving the receiver the exponent flags can only help, and the fixed-forward optimum is attainable.

## An optimal three-qutrit measurement

Prepare the totally antisymmetric state \(\sum_{ijk}\epsilon_{ijk}|i,j,k\rangle/\sqrt6\). Send the first qutrit through \(A\), the second through \(B_h\), and keep the third. Measure the cyclic permutation \(C|i,j,k\rangle=|k,i,j\rangle\). Its spectral projectors commute with \(H^{\otimes3}\), so the probabilities are independent of the hidden basis even before averaging. Expanding the six nonzero amplitudes gives

| Observed eigenvalue | Probability given \(h\) | Decision |
|---|---:|---|
| \(1\) | \(1/2\) | No sign information |
| \(\omega^h\) | \(1/2\) | Correct sign |
| \(\omega^{-h}\) | 0 | Impossible |

With \(N\) independent packets this gives error \(2^{-N-1}\) for balanced priors. It is optimal even when the preparations, readouts and quantum memory couple different packets used sequentially. The common part of the two stationary channels has weight \(1/2\) and is a normalized channel after a hypothesis-independent input filter. A simulator can therefore implement either packet given a classical sign that is revealed with probability \(1/2\). The event of \(N\) successive erasures proves the matching lower bound. [Common-channel proof and arbitrary-dimensional stationary result](stationary-weyl-proof.md)

## Independent finite-dimensional certificate for one packet

Let \(J_h\) be the unnormalized Choi matrix of the averaged joint channel, with legs ordered \(A_{\rm in},A_{\rm out},B_{\rm in},B_{\rm out}\). Twirling an optimal probe over a common frame and preserving that frame as a flag preserves its success. Purifying the resulting input marginal can only increase its accessible information. By the symmetric and antisymmetric decomposition of two qutrits it suffices to examine \(\rho_s=sP_+/6+(1-s)P_-/3\), \(0\le s\le1\). Define \(R_s=\rho_s\otimes I_{\rm out}\) in the indicated leg order. The input transpose in the Choi convention leaves these projectors invariant.

The trace distance is

\[
D(s)=\tfrac12\big\|\sqrt{R_s}(J_+-J_-)\sqrt{R_s}\big\|_1,\qquad
D(s)^2=\frac{20-28s+9s^2}{80}.
\]

It decreases on \([0,1]\), attaining \(D(0)=1/2\). To reproduce the polynomial, partially transpose the two input legs. The resulting twirl is the projection onto the span of the 24 four-leg permutation matrices. In dimension three the permutation Gram matrix has rank 23. Its null vector is the sign character, so adding the outer product of that vector gives an invertible system for the projection. Direct contraction with the untwirled difference yields two nonzero moments, \(+3,-3\), after division by \(i\sqrt3\). Undoing the partial transpose gives an integer skew matrix \(M=40(J_+-J_-)/(i\sqrt3)\) of rank 16.

The checker verifies two identities at \(s=0,1/2,1\). Each side has degree at most two in \(s\), so the identities extend to the full interval. With \(q=(20-28s+9s^2)/80\), they are

\[
4\,\mathrm{Tr}\{[R_s(J_+-J_-)]^2\}=q,\qquad
 M R_s M R_s M=-\frac{40^2q}{192}M.
\]

The cubic identity gives the same absolute value for every nonzero eigenvalue after filtering. The trace identity fixes the multiplicity at 16 and gives the displayed \(D(s)^2\). The calculation and the cyclic readout use integers and rational arithmetic. [Executable certificate](check_stationary_qutrit_weyl.py)

## Giving a definite-order receiver quantum communication

Let the receiver use \(A\) first, perform an arbitrary instrument on its output and memory, and then use \(B_h\). In the Choi convention above a normalized two-step tester has \(D=\Xi_{123}\otimes I_4\), \(\Xi\succeq0\), and \(\operatorname{Tr}_3\Xi=\rho_1\otimes I_2\) for a density operator \(\rho_1\). For fixed \(D\) the maximum measurement distance is \(\|\sqrt D\,\Delta\sqrt D\|_1/2\), writing \(\Delta=J_+-J_-\). Every such tester has a circuit realization with memory. [Chiribella, D'Ariano and Perinotti](https://arxiv.org/abs/0904.4483)

Let \(F\) interchange the two complete contact ports, i.e. permute both their input legs and their output legs. Define \(Y=\sqrt3(-M^2-3FM)/240\), and let \(P=\Phi_{12}\otimes I_3\) with \(\Phi_{12}\) the normalized Bell projector. Two finite operator inequalities give the upper bound:

\[
Y\succeq\pm\Delta,\qquad \operatorname{Tr}_4Y\preceq\frac{\sqrt3}{4}(I-P).
\]

For the first inequality \(FMF=-M\) and \(M^3=-45M\). On the support of \(M\), \(FM\) and \(iM\) are anticommuting Hermitian matrices with squares \(45I\). Thus \(FM\pm2iM\) has norm 15 there, which gives \(Y\succeq\pm\Delta\). For the second, the integer matrix \(L=60(I-P)-240\,\operatorname{Tr}_4Y/\sqrt3\) is symmetric and satisfies \(L^2=48L\). The certificate checks those identities directly. Every valid \(\Xi\) obeys \(\operatorname{Tr}\Xi=3\) and \(\operatorname{Tr}(\Xi P)=1/3\), so \(D_{\rm ordered}\le\operatorname{Tr}(DY)/2\le1/\sqrt3\).

For attainability, set \(Q_{15}=L/48\), \(Q_3=9(I-P)(I_1\otimes\Phi_{23})(I-P)/8\), and \(Q_6=I-P-Q_3-Q_{15}\). The subscripts give their ranks. These three projectors and \(P\) are orthogonal. Use

\[
\Xi=(P+2Q_6+4Q_3)/9 .
\]

Its required partial trace is \(I_{12}/3\). The checker verifies \(MDMDM=-25M/9\) and \(\operatorname{Tr}[(D\Delta)^2]=1/12\). Consequently the nonzero eigenvalues of \(\sqrt D\,\Delta\sqrt D\) have absolute value \(1/(8\sqrt3)\) with total multiplicity 16. The optimal ordered distance is exactly \(1/\sqrt3\), and its success is \((1+1/\sqrt3)/2\). Interchanging the sites changes the sign of \(M\), so the other definite order gives the same optimum.

The same bound covers adaptive choice of inverse pulses. The central-phase averaging described above removes interference between different exponent pairs. In each surviving nonzero branch the Choi difference is either \(\Delta\) or \(-\Delta\) in the given port order. The same \(Y\) dominates both; the branch testers sum to a normalized tester when the second polarity depends on the first measurement. If a site is skipped the difference vanishes. A classically selected order can therefore attain the better of the two identical optima.

## How the physical comparison can change

**A freely rotating body has a different nuisance.** Suppose the same reference gates have a real \(SO(3)\) body orientation \(H\) in the Cartesian basis. Then \(A^T=A\) and \(B_h^T=B_h^\dagger\). Stationary probes with selectable inverse pulses can duplicate the switched phase. Prepare a maximally entangled qutrit pair. Applying \(A\otimes B_h^T\) produces the vectorized matrix \(AB_h\), while \(A^T\otimes B_h\) gives \((B_hA)^T\). A final controlled swap transposes the latter vector. The two branches now differ by the desired scalar phase. Consequently a generic three-axis rotation of these canonical components does not supply the full \(SU(3)\) sensing ensemble. A programmable three-mode network can intentionally sample the larger group. Identifying a natural medium that realizes the same joint law remains open.

**The basis randomizer can be tested.** An exact unitary 4-design suffices because the two-contact Choi matrix is a polynomial of degree four in the frame and four in its conjugate. A qutrit Clifford randomizer instead permits perfect one-packet stationary readout. Each site can send half of a local Bell pair into its gate. Clifford conjugation maps each Weyl gate to another Weyl gate up to phase, so a Bell measurement identifies the two resulting Weyl indices exactly. Taking their symplectic product gives \(h\). Thus even an exact two-design can remove the advantage. [Clifford design order](https://doi.org/10.1103/PhysRevA.96.062336)

**Communication timing matters.** If both ways of sending classical messages fit between the early and late contacts, stationary probes with enough shared entanglement can swap their logical registers by two simultaneous teleportations. Local time bins then apply the early and late gates to the same logical target. Bell outcomes can be corrected before the late site acts. A flying target also requires propagation time. A proposal in free space must therefore account for which classical links, preshared entanglement, and time-resolved port activations the benchmark can actually use. The 75% limit applies to parallel local contacts without such in-packet communication.

The project previously bounded general chronological receivers given opaque forward calls for \(d\ge4\), including an intermediate adaptive instrument. The qutrit calculation supplies exact stationary and ordered one-packet optima at \(d=3\), an explicit stationary readout and a comparison allowing coherent inverses and bypasses. The exact many-packet error in the table applies to stationary parallel contacts with communication between completed packets. [Earlier forward-call analysis](../phase-precision/twirl.tex)
