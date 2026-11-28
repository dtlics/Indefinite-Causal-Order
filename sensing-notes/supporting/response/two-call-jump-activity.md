# Two identical qutrit clock channels measure jump activity

An ordinary two-qutrit swap measurement and the dark output of a quantum switch give the same Bernoulli record at **every** jump rate. For the hidden-frame model below this bit contains all the rate information available to any two-call receiver, even one that retains the switch target. The optimal distinction between equal and unequal hidden gates has total variation \(3/4\) and equal-prior success \(7/8\).

## What the clock encodes

A qutrit experiences independent clockwise and counterclockwise Poisson jumps with rates \(k_+,k_-\). During a dwell of duration \(\tau\), write \(n=N_+-N_-\bmod3\). A clock contact applies \(U_n=HZ X^n H^\dagger\), where \(ZX=\omega XZ\), \(\omega=\exp(2\pi i/3)\), and \(H\) is a private Haar-distributed frame. The receiver gets two standard qutrit channel uses with the same frame, identical dwells and independent increments. Access to jump or apparatus records would define another experiment.

Write \(\Gamma=k_++k_-\) and \(p_j=\Pr(n=j)\). The Poisson characteristic function and the three-point Fourier transform give

\[
L=\left|\mathbb E\,\omega^n\right|^2=e^{-3\Gamma\tau},\qquad
x=\Pr(n_1\ne n_2)=1-\sum_jp_j^2=\frac23(1-L).
\]

Any equal-gate pair has the Haar orbit of \((Z,Z)\) up to irrelevant scalar phases. The vectors of two distinct Weyl gates form a basis over \(\mathbb F_3\). Their symplectic product determines which of the two orbits \((Z,X)\) or \((Z,X^\dagger)\) they occupy, since the determinant-one basis changes act by unitary conjugation on qutrit Weyls up to phases. Swapping the slots reverses this product and leaves each pair's probability \(p_np_m\) unchanged. Thus the averaged two-slot Choi matrix is \(\Omega_x=(1-x)G_s+xG_d\), with \(G_s\) the equal orbit and \(G_d\) the equally weighted mixture of the two distinct orbits. Both have unnormalized Choi trace nine.

The switch's two orders differ by the scalar \(1\) or \(\omega^{\pm1}\). Starting its control in the balanced superposition and measuring the dark port gives zero for equal gates and \(3/4\) for distinct gates. Its rate-dependent click probability is

\[
f=\frac{3x}{4}=\frac{1-e^{-3\Gamma\tau}}{2}.
\]

## An ordinary receiver with the same likelihood

Prepare the two qutrits in the normalized antisymmetric state \((I-F)/6\), where \(F\) swaps them. Send one through each contact, storing the other until its turn, and measure the symmetric projector \((I+F)/2\) on their outputs. One may prepare the input by discarding the third qutrit of the determinant singlet. The expectation of the output swap for any two qutrit unitaries \(U,V\) is

\[
\langle F\rangle_{\rm out}=\frac{3-|\operatorname{Tr}(U^\dagger V)|^2}{6}.
\]

Conjugating \(F\) by \(U\otimes V\) gives \((U^\dagger V\otimes V^\dagger U)F\). Taking its trace against the input yields the formula. Equal gates produce an antisymmetric output with certainty, and distinct Weyl gates have \(\operatorname{Tr}(U^\dagger V)=0\). The symmetric detector therefore clicks with exactly the probability \(f\). Each measurement consumes two qutrit contacts and \(2\tau\) of serial dwell. Its ingredients are an antisymmetric input and a joint output measurement.

## Why a general two-slot experiment cannot improve on the flag

The matrix inequality \(G_d\succeq G_s/4\) certifies a simulation of every possible receiver. To see it, view the normalized Choi vector of a gate \(U\) as \(u=U/\sqrt3\) with Hilbert–Schmidt inner product. Traceless matrices carry the eight-dimensional adjoint representation of \(\mathrm{SU}(3)\). Both ensembles are invariant under joint conjugation and exchange of slots. The same-gate vector is symmetric. The distinct-gate ensemble has symmetric weight \(1/2\), because \(u\) and \(v\) are orthogonal, and exchange invariance removes all symmetric–antisymmetric matrix elements.

The symmetric square of the adjoint decomposes into a scalar, a single octet, and a 27-dimensional irreducible space. On each summand a conjugation-invariant matrix is a scalar. The scalar summand has zero weight in either ensemble because its amplitude is proportional to \(\operatorname{Tr}(UV)=0\), including when \(U=V\). The equivariant traceless anticommutator \(T(u\otimes v)=uv+vu-\tfrac23\operatorname{Tr}(uv)I\) measures octet weight up to a common constant. Indeed, \(T^\dagger T\) is proportional to the octet projector by irreducibility and multiplicity one. In an equal pair the anticommutator is \(2U^2/3\), while in a distinct pair it is a scalar multiple \((1+\omega^{\pm1})UV/3\). The squared-norm ratio is \(1/4\). [de Swart, SU(3) Clebsch–Gordan coefficients](https://doi.org/10.1103/RevModPhys.35.916)

Consequently, in \((G_d-G_s/4)/9\) the octet cancels, the 27-dimensional summand carries positive trace \(1/2-1/4=1/4\), and the antisymmetric part is the positive antisymmetric part of \(G_d/9\). This proves the inequality. An independent integer computation gives the spectrum of \(480(G_d-G_s/4)\) as \(0,40,72,90\) with multiplicities \(26,27,20,8\), respectively. [Exact checker](check_two_call_jump_activity.py) · [Shared qutrit Haar-moment routines](check_stationary_qutrit_weyl.py)

Set \(R=(4G_d-G_s)/3\). It is positive, and every deterministic tester gives mass one on \(R\) by affine linearity of normalization. The complete experiment obeys

\[
\Omega_x=(1-f)G_s+fR.
\]

For any physical tester \(\{T_y\}\), the conditional distributions \(\operatorname{Tr}(T_yG_s)\) and \(\operatorname{Tr}(T_yR)\) are nonnegative and normalized. Drawing a Bernoulli bit of bias \(f\), then sampling the corresponding conditional distribution, reproduces the full receiver output. The ordinary symmetric detector recovers that bit perfectly in this representation. This proves equality for all priors and decision costs. It also permits interleaved tests of independently refreshed pairs. Each tensor product of \(G_s\) and \(R\) is positive and normalized on such a tester, because expanding its factors gives an affine combination of products of ordinary channel fillings. A frame held across several pairs requires a joint twirl and has a different multi-pair experiment.

For two specified rates \(\Gamma_0,\Gamma_1\) the exact optimal one-pair equal-prior success probability is \(1/2+|e^{-3\Gamma_0\tau}-e^{-3\Gamma_1\tau}|/4\). At an interior rate the optimal Fisher information per pair is

\[
\mathcal I_\Gamma=\frac{9\tau^2 e^{-6\Gamma\tau}}{1-e^{-6\Gamma\tau}}.
\]

The two-call likelihood identifies the sum of jump rates. Detecting the signed current \(k_+-k_-\) requires a different measurement model or further calls sharing a correlated frame.
