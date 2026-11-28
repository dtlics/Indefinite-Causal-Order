# Three parallel qutrit probes of one noisy device

The optimal parallel receiver identifies the direction of the hidden qutrit Weyl pair with **54.9964% success** at the mixture probability where a switch of one call against a two-call block achieves **62.5%**. The parallel receiver may entangle all three probes with a reference and measure their outputs jointly. Its optimum uses coherence between two permutation sectors. A probe confined to the totally antisymmetric sector has zero directional signal here. [Device and grouped-switch receiver](stationary-qutrit-weyl.md)

## Three independent draws in one frame

Write \(A=HZH^\dagger\), \(B_h=HX^hH^\dagger\), with \(h=\pm1\), a shared Haar-random \(H\in SU(3)\), and \(ZX=\omega XZ\), where \(\omega=e^{2\pi i/3}\). Each of three calls independently applies \(A\) with probability \(p\) and \(B_h\) with probability \(1-p\). The sign has equal priors. The receiver has access to the forward channel of each call. The device keeps its kick records private.

Let \(J_h\) denote the Choi matrix conditional on exactly one \(B_h\) among two \(A\)'s, averaged over its three possible positions. Use the unnormalized Choi convention and put \(\Delta=J_+-J_-\). An all-equal triple has the same distribution under both signs. Swapping the roles of the two gates reverses the commutation phase and leaves their joint Haar orbit equal to that of the opposite sign. This follows by choosing an eigenbasis of the first gate in which the second is a cyclic shift. Thus the unconditioned three-call Choi difference is exactly

\[
3p(1-p)(2p-1)\,\Delta.
\]

Consequently the optimum conditional output trace distance \(D_*\) gives the unconditional success \([1+3p(1-p)|2p-1|D_*]/2\). At \(p=(1+1/\sqrt3)/2\) the multiplier of \(D_*\) is \(1/(2\sqrt3)\) inside the square brackets. At \(p=1/2\) even three calls carry zero directional information.

## The optimal input

The conditional parallel channel is covariant under a common three-mode rotation and under permutations of the three contact labels. Rotate and permute an optimal input, retain the random settings, and undo the transformations at measurement. This preserves its performance. A purification of the resulting probe marginal can reproduce the flagged input by acting on its reference. It therefore suffices to optimize

\[
\rho=sP_{\rm sym}/10+mP_{\rm mixed}/16+aP_{\rm anti},\qquad s+m+a=1.
\]

Here \(P_{\rm sym}\) and \(P_{\rm anti}\) project onto the totally symmetric and totally antisymmetric sectors of three qutrits, and \(P_{\rm mixed}=I-P_{\rm sym}-P_{\rm anti}\). By Schur–Weyl duality, these three projectors span the joint commutant of the rotation and permutation actions. The input transpose in the Choi convention leaves the projectors invariant. For \(R_0=\rho\otimes I_{\rm out}\) on the corresponding legs, the conditional output distance is

\[
\begin{aligned}
D(s,m,a)&=\tfrac12\|\sqrt{R_0}\,\Delta\sqrt{R_0}\|_1\\
&=\sqrt{\frac{27m(m+2s)}{6400}}+
\sqrt{m\left(\frac{9m}{800}+\frac{3s}{400}+\frac{3a}{8}\right)}.
\end{aligned}
\]

Both terms are concave weighted geometric means of nonnegative affine functions. On \(s=0\), substituting \(a=1-m\) reduces the function to \(Am+\sqrt{Bm-Cm^2}\), with \(A=3\sqrt3/80\), \(B=3/8\), and \(C=291/800\). Its maximum occurs at

\[
m_*=\frac{50}{97}\left(1+\frac{3}{\sqrt{785}}\right),\qquad
D_*=\frac{5\sqrt3}{776}(3+\sqrt{785})=0.346162981037\ldots .
\]

The derivative in the feasible \(s\)-direction at fixed \(m=m_*\) is \(A-(147/400)m_*\sqrt{2355}/30<0\). Concavity makes this boundary solution globally optimal. A purification of \(m_*P_{\rm mixed}/16+(1-m_*)P_{\rm anti}\), followed by the Helstrom measurement, attains the stated value. The unconditional equal-prior success at the specified \(p\) is \(1/2+5(3+\sqrt{785})/3104\).

## Exact spectral verification

The checker constructs the integer skew matrix \(M=720\Delta/(i\sqrt3)\) on six qutrit legs. Partially transposing the three input legs turns the Haar average into the projection onto the span of six-leg permutation matrices. The program constructs a linear combination of these permutations and verifies that its inner products with all \(6!=720\) permutations match the raw Choi moments. Membership in that span and equality of all those moments uniquely determine the projection even when the permutations are linearly dependent. [Standalone integer verifier, requiring Python, NumPy and SciPy](check_three_kick_parallel.py)

For the spectral step put \(R=480R_0\) and split \(5M=K_{54}+K_{16}\) using

\[
K_{54}=(M^3+6804M)/1332,\qquad K_{16}=(-M^3-144M)/1332 .
\]

The subscripts give the multiplicity of each nonzero positive eigenvalue after filtering. The checker verifies \(K_{54}R K_{16}=0\). For each block \(K_r\), let \(f_r\) be the square of the corresponding term in the displayed formula for \(D\) and set \(e_r^2=(720\cdot5\cdot480)^2 f_r/(3r^2)\). The verified identities are

\[
K_r R K_r R K_r=-e_r^2 K_r,\qquad
\operatorname{Tr}[(K_rR)^2]=-2r e_r^2 .
\]

Both sides are homogeneous quadratics in \(s,m,a\). Testing the three coordinate vectors and their three pairwise sums establishes them for every input in the simplex. The cubic identity restricts the filtered skew matrix to eigenvalues \(0,\pm i e_r\), and the trace fixes the multiplicities whenever \(e_r>0\). When \(e_r=0\) the filtered block vanishes. Orthogonality of the two filtered blocks gives the sum in \(D(s,m,a)\). The calculation covers parallel probes in a single three-call packet. A chronological receiver can also feed the first output into its second call. [Comparison with chronological receivers](stationary-qutrit-weyl.md)
