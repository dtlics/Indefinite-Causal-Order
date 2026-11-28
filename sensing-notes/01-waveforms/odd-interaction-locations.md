# Why odd-order locations have a different search cost

For one unknown interaction on \(r=2k+1\) sites among \(M\ge2\) candidates, the optimal ordinary sample count at worst-case error \(0<\epsilon\le1/3\) is

\[
 \Theta_r\!\left(\frac{d^{r+1}}{\lambda^2}
 \left[\log(1/\epsilon)+\frac{\log M}{\log d}\right]\right)
\]

as \(d\) grows, uniformly in \(M\) and \(0<\lambda\le1\). Candidates may overlap arbitrarily. The underlying source, acquisition costs and independent hidden Weyl frames are specified in the spatial localization note. The switch still locates the interaction with \(O(\log(M/\epsilon)/(\lambda^2v^{2r}))\) configurations. [Spatial localization model and even-order result](locating-interactions.md)

## A collective ordinary receiver

The definite-order Bell test on each link succeeds with sign-independent probability \(\eta=(1+d^{-2})/2\). After a known phase correction, success supplies \(\sqrt{1-b}|0\rangle+z_i\sqrt b|1\rangle\) with \(b=1/(1+d^2)\). Keep the classical flags and all successful qubits. To construct a detection effect for one proposed set \(S\), require its \(r\) successes and project its controls onto the subspaces indexed by pairs of complementary bit strings of weights \(k\) and \(k+1\). Each pair gives the same normalized two-dimensional state when ordered by increasing weight. Relabel the pair subspace to a qubit and retain a common failure flag otherwise. Its success probability is

\[
 w=\eta^r {r\choose k}[b(1-b)]^k.
\]

Conditional on success, the output is \(\rho_\lambda=\bigl(\begin{smallmatrix}a&\lambda\sqrt{ab}\\\lambda\sqrt{ab}&b\end{smallmatrix}\bigr)\) for the true candidate and \(D=\mathrm{diag}(a,b)\) for every wrong candidate, where \(a=1-b\). Under any other active set its marginal on \(S\) is fair. Call the two entire outputs, including the same failure state of weight \(1-w\), \(\sigma_1,\sigma_0\). The candidate-specific reduction defines a measurement effect on the original stored full images by pulling its effect back through the corresponding channel. This construction can specify many overlapping effects without simultaneously measuring the individual reductions. [Physical heralding instrument](../04-comparators/weak-program-simulation.md)

On \(N\) copies use the positive part spectral projection of \(\sigma_1^{\otimes N}-L\sigma_0^{\otimes N}\), with \(L=2(M-1)\). Write \(\beta\) for its missed-detection probability and \(\alpha\) for its false-alarm probability. The trace inequality for two positive operators gives for \(0<s<1\)

\[
 \beta+L\alpha\ \le\ L^{1-s}\,[1-w(1-Q_s)]^N,\qquad
 Q_s=\mathrm{Tr}(\rho_\lambda^s D^{1-s}).
\]

For the resulting per-candidate effects \(T_j\) on the full memory, use the single joint measurement with effects \((\sum_i T_i)^{-1/2}T_j(\sum_i T_i)^{-1/2}\), completing its null space arbitrarily. The Hayashi–Nagaoka operator inequality bounds the error for each true label by \(2\beta+4(M-1)\alpha\). Thus the worst-case error is at most \(2L^{1-s}\exp[-Nw(1-Q_s)]\). All input configurations and herald failures are charged. This collective measurement is an existence and sample-complexity result; its efficient physical synthesis is a separate question. [Audenaert et al., Theorem 1](https://arxiv.org/abs/quant-ph/0610027) · [Hayashi and Nagaoka, Lemma 2](https://arxiv.org/abs/quant-ph/0206186)

## Uniform weak-signal estimate

The following bound holds even when \(\lambda\) tends to zero with dimension.

\[
 1-Q_s \ \ge\
 \lambda^2\,ab\,\frac{(a^s-b^s)(a^{1-s}-b^{1-s})}{(a-b)^2}.
\]

To prove it, use the integral formula \(Y^s=(\sin\pi s/\pi)\int_0^\infty t^{s-1}Y(Y+tI)^{-1}\,dt\). In the difference \(1-Q_s\), the integrand is a positive weight times

\[
 \frac{\lambda^2 ab}{(a+t)(b+t)-\lambda^2 ab}
 \left[\frac{a^{1-s}}{a+t}+\frac{b^{1-s}}{b+t}\right].
\]

Consequently \(1-Q_s\) is bounded below by \(\lambda^2\) times its derivative with respect to \(\lambda^2\) at zero. To compute the derivative, the two eigenvalues of \(\rho_\lambda\) shift by \(\pm\lambda^2ab/(a-b)+O(\lambda^4)\), and their eigenvectors mix with squared sine \(\lambda^2ab/(a-b)^2+O(\lambda^4)\). The two eigenvalue contributions to \(Q_s\) cancel because \(a^{1-s}a^{s-1}=b^{1-s}b^{s-1}\). The eigenvector contribution gives the stated coefficient. The endpoint \(\lambda=1\) follows by continuity.

Put \(1-s=1/\log(a/b)=1/(2\log d)\). For \(d\ge4\), \(s\ge1/2\), and both \(1-(b/a)^s\) and \(1-(b/a)^{1-s}\) are at least \(1-e^{-1}\). Since \(a^2/(a-b)^2\ge1\), this yields \(1-Q_s\ge\lambda^2 b(1-e^{-1})^2\). The preceding receiver therefore attains error \(\epsilon\) for

\[
 N\ \ge\ \frac{\log(2/\epsilon)+\log[2(M-1)]/(2\log d)}
 {w\,\lambda^2 b(1-e^{-1})^2}.
\]

Ceiling the bound gives a valid count at finite \(d\). Since \(wb=\Theta_r(d^{-(r+1)})\), it proves the claimed upper bound.

## Matching converse

The ordinary-program entropy bound in the spatial localization note gives \(\Omega_r(d^{r+1}\log M/(\lambda^2\log d))\) images. A binary comparison supplies the confidence term and handles small candidate banks. In the universal program, write \(q=(1-f_d)/2\sim d^{-2}\) and \(\tau=D_q^{\otimes m}\) for the fair reference. Inside each complementary pair of the affected \(r\) sites let \(p,p'\) be its diagonal probabilities and \(t=p+p'\). The root fidelity between the active and fair block is \(\sqrt{t^2-2pp'(1-\sqrt{1-\lambda^2})}\), using the two-dimensional trace and determinant identity. The full root fidelity is their sum. Thus its deficit from one is at most \(2\lambda^2\sum pp'/t=O_r(\lambda^2q^{k+1})\), since the smaller mass of each pair is \(O_r(q^{k+1})\).

Two candidate programs are each this close to the same fair reference. The Bures angle triangle inequality implies their mutual root fidelity is at least \(1-C_r\lambda^2q^{k+1}\) for sufficiently large \(d\). For \(N\) copies, multiplicativity and the trace-distance bound give squared distinguishability at most \(1-[1-C_r\lambda^2q^{k+1}]^{2N}\). Worst-case binary error \(\epsilon\) requires trace distance at least \(1-2\epsilon\). Hence \(N=\Omega_r(\log(1/\epsilon)/(\lambda^2q^{k+1}))\) for \(0<\epsilon\le1/3\). Combining the two necessary bounds gives the stated rate for arbitrary ordinary interleaving and quantum memories.
