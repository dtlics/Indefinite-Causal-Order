# One weak qubit simulates an ordinary scrambled Weyl specimen

An ordinary experiment with arbitrary quantum memory can be simulated by giving its receiver one qubit per hidden sign. The two possible qubits have overlap \(1-2/d^2+O(d^{-3})\). The simulation is exact for the full two-port input and output, for every sign string. The sign distribution may contain arbitrary spatial or temporal correlations. At a fair-sign operating point this gives matching sensitivity exponents for all interaction terms of bounded order, even when every term shares a spin.

## Interface and theorem

Let \(d\ge4\) be divisible by four. A sign \(\sigma=\pm1\) chooses a pair of unitary gates satisfying \(AB=i\sigma BA\). For example, conjugate \(Z,X^{\sigma d/4}\) by a common private Haar unitary, with the clock and shift convention \(ZX=e^{2\pi i/d}XZ\). Each specimen has a fresh independent frame conditional on its sign. Each gate admits one forward visit. Ordinary receivers may adapt classical port choices, interleave visits to different specimens and retain arbitrary quantum memory. These assumptions concern the experimental interface. Providing the latent signs, reusing a frame, or coherently choosing time order changes that interface.

Define

\[
 f_d=\left[\left(1-\frac{2}{d(d-2)}\right)^{-2}
             +\left(\frac{2}{(d-2)^2-2}\right)^2\right]^{-1/2},
 \qquad q_d=(1-f_d)/2,
 \qquad |\phi_\sigma(q)\rangle=\sqrt{1-q}|0\rangle+\sigma\sqrt q|1\rangle .
\]

For each ordinary strategy there is a single quantum channel \(\Lambda\), independent of the signs and their law \(p\), taking

\[
 \rho_p(q_d)=\sum_\sigma p(\sigma)\bigotimes_i
 |\phi_{\sigma_i}(q_d)\rangle\langle\phi_{\sigma_i}(q_d)|
\]

to the strategy's final classical and quantum output. Equality holds conditional on every sign string. In particular, \(d^2 q_d\to1\). The construction is an explicit environment-parametrized realization of the **two-port** process. The adaptive data-processing argument for channels with environment programs is established in the quantum-reading literature. [Das and Wilde, 2019](https://arxiv.org/abs/1703.03706)

Two deterministic sign strings differing at \(b\) packets yield program trace distance \(\sqrt{1-f_d^{\,2b}}\). For any coupling of two proposed sign laws, convexity therefore bounds the ordinary trace distance by the expectation of this expression at their coupled Hamming distance. In particular, fewer than order \(d^2\) total packets give vanishing constant-contrast distinguishability when \(m=o(d^2)\), even if a receiver stores all outputs. For a classical message encoded in \(m\) signs, Holevo information is at most \(m h_2(q_d)\) bits, where \(h_2\) is binary entropy. Each program marginal has fixed diagonal \((1-q_d,q_d)\), so dephasing bounds its entropy by \(h_2(q_d)\), and joint entropy is subadditive.

## A positive two-port simulator

Use unnormalized Choi operators. In the order \(A\) then \(B\), legs \(1,2,3,4\) are the input and output of \(A\), then the input and output of \(B\). Write \(W_\pm\) for the two averaged two-port processes and \(W=(W_++W_-)/2\). Their last-output traces are \(W_1\otimes I_3\), where \(W_1=d(I-P_{12})/(d^2-1)\) and \(P_{ij}\) is the normalized Bell projector. We construct an off-diagonal block \(X\) obeying

\[
 \mathcal B=\begin{pmatrix}W_+&X\\X^\dagger&W_-\end{pmatrix}\succeq0,
 \qquad \operatorname{Tr}_4 X=f_d(W_1\otimes I_3).
\]

The common-conjugation decomposition of a Weyl pair supplies the following ingredients. Within input and output exchange parities \(s,t=\pm1\), put \(n_s=d(d+s)/2\). Each parity sector has a trace-free four-leg irreducible subspace \(R_{st}\) of dimension \(m_{st}=n_s n_t-(d^2-1)-\mathbf1_{s=t}\), with projector \(\Pi_{st}^{R}\). The remaining active part is a fourfold adjoint multiplicity. The scalar subspaces have zero support. On the adjoint, \(W_\pm\) is \((u\pm iv)(u\pm iv)^\dagger\otimes I_{\rm ad}/(d^2-1)\), with \(u_{st}=\sqrt{r_{st}},\ v_{st}=st\sqrt{r_{st}}\). On \(R_{st}\), both \(W_\pm\) equal \(p_{st}\Pi_{st}^{R}/m_{st}\). The weights are

\[
 r_{st}=\frac{d}{4(d+s+t)},\quad
 p_{st}=\frac{d(d+s+t)}4-2r_{st},\quad
 a_{st}=-2st r_{st},\quad
 w_s=\sum_t r_{st}=\frac{d+s}{2(d+2s)},\quad
 P_s=\sum_t p_{st}=n_s-2w_s .
\]

At a general physical phase \(z\), the adjoint ket is \(u+zv\) and the high-sector weight is \(p_{st}+a_{st}\operatorname{Re}z\). The one-port marginals are phase independent at \(z=i,-i,-1\), as each gate and its product obey the required traceless Weyl identities. Thus the real-phase coefficient, with adjoint block \((uv^\dagger+vu^\dagger)\otimes I_{\rm ad}/(d^2-1)\) and high weights \(a_{st}\), has vanishing last-output trace. The four-leg embeddings and the Haar calculation appear in the project derivation. [Paired-Weyl decomposition](../supporting/phase-precision/phase_mixture.tex)

Define \(X\) on the adjoint as \(f_d(u+iv)(u-iv)^\dagger\otimes I_{\rm ad}/(d^2-1)\). On \(R_{st}\) set

\[
 X_{st}=\frac{f_d}{m_{st}}
 \left(p_{st}\frac{n_s}{P_s}+i a_{st}\right)\Pi_{st}^{R}.
\]

For positivity, the two adjoint columns are paired with scalar contraction \(f_d\le1\). Each high-sector block is a positive two-by-two matrix precisely when \(f_d^2[(n_s/P_s)^2+(a_{st}/p_{st})^2]\le1\). Here \(n_s/P_s=(1-2/[d(d+2s)])^{-1}\) and \(|a_{st}/p_{st}|=2/[(d+s+t)^2-2]\). Both attain their maximum at \(s=t=-1\). This proves positivity, including \(d=4\).

For the marginal, the imaginary part of \(X\) is \(f_d\) times the real-phase coefficient above, so its partial trace vanishes. On the adjoint the real part has a deficit \(2 f_d J\) from \(f_d W\), with \(J=vv^\dagger\otimes I_{\rm ad}/(d^2-1)\). The range of the embedding of \(v\) is annihilated by both Bell links \(P_{12},P_{23}\). Indeed the two contractions are proportional to \(\sum_{st}\sqrt{d+s+t}\,v_{st}\) and \(\sum_{st}s\sqrt{d+s+t}\,v_{st}\), both zero. A high sector also has zero contraction on either link. The surviving three-leg trace-free subspace of input parity \(s\) is one irreducible representation \(Q_s\), of dimension \(d(n_s-1)\). This follows by removing the single contraction from the product of the symmetric or antisymmetric dual-input pair with one fundamental output. Hence

\[
 \operatorname{Tr}_4 J=\sum_s w_s\frac{Q_s}{d(n_s-1)},\qquad
 \operatorname{Tr}_4(\Pi_{st}^{R}/m_{st})=\frac{Q_s}{d(n_s-1)}.
\]

The real high-sector surplus in each input parity is \(f_d\sum_t p_{st}(n_s/P_s-1)=2f_d w_s\). It cancels the deficit exactly. This proves the required matrix identity on all three remaining legs.

Let \(V\) be the real invertible two-by-two matrix with columns \(\phi_+(q_d),\phi_-(q_d)\). Its Gram matrix \(G=V^\dagger V\) has diagonal one and off-diagonal \(f_d\). The Choi operator

\[
 C=(V^{-\dagger}\otimes I)\mathcal B(V^{-1}\otimes I)
\]

is positive. Contracting its program port against either real program vector returns the corresponding \(W_\pm\). Moreover, \(\operatorname{Tr}_4\mathcal B=G\otimes W_1\otimes I_3\), so \(\operatorname{Tr}_4 C=I_{\rm prog}\otimes W_1\otimes I_3\), with \(\operatorname{Tr}_2 W_1=I_1\). These are precisely the deterministic sequential-comb constraints when the program is an extra input to the second visit. One realization uses a Stinespring dilation of \(W_1\) at the first visit and stores its environment of dimension \(d^2-1\). At the second visit the channel acts on that environment, the program and input 3. Indeed whitening \(C\) by \(W_1^{-1/2}\) on its support gives a positive Choi operator with identity input marginal under the usual conjugate-copy identification of the environment. In the reverse order exchange the ports and conjugate the phase. This reverses the sign label, which a known program \(Z\) gate implements. The same overlap works. [Sequential-comb realization theorem](https://arxiv.org/abs/0904.4483)

An ordinary circuit can instantiate the appropriate simulator when it first enters a packet and resume that simulator at its second visit. Other packets may intervene for any duration. For a fixed sign string, each local conditional process equals its physical counterpart, including its response to an entangled input. Composition with the circuit and averaging over the sign law now give the asserted single channel \(\Lambda\).

## Overlapping interactions at a fair operating point

For \(m\) signs with fair joint law at parameter zero, expand the scalar score as \(\sum_{S\ne\varnothing} a_S\chi_S\), where \(\chi_S(\sigma)=\prod_{i\in S}\sigma_i\). Equal supports are collected before taking squares. For one configuration the optimal ordinary Fisher information satisfies

\[
 \sum_S a_S^2 p_{\rm h}^{|S|} I_{|S|}(q_{\rm h})
 \ \le\ F_{\rm ord}\ \le\ \sum_S a_S^2 I_{|S|}(q_d),
 \qquad
 p_{\rm h}=\tfrac12(1+d^{-2}),\quad q_{\rm h}=\frac1{d^2+1},
\]

with

\[
 I_h(q)=2[q(1-q)]^h
 \sum_{j=0}^h \frac{\binom hj}
 {(1-q)^{h-j}q^j+(1-q)^j q^{h-j}}.
\]

At the null, the program state is \(D^{\otimes m}\), with \(D=\operatorname{diag}(1-q,q)\). The derivative for \(S\) puts \(\sqrt{q(1-q)}X_{\rm Pauli}\) on its participating sites and \(D\) elsewhere. Its only nonzero matrix entries connect bit strings \(x,y\) with \(x\mathbin{\oplus}y=S\). Distinct supports are therefore orthogonal in the symmetric logarithmic derivative metric \(2\sum_{x,y}|\dot\rho_{xy}|^2/(\rho_{xx}+\rho_{yy})\). Summing over spectator bits and then over participating Hamming weights gives the formula for \(I_h\). Data processing proves the upper bound, also with an extra factor \(N\) for \(N\) independent configurations under fully interleaved observations. [Measurement and quantum Fisher information](https://doi.org/10.1103/PhysRevLett.72.3439)

For attainment use the ordinary forward-order, balanced routing and Bell-test circuit on every packet. A success, with probability \(p_{\rm h}\) independent of its sign and frame, leaves the pure program with excitation \(q_{\rm h}\) after a known phase correction. Keeping the success flags costs one raw specimen per attempt. Given the surviving set \(J\), the fair-law derivative contains precisely the terms \(S\subseteq J\). Measuring the symmetric logarithmic derivative for this known scalar parameter direction attains their sum, and averaging the flags gives the lower bound. This construction allows collective quantum readout of the retained controls. It gives an attainable memory budget of at most \(m\) such qubits per configuration. A minimal receiver-memory requirement would require a separate converse. [Physical routing and herald](../supporting/ordered-spectrum/ordered-spectrum.tex)

The central Hamming weights give \(I_h(q)=\Theta_h(q^{\lceil h/2\rceil})\) as \(q\to0\). A Hamiltonian with any number of distinct \(h\)-spin terms and real couplings \(a_S\) therefore has \(F_{\rm ord}=\Theta_h(d^{-2\lceil h/2\rceil}\sum_S a_S^2)\) at infinite temperature for a scalar inverse-temperature parameter. This is uniform in graph size and interaction overlap at fixed \(h\). Ideal switches read the latent signs and attain \(\sum_S a_S^2\). For a square lattice with spins on links and an interaction around each face, \(h=4\) and the ordinary penalty per independent configuration is of order \(d^4\). These are local sensitivities at zero coupling. The finite-coupling statement below specifies its separate assumptions.

For example, at \(d=64\) the upper bound for a four-link scalar score is \(3.81342\times10^{-7}\sum_S a_S^2\) per configuration. This gives an ideal-switch information advantage of at least **2.62 million** at the fair operating point, including when adjacent faces share a link. The explicit ordinary herald-and-measure receiver attains \(2.23662\times10^{-8}\sum_S a_S^2\). Both numbers assume ideal gates, matched access to every participating packet, and hidden frames and signs.

## Finite contrasts and hard constraints

For any two fixed sign laws \(p_0,p_1\) on \(m\) sites, put \(a_S=\mathbb E_1\chi_S-\mathbb E_0\chi_S\) and \(\kappa_j=\min_\sigma 2^m p_j(\sigma)\). If \(\kappa_0+\kappa_1>0\), the two states attainable by any ordinary strategy on \(N\) independent configurations have Bures angle at most

\[
 \frac{\sqrt{N\sum_S a_S^2 I_{|S|}(q_d)}}{\sqrt{\kappa_0}+\sqrt{\kappa_1}} .
\]

Along the linear interpolation \(p_t\), the program state is at least \(\kappa_t D^{\otimes m}\) in positive order, with \(\kappa_t=(1-t)\kappa_0+t\kappa_1\). The positive superoperator \(L_\rho(H)=(\rho H+H\rho)/2\) therefore satisfies \(L_{\rho_t}\succeq\kappa_t L_{D^{\otimes m}}\) in Hilbert–Schmidt inner product. Its inverse bounds the Fisher information by \(\sum_S a_S^2 I_{|S|}(q_d)/\kappa_t\). Integrating half the square root proves the angle bound.

Even if both laws have zeros, suppose their first differing moment has order \(r\) and put \(k=\lceil r/2\rceil\). Write \(\epsilon=\Pr\{\operatorname{Bin}(m,q_d)\ge k\}\). The root fidelity of their program states is at least \(\max(0,1-2\epsilon)\). To see this, purify law \(j\) as \(\sum_x\sqrt{\pi_x}|x\rangle|v_{j,x}\rangle\), where \(\pi_x=q_d^{|x|}(1-q_d)^{m-|x|}\) and \(v_{j,x}(\sigma)=\sqrt{p_j(\sigma)}\chi_x(\sigma)\). Among \(|x|<k\) all Gram entries agree because they are moments of order at most \(2k-2<r\). An environment unitary aligns these vectors. The remaining total squared norm is \(\epsilon\) for each purification, so their real overlap is at least \(1-2\epsilon\). Root fidelity multiplies over independent configurations and trace distance is at most the square root of one minus squared root fidelity. Thus at fixed \(m,p_0,p_1\), a constant-error ordinary decision requires \(\Omega(d^{2k})\) configurations. For the matching upper bound, herald the \(r\) packets of any genuinely differing moment. Project their programs jointly onto the central Hamming weight for even \(r\) or the two central weights together for odd \(r\), then measure \(X_{\rm Pauli}^{\otimes r}\). The acceptance probability depends only on their common diagonal, and the signed mean depends only on the selected full parity. The resulting receiver takes \(O(d^{2k})\) configurations at fixed contrast. The binomial expression retains its dependence on \(m\) when the physical patch grows. [Central-weight receiver and counting](parity-information.md)

The checker constructs the full \(512\times512\) program-and-packet Choi matrix at \(d=4\), verifies its positivity and causal partial traces, and recovers both conditioned packet matrices from the two programs. It checks the scalar conditions for every dimension divisible by four through 1024 and compares a direct five-spin Fisher calculation with the sum over overlapping supports. [Reproduction script](check_weak_program.py)
