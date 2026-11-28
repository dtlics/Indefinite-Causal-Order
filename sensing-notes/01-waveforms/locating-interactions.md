# Locating one hidden interaction in a spatial image

An open \(8\times8\) array contains one active square among 64. Its four boundary links have a joint sign bias of \(1/2\), although every one-, two- and three-link marginal is fair. At hidden gate dimension \(d=16\) and independent switch visibility \(v=0.9\), **72 complete images locate the active square with 67.10% worst-case success**. Any ordinary receiver with arbitrary quantum memory needs **at least 130,401 images** to reach two-thirds success. Each image contains 144 link packets. A full scan therefore uses 10,368 switched packets, against at least 18,777,744 ordinary packets under the same full-scan accounting. Each packet contains two gate calls.

More generally, for one active, known-strength interaction on an even number \(r\) of sites among \(M\) candidates, the ordinary sample complexity is \(\Theta_r(d^r\log M/\lambda^2)\) at fixed confidence. The switch needs \(O(\log M/(\lambda^2v^{2r}))\) images. The \(\log M\) factor pays for finding the location. The switch advantage is in the information about a higher-order correlation obtained from each image. Allen, Machado, Chuang, Huang and Choi studied a different search problem in which the unknown label is an oscillating field's frequency and elapsed interrogation time is the resource. [Quantum computing enhanced sensing](https://arxiv.org/abs/2501.07625)

## Source, readout and resource

There are \(m\) physical links and \(M\ge2\) distinct candidate subsets of equal cardinality \(r\). The fixed, unknown label \(S\) identifies one of them. In each independent image the underlying signs have law

\[
 p_S(z)=2^{-m}[1+\lambda\chi_S(z)],\qquad \chi_S(z)=\prod_{i\in S} z_i,\quad 0<\lambda\le1.
\]

Each link sign selects the commutation phase \(iz_i\) of one pair of gates. The two gates share a hidden Haar frame, fresh and independent at each link and image conditional on the signs. Both gates admit one forward use. An ordinary receiver may choose their order classically, interleave different packets and keep arbitrary entanglement and quantum memory. The dimension \(d\ge4\) is a multiple of four. The number of images counts fresh independent draws of the sign configuration. The lower bound even grants the entire image program when a receiver skips links. Multiplying that lower bound by \(m\) gives a cost for complete images only. Optimizing the number of individual calls with selective sampling is a separate resource question. [Two-port access model and universal program proof](../04-comparators/weak-program-simulation.md)

An ideal switch reads \(z_i\) on each link. With known visibility \(v\), its record is \(Y_i=z_i E_i\), where the independent error signs have mean \(v\). Fourier expansion over signs gives the entire record law \(2^{-m}(1+a\chi_S(Y))\), with \(a=\lambda v^r\). For each candidate, add its observed parity over the images. The true score has mean \(Na\) and every other score mean zero. Hoeffding's inequality and a union bound give error at most \(2M\exp(-Na^2/8)\) for the largest-score rule. The underlying raw sign strings have relative entropy \(\log2-h((1-\lambda)/2)\) per image against fair signs, where \(h\) is binary entropy in nats. Even a perfect sign camera needs order \(\log M/\lambda^2\) images at fixed error and large \(M\) by the information argument below. Spin-resolved quantum gas microscopy illustrates why the physical readout matters. If a camera directly supplies these link signs at comparable fidelity, the same classical decoder suffices. The hidden-pair experiment is a proposed sensing interface. [Boll et al., spin- and charge-resolved microscopy](https://doi.org/10.1126/science.aag1635)

## How much one image can reveal in ordinary order

Every ordinary strategy is a parameter-independent processing of one pure program per sign,

\[
 |\phi_z\rangle=\sqrt{1-q}|0\rangle+z\sqrt q|1\rangle,\quad
 q=\tfrac12(1-f_d),\quad f_d=\left[\left(1-\frac{2}{d(d-2)}\right)^{-2}+\left(\frac{2}{(d-2)^2-2}\right)^2\right]^{-1/2}.
\]

Here \(q\sim d^{-2}\). Write \(D=\mathrm{diag}(1-q,q)\), \(X=|0\rangle\langle1|+|1\rangle\langle0|\) and \(H=\sqrt{q(1-q)}X\). The fair program is \(\tau=D^{\otimes m}\). Under label \(S\) the state is \(\rho_S=\tau+\lambda H^{\otimes S}\otimes D^{\otimes S^c}\), with tensor factors in physical site order. Thus the relative entropy \(D_{\rm rel}(\rho_S\Vert\tau)=D_r(q,\lambda)\) depends only on the \(r\) active sites. Its value is the entropy lost when the off-diagonal entries are restored to the diagonal fair state.

For each unordered bit-string pair \(\{x,\bar x\}\) on \(r\) sites, set \(p=q^{|x|}(1-q)^{r-|x|}\), \(s=q^{r-|x|}(1-q)^{|x|}\), \(w=p+s\), and \(t=\min(p,s)/w\). The active block has diagonal \(p,s\) and off-diagonal \(\lambda\sqrt{ps}\). Its smaller normalized eigenvalue is

\[
 t_\lambda=\tfrac12\left(1-\sqrt{1-4(1-\lambda^2)t(1-t)}\right).
\]

The exact formula, including \(\lambda=1\), is \(D_r=\sum_{\{x,\bar x\}}w[h(t)-h(t_\lambda)]\). To see its scaling uniformly in \(\lambda\), the bracket is convex as a function of \(y=\lambda^2\) and vanishes at zero. Its derivative is \(2t(1-t)\operatorname{atanh}(R)/R\), \(R=\sqrt{1-4(1-y)t(1-t)}\), which is increasing in \(y\). The bracket therefore lies between \(y\) times its derivative at zero and \(y h(t)\). When \(r=2k\), the equal-weight blocks contribute exactly

\[
 {2k\choose k}[q(1-q)]^k\left[\log2-h((1-\lambda)/2)\right].
\]

All other blocks together contribute \(O_r(\lambda^2q^{k+1}\log(1/q))\), since the smaller diagonal mass is of order \(q^{k+1}\) or less. Thus \(D_{2k}=\Theta_r(\lambda^2 q^k)\). For \(r=2k+1\), the nearest weights are \(k,k+1\). Their entropy difference has order \(\lambda^2 q^{k+1}\log(1/q)\) by the same derivative and chord bounds. All other terms have smaller order. The logarithm survives for odd \(r\).

Take the unknown label uniformly. For \(N\) images the ensemble has states \(\rho_S^{\otimes N}\). Holevo information is at most the average relative entropy to \(\tau^{\otimes N}\), hence at most \(N D_r(q,\lambda)\). This follows by subtracting the nonnegative relative entropy of the ensemble average to the same reference. Quantum data processing covers every adaptive ordinary experiment and its final decision. Fano's inequality for worst-case error at most \(\epsilon<1-1/M\) then gives

\[
 N\,D_r(q,\lambda)\ \ge\ \log M-h(\epsilon)-\epsilon\log(M-1).
\]

This yields the even-order lower bound for any layout of distinct candidates. At odd order it gives \(\Omega_r(d^{r+1}\log M/(\lambda^2\log d))\). The many-candidate proof needs an information bound per image. A two-hypothesis Fisher bound alone would omit the dependence on \(M\). [Holevo's information bound](https://www.mathnet.ru/eng/ppi903)

## Attainable ordinary comparison

Apply the balanced fixed-order routing and Bell measurement on every packet. Counting failures as part of the experiment, each resulting qubit has diagonal \(1-q_o,q_o\), with \(q_o=1/(2d^2)\), and off-diagonal \(c z_i\), with \(c=1/(2d)\). Pick any candidate \(S\) and a bit string \(L\) on it of weight \(\lfloor r/2\rfloor\). On these qubits the measurement onto \((|L\rangle\pm|\bar L\rangle)/\sqrt2\) and their complement has probabilities \(((w+\mu)/2,(w-\mu)/2,1-w)\) if \(S\) is active. Here \(w=q_o^{|L|}(1-q_o)^{r-|L|}+q_o^{r-|L|}(1-q_o)^{|L|}\) and \(\mu=2\lambda c^r\). Under every other candidate this same marginal has \(\mu=0\). [Fixed-order routing instrument](../04-comparators/ordered-spectrum.md)

For a square lattice, measure all black faces on one set of images and all white faces on another. Same-color faces share no links. Each signed outcome is bounded by one and has second moment \(w\). Bernstein's inequality resolves a mean shift \(\mu\) with per-face error at most \(\epsilon/M\) using \(O(w\log(M/\epsilon)/\mu^2)\) images per color, since \(0<\mu\le w\). This explicit ordinary procedure only needs coherent readout within one face.

For arbitrary overlaps, the same two-face comparison bounds the root fidelity between the full stored output states for distinct labels by

\[
 1-w+w\,[\sqrt{1+\mu/w}+\sqrt{1-\mu/w}]/2
 \ \le\ 1-\mu^2/(8w).
\]

This uses monotonicity of fidelity under the candidate-specific measurement. The pretty-good measurement on all \(N\) stored images has worst-case error at most \(M(M-1)[1-\mu^2/(8w)]^N\) by the mixed-state fidelity bound. Thus \(O_r(d^{2\lceil r/2\rceil}\log(M/\epsilon)/\lambda^2)\) ordinary images suffice without a coloring assumption. This collective measurement is an information-theoretic receiver. For even \(r\) the lower and upper orders agree. For odd interactions, asymmetric binary tests improve the collective measurement and close the logarithmic gap, at all strengths and confidence levels. [Odd-order localization proof](odd-interaction-locations.md) [Montanaro, Theorem 1 and Lemma 3](https://arxiv.org/abs/1908.08312)

## An exact 64-location decision

On the open square array the \(M=64\) face boundary vectors are independent over binary arithmetic. Any nonempty group of faces has an exterior link in its boundary. Under the fair law the 64 parities are therefore independent fair signs. The switched output law multiplies this baseline by \(1+a\chi_S\), biasing just one of the 64 parities. This calculation includes shared readout errors on physical links used by neighboring faces.

Across \(N\) images, the active face's positive count has distribution \(B_1=\mathrm{Bin}(N,(1+a)/2)\). Each of the 63 others has an independent \(B_0=\mathrm{Bin}(N,1/2)\) count. Let \(b,F\) denote the mass and cumulative distribution of \(B_0\). The maximum-likelihood rule returns the maximum count, breaking ties uniformly. Given an active count \(k\), its success probability is \([F(k)^M-F(k-1)^M]/[M b(k)]\), by summing over the number of ties at \(k\). Averaging over \(B_1\), with \(a=(1/2)(0.9)^4\), gives success \(0.6644174855\) at 71 and \(0.6710182853\) at 72. Symmetry gives this success for every active site. Monotonicity of the optimal decision probability in \(N\) makes 72 the first image count reaching two thirds for this readout.

The independent face vectors also sharpen the finite ordinary bound. Write \(\bar\rho=M^{-1}\sum_S\rho_S\). For each face there exists a link-sign assignment that flips exactly that face parity. Conjugate the program qubits by the corresponding single-site Pauli \(Z\)'s. Averaging this operation with the identity removes exactly that face's term in \(\bar\rho\), while preserving the diagonal. Apply these commuting averages one by one. Each increase in entropy equals the relative entropy before and after that averaging, since the averaged state is invariant under the conjugation. Data processing by all *remaining* averages lower-bounds this increment by \(D_r(q,\lambda/M)\), the relative entropy of the one remaining face term against the fair state. After all averages the state is \(\tau\). Telescoping gives \(D_{\rm rel}(\bar\rho\Vert\tau)\ge M D_r(q,\lambda/M)\). Entropy subadditivity bounds the \(N\)-image Holevo information by \(N\) times its one-image value even though the same label persists. Consequently the Fano denominator can be reduced to \(D_r(q,\lambda)-M D_r(q,\lambda/M)\).

At \(d=16\), that denominator is \(1.64210895164\times10^{-5}\) nats, and the Fano numerator at two-thirds success is \(2.14132400627\) nats. Their ratio rounds up to **130,401**. The simpler bound without the layout refinement already gives 128,450. This is a finite model prediction for a single repeatable active location with the other interactions exactly absent. Gate dimension, site count and image count are separate physical resources. [Exact count and entropy checks](check_locating_interactions.py)
