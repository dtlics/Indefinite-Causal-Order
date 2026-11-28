# A four-link phase with a fixed spatial order and quantum memory

For a single packet, a \(d\)-mode probe coherently visiting two sites in both orders distinguishes the phases \(z=+1\) and \(z=-1\) perfectly. A mobile probe constrained to one spatial order achieves exactly **\((1+1/d)/2\)**, even with coherent early/late timing, forward and inverse exposures, bypasses and an arbitrary quantum memory. For three modes this is **66.67%**. Two stationary sites with no communication during the packet achieve **55.56%** in the same three-mode example. The fixed-order receiver below can visit both sites within either clock window, which explains its stronger performance. [Four-link source, stationary receivers and physical requirements](four-link-holonomy.md)

## Channels, timing and controls

Each packet draws independent Haar \(X,Y,Z\in U(d)\). In two chronological windows the local forward unitaries are

\[
 A_E=X,\qquad B_E=Y,\qquad A_L=ZY^\dagger,\qquad B_L=zZX^\dagger,
 \qquad |z|=1 .
\]

A mobile spin or mode register can take the histories \(A_E\to B_L\) and \(B_E\to A_L\). The outputs are \(zZ|\psi\rangle\) and \(Z|\psi\rangle\); their relative phase is exactly \(z\). Here each route is a sequence of operations in ordinary laboratory time. The four field values and their phases relative to a bypass must be physically meaningful on the two histories.

For the comparator, impose one spatial order, first \(A\) then \(B\), or first \(B\) then \(A\), or a classical choice of these. Every occupied branch visits each site at most once. A visit can implement its forward unitary or its adjoint; this choice and the encounter times can both be coherent. An inactive branch can bypass a site. Relaying any quantum register and applying arbitrary known operations before, between and after the contacts are allowed. In particular, two ordered visits can fit within the early window or within the late one. Late-\(A\) followed by early-\(B\) is unavailable when \(A\) must come first. Returning a stored early channel after the late window would change this timing condition.

For any two promised phase values \(z,z'\), write \(D=\|\rho_z-\rho_{z'}\|_1/2\), which gives equal-prior success \((1+D)/2\). The exact single-packet optimum for a fixed spatial order is

\[
 D_{\rm fixed}=\frac{|z-z'|}{2d}.
\]

## Only two pairs of histories carry phase

Represent a ket history by signed use counts \(h=(a,b,c,e)\) in the order \(A_E,B_E,A_L,B_L\). A forward exposure contributes \(+1\), an inverse \(-1\), and a bypass 0. Averaging the three independent scalar phases of \(X,Y,Z\) removes ket–bra terms with unequal charges \((a-e,b-c,c+e)\). Matching histories that depend on different powers of \(z\) must differ by \(k(1,-1,-1,1)\). The one-use-per-site condition forces \(k=\pm1\) and full occupancy at both sites.

For \(A\)-before-\(B\), each such matching is an early \(A,B\) pair versus a late \(A,B\) pair. The polarities are either forward \(A\), inverse \(B\) on both histories, or inverse \(A\), forward \(B\) on both. The alternative matching would compare the two opposite spatial orders. The informative words have four distinct *first* contacts \(A_E^{+},A_E^{-},A_L^{+},A_L^{-}\). The proof does not assume that the probability of a particular second operation is independent of the first unknown gate.

## A bound with arbitrary intermediate processing

Write \(W=XY^\dagger\), \(Q=ZY^\dagger\). Then \(W,Q,Y\) are independent Haar unitaries and the four gates are \(WY,Y,Q,zQW^\dagger\). Condition on \(W\) for the moment. Include all quantum memories and purify any intermediate measurements. Within a given word let \(K\) be its intermediate contraction, including the coherent or classical choice of the appropriate second gate. Rectangular input and output memory spaces are allowed. Tensor products with memory identities are implicit.

For forward \(A\) and inverse \(B\), the early product is \(Y^\dagger K_E W Y\). The late product is \(\bar z WQ^\dagger K_L Q\). Define

\[
 R_K=\frac{\operatorname{Tr}_{\rm target}K}{d},\qquad
 T_K(W)=\frac{\operatorname{Tr}_{\rm target}[K(W\otimes I)]}{d}.
\]

The conditional early mean is \(I\otimes T_{K_E}(W)\), and the conditional late mean is \(\bar z W\otimes R_{K_L}\). Independence of \(Y,Q\) lets us use the two means in the off-diagonal term. With polarities reversed, the early mean becomes \(W^\dagger\otimes R_{K_E}\), and the late mean is \(zI\otimes T_{K_L}(W^\dagger)\). In each case \(\|R_K\|\le1\).

For target matrix blocks \(K_{ij}\), Haar first moments give

\[
 \mathbb E_W T_K(W)^\dagger T_K(W)
 =\frac{1}{d^3}\sum_{i,j}K_{ij}^\dagger K_{ij}
 \preceq\frac{I}{d^2}.
\]

Indeed \(K^\dagger K\preceq I\) implies \(\sum_i K_{ij}^\dagger K_{ij}\preceq I\) for each \(j\). Let \(\alpha,\beta\) be the unnormalized memory–target vectors immediately before the two candidate *first* contacts. Applying Cauchy–Schwarz to the \(W\)-average bounds the trace norm of their cross term by \(\|\alpha\|\,\|\beta\|/d\). Arbitrary interposed channels, final instruments and entanglement with a retained reference obey this bound through their isometric dilations. The four first-contact alternatives are branches of a parameter-independent instrument, so their squared norms sum to at most one. The two disjoint products \(\|\alpha\|\,\|\beta\|\) sum to at most \(1/2\). Each term's contribution to half trace distance, including its adjoint, is at most \(|z-z'|\|\alpha\|\|\beta\|/d\). This proves the upper bound. Relabeling the sites gives the same result for \(B\)-before-\(A\): exchanging \(A,B\) exchanges \(X,Y\), replaces \(Z\) by \(zZ\), and replaces \(z\) by \(\bar z\), preserving the Haar law and phase separation.

## An ordinary mobile receiver attains it

Prepare target and memory in the same pure state \(|\phi\rangle\). Prepare a balanced superposition of making both contacts early and making both late. In each history use forward \(A\), then inverse \(B\). In the early history swap target and memory after \(A\), and swap them back after \(B^\dagger\). The late history uses the target alone. At the output the two vectors are

\[
 |{\rm early}\rangle:\quad WY|\phi\rangle\otimes Y^\dagger|\phi\rangle,
 \qquad
 |{\rm late}\rangle:\quad \bar z W|\phi\rangle\otimes|\phi\rangle .
\]

Their overlap is \(z|\langle\phi|Y|\phi\rangle|^2\), whose Haar mean is \(z/d\). The optimal clock quadrature for the two known phase hypotheses gives \(|z-z'|/(2d)\). If the sample permits only one exposed contact in each time bin on every history, this particular receiver is unavailable. With a fixed site order, the charge calculation then leaves no phase-sensitive pair.

## Consecutive fresh packets

For \(N\) complete independent packets, an ordinary protocol may carry a quantum memory and choose the next fixed order and controls from earlier measurement records. A hybrid argument changing one packet's phase at a time gives \(D_N\le\min\{1,N|z-z'|/(2d)\}\). A stronger bound applies to two real fringe means \(w,w'\in[-1,1]\), including opposite pure phases. A fresh scalar phase with real expectation \(w\) produces this family because all surviving phase-dependent terms are linear in \(z\) or \(\bar z\). The [independently conjugated matrix rotation](../../03-models/noncentral-wilson-sensing.md) has the same reduction for its real normalized trace.

**Dilate one complete packet.** In each matched pair, conditional on \(W\), separate each history's mean matrix from its zero-mean fluctuation. The two conditional fluctuations are independent across the two histories, so only the means enter the cross term. The fluctuation covariances are positive contributions to that history's diagonal block. Include those contributions and every unmatched word in a signal-independent Kraus stack \(R\). Treat \(W\) and the pairing index as environment labels of the mean terms. Call the attenuated mean stack \(S\) and its partner \(L\); these letters now denote maps including the first and last operations of the specified receiver.

For \(A\)-before-\(B\), both attenuated means can carry phase \(z\). In the forward-\(A\) pair, multiply both histories by the same \(z\), putting it on the attenuated early mean. In the inverse-\(A\) pair it already multiplies the attenuated late mean. The complete phase channel thus has Kraus stack \(R\oplus(L+zS)\). The first-contact budget and the second-moment inequality proved above imply \(P=S^\dagger S\preceq I/d^2\). Trace preservation for **every** scalar \(z=e^{i\phi}\) gives \(L^\dagger S=0\) by equating the first Fourier coefficient, and \(R^\dagger R+L^\dagger L+P=I\). This works even if the receiver has already recombined or erased some timing outputs. For the other spatial order, both attenuated terms carry \(\bar z\), with the same conclusion for real \(w\).

Define a unit vector \(|e_w\rangle=w|0\rangle+\sqrt{1-w^2}|1\rangle\). An isometry for the real-mean packet is

\[
 V_w=R\ \oplus\ \big(L\otimes|0\rangle+S\otimes|e_w\rangle\big).
\]

For \(B=ww'+\sqrt{(1-w^2)(1-w'^2)}\), the two isometries obey \(V_w^\dagger V_{w'}=I-(1-B)P\). This identity bounds an arbitrary coherent experiment on consecutive packets. Before packet \(n+1\), purify its entire retained state under each hypothesis to unit vectors \(\alpha,\beta\). Write \(r_n=\mathrm{Re}\langle\alpha|\beta\rangle\), using the purifications carried forward by these isometries. All receiver controls act identically on the two purifications. The same operator bound also holds for a classical choice of order stored in a record. Then

\[
 r_{n+1}=r_n-(1-B)\,\mathrm{Re}\langle\alpha|P|\beta\rangle
 \ \ge\ r_n-\frac{1-B}{2d^2}(1+r_n).
\]

The inequality follows by subtracting the quadratic forms of \(P\) on \(\alpha+\beta\) and \(\alpha-\beta\), using positivity of the second and \(P\preceq I/d^2\) on the first. Starting at \(r_0=1\) gives

\[
 \boxed{\displaystyle
 D_N\ \le\
 \sqrt{\,1-\left[\max\!\left(0,\;
 2\left(1-\frac{1-B}{2d^2}\right)^N-1\right)\right]^2\,}.}
\]

Tracing out the environment can only reduce the distance between the two purifications. For local estimation in the interior, \(V_w^\dagger\partial_w V_w=0\) and \((\partial_w V_w)^\dagger\partial_w V_w=P/(1-w^2)\). Derivative cross terms vanish for successive packets, so \(F_w\le4N/[d^2(1-w^2)]\), including adaptive memory. For \(w=\cos\theta\) this bounds the local information about \(\theta\) by \(4N/d^2\) at regular interior points.

**A finite decision.** Take \(d=16\) and \(w,w'=\pm\sqrt3/2\), giving \(B=-1/2\). For 95% equal-prior success one needs \(D_N\ge0.9\). At 112 packets the bound still lies below this target, so **at least 113 ideal fixed-order packets** are necessary. In comparison, three ideal full-route counts with majority decision reach **98.7139%**. The weaker additive-overlap estimate \(r_N\ge1-N(1-B)/d^2\) would already require 97 fixed-order packets. For antipodal phases \(w,w'=\pm1\) the same recurrence requires at least 85 fixed-order packets at \(d=16\). All three integer cutoffs are checked by squaring rational inequalities in the verifier. These are lower bounds for a fixed receiver order, and 113 is not claimed to be sufficient. The procedures here receive one completed packet at a time. Interleaving unfinished packets requires a separate argument.

## Extra access

Persistent \(X,Y,Z\), calibration probes on current links, uncharged postselection and duplicate uses of a single exposure change the discrimination problem.

A physical transpose or conjugate link is also consequential. If early \(B^*=Y^*\) is available, send \(X\) to the second half of a maximally entangled state and \(Y^*\) to its first half. The state becomes \((I\otimes XY^\dagger)|\Phi\rangle\). In the late history use \(A_L\) and \(B_L^\dagger\) consecutively on the second half, obtaining \(\bar z(I\otimes XY^\dagger)|\Phi\rangle\). Fixed \(A\)-before-\(B\) now reads the full phase. A reciprocal optical return path must be modeled in the physical polarization and mode conventions before using this comparator. The scalar-phase averaging also requires the indicated \(U(d)\) law. A purely \(SU(d)\) ensemble has different moments.

The checker enumerates all 21 admissible words, checks the four conditional twirls on rectangular memory isometries, and verifies the optimal receiver and transpose counterexample at \(d=2,3,5\). It uses unitary error bases for the exact moments required in those identities. [Fixed-order checker](check_fixed_order_holonomy.py)
