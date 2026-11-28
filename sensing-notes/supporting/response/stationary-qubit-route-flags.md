# What an ordinary qubit probe can learn from the stationary pair

In the stationary two-device search model, a qubit going through the devices in fixed order can sometimes tell whether it has applied the desired spatial phase mark. An explicit ordinary receiver gets a clean mark with probability \(q/2\), a clean identity with probability \((1-q)/2\), and a record of the queried address in the private environment with probability \(1/2\). That last event removes coherence across locations. The switch instead yields the clean mark with probability \(q\) and the clean identity with probability \(1-q\). At \(q=1/2\), the ordinary receiver extracts as much clean heralding as possible within the same-address class defined below. A general search bound for fixed internal dimension two remains open. [Reproducible calculation](check_stationary_qubit_route_flags.py)

## The two stationary devices

Let \(Z,G\) be anticommuting Pauli matrices rotated by the same uniformly random spatial rotation. Set \(V=iZG\), and define the two traceless Hermitian unitaries

\[
 W_j=Z e^{i s_j uG}=\cos u\, Z+s_j\sin u\,V,\qquad
 W'_j=Z W_j Z=\cos u\, Z-s_j\sin u\,V .
\]

The exceptional address has sign \(s_m=-1\); the others have \(s_j=1\). Put \(S=\operatorname{diag}(s_j)\), \(q=\mathbb E\sin^2u\), \(0<q<1\), with \(u\) independent of the frame. Each private \(C_j\) is independently Haar distributed among the unitaries commuting with \(W_j\), conditional on the frame and drive. Equivalently the two eigenspaces have independent private phases. The fixed forward devices at address \(j\) are \(A_j=x_j Z C_j\) and \(B_j=\zeta\bar x_j W_j C_j^\dagger Z\), with scalar phase masks \(x_j\) and a common piston \(\zeta\). Thus \(B_jA_j=\zeta W_j\) and \(A_jB_j=\zeta W'_j\). The calculation below uses the matched-address forward order \(A\) then \(B\). The other spatial order or a pair of ordinary adjoints gives the same covariance after exchanging \(W_j,W'_j\). Fresh private settings are essential. For a separate construction with a single private role bit and a comparator when that bit persists, see the [role-bit analysis](stationary-role-herald.md).

## Coherent flags and private address records

Consider a logical address that traverses its own physical site label on both visits. Apply the same intermediate operation \(K=I k_0+\sum_b\sigma_b k_b\) at every address. The operators \(k_b\) can act on arbitrary retained memory. Write \(k(w)=\sum_b w_b k_b\) for a Pauli direction \(w\). Conditioning on the common variables and averaging the amplitude over \(C_j\) gives

\[
 \overline{B_j K A_j}/\zeta
   = W_j k_0 + I k(w'_j).
\]

The difference from this mean has zero conditional expectation and depends on the private variable at \(j\). Differences at distinct sites therefore have zero cross covariance. In the reduced channel the mean acts coherently on the full address superposition, while each residual term acts at a single address. One can represent this residual by a private orthogonal location record. Such a record can occur even if the detector receives no indication of the location.

For a common normalized spin–memory input \(\psi\), put \(A_a=\sigma_a k_0\psi\), \(B_a=k_a\psi\) and \(p_B=\sum_a\|B_a\|^2/3\). The mean contributes two completely positive terms with index \(a=1,2,3\). Their amplitude vectors are \(\sqrt{(1-q)/3}(A_a+B_a)\), with logical identity, and \(\sqrt{q/3}(A_a-B_a)\), with logical \(S\). This uses the isotropic second moments of the orthogonal axes of \(Z,V\). The label of these two terms lies in the private frame. An ordinary readout tries to distinguish them from their spin and memory outputs.

There is an exact relation between the part \(B_a\) that can reveal the label and the residual probability \(r\). Write \(\xi=(B_1,B_2,B_3)\) and let \(L_{bc}=i\sum_a\epsilon_{bca}\sigma_a\), acting trivially on memory. Then

\[
 r=\frac13\langle\xi,[2I+(1-2q)L]\xi\rangle
 \ \ge\ \min\{1+2q,\ 4(1-q)\}\,p_B .
\]

To see this, the center twirl discards the two off-diagonal blocks of \(ZKZ\) in the eigenbasis of \(W_j\). The two blocks have orthogonal output sectors, so their squared norms add, independent of the private phases. For the purpose of computing this squared norm one may average the two conjugations by \(I,W_j\) and use half their difference. The part proportional to \(\cos u\) is proportional to the commutator of \(K\) and \(Z\); its averaged squared Gram matrix is \((2I+L)/3\). The part proportional to \(\sin u\) is, up to a sign, \(\sum_b[(g_bZ+z_bG)\xi_b]\), with \(z,g\) the unit vectors for \(Z,G\). For \(M_{ib}=z_i g_b+g_i z_b\), rotational invariance gives

\[
 \mathbb E M_{ib}M_{jc}
   =(\delta_{ij}\delta_{bc}+\delta_{ic}\delta_{bj})/5
      -2\delta_{ib}\delta_{jc}/15 .
\]

This gives \((2I-L)/3\). The mixed moment vanishes by the sign symmetry of \(G\). The matrix \(L\) is the negative of a spin-one angular momentum dotted with the Pauli vector, and has eigenvalues \(-1,2\). In particular, \(r=2p_B\) at \(q=1/2\), even if the spin is entangled with memory.

## A finite optimality statement for clean output flags

Allow any address-independent terminal spin–memory instrument on this mean term. Designate outcomes as clean identity or clean \(S\) only if they work exactly on every logical superposition, including data entangled with a reference; every remaining outcome may be discarded. Suppose \(h\) and \(g\) are their *unconditional* probabilities contributed by this mean, respectively. For a Kraus operator \(D_y\) of an identity outcome, the private component multiplying the unwanted \(S\) must vanish, forcing \(D_y A_a=D_y B_a\) for each \(a\). For a mark outcome the unwanted identity instead forces \(D_y A_a=-D_y B_a\). The two logical operations are linearly independent when both signs occur. Kraus completeness then gives

\[
 \frac{g}{4q}+\frac{h}{4(1-q)}
 \ \le\ \frac13\sum_a\|B_a\|^2=p_B .
\]

The private residual is supported separately at each address. It cannot itself be a clean flagged unitary on arbitrary same-address data. At \(q=1/2\), the equations imply \(r\ge g+h\); since the residual and mean probabilities sum to at most one, \(g+h\le1/2\). This bound permits additional unclassified failures. It applies to the matched, occupied sector, common input and address-independent terminal instrument described above. A protected logical register that interrogates a separate fixed reference on one branch, a bypass producing a trivial identity flag, or several adaptive packets requires separate analysis.

**A receiver attaining the bound.** Entangle the incident spin with a second qubit in a normalized Bell state \(\Phi\). Between the two contacts apply one of \(I,X,Y,Z\), coherently controlled by a four-state register prepared in a uniform superposition. Denote \((\sigma_a\otimes I)\Phi\) by \(\Phi_a\). The two sets of mean vectors are the sum and difference, respectively, of \(\Phi_a|0\rangle/2\) and \(\Phi|a\rangle/2\). Interfere each such pair of orthogonal states. Its symmetric exit implements the logical identity, its antisymmetric exit implements \(S\), and measuring the index \(a\) preserves logical coherence. The remaining subspace is orthogonal to both. Indeed the identity-control branch has zero residual; for a Pauli-control branch the trace of \(W_jC_j^\dagger Z\sigma_a ZC_j\) is independent of \(C_j\), so its residual is Bell-orthogonal to \(\Phi\). The three probabilities are \((1-q)/2,\ q/2,\ 1/2\) at any strength. The 50% bound at \(q=1/2\) is saturated.

These conditional exits explain why an argument that treats the ordinary receiver as seeing a completely unreadable phase error fails for a qubit. The calculation controls the price of retrieving a *clean* flag from one packet. A receiver may instead exploit partial flags, transfer logical information to another address before the second contact, or combine several packets and make one collective measurement.
