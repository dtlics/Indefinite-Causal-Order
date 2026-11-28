# When does a dark-port film measurement preserve an address superposition?

A misplaced film axis can produce an unambiguous dark click at a known location. To use a superposition of locations in a quantum algorithm, the signals from different locations must also interfere. **One dark click generally loses that coherence. Two probes of the same frozen films can restore it. An ordinary receiver can make the same coherent marker at the same mean sample absorption.** The comparison assumes calibrated optical paths, a coherent address register, and the same physical Jones transformation wherever an address selects a film.

## An interferometric test of the marker

At address \(j\), the two film amplitudes have the form \(aI+b s_{ij}n_{ij}\cdot\sigma\), with independent bright-end signs for the two films. Set \(t_j=\sin^2\theta_j\), where \(\theta_j\) is their Poincaré angle. On a transmitted dark-order outcome the switched amplitude is \(i b^2\sqrt{t_j}\,r_j\,u_j\cdot\sigma\), up to a known common sign. Here \(u_j\) is the normalized cross product of the two axes, and \(r_j=s_{Aj}s_{Bj}\). Applying this to half of a polarization Bell state encodes the real vector \(u_j\) in three mutually orthogonal Bell states. [Filter measurement and access model](../03-models/elliptical-filter-axes.md)

Let \(g_{jk}\) be the inner product of the resulting unit probe states for addresses \(k,j\), including all discarded records and averaging over the same disorder realization. In the ideal no-loss branch with calibrated phases and no extra material record,

\[
 g_{jk}=\mathbb E[r_jr_k\,u_k\cdot u_j],\qquad
 \rho_{jk}\ \longmapsto\ b^4\sqrt{t_jt_k}\,g_{jk}\rho_{jk}.
\]

Any address-dependent propagation phase or surviving material record belongs inside this overlap. The formula extends to an address entangled with a reference. On the nonzero addresses this is a single diagonal amplitude filter **if and only if** the Gram matrix \(g\) has rank one. Equivalently, its normalized probe and environment vectors are collinear in the Hilbert space that also holds the random draw. Their relative phases must be known to implement the intended real positive filter. This follows by comparing its action on every matrix unit \(|j\rangle\langle k|\). For equal binary mark strength \(t_j=t_*f(j)\), a real positive filter is proportional to the projector \(\Pi_f\) onto the marked addresses.

Independent fair per-address signs, independent of the axes, give \(g_{jk}=0\) for distinct addresses. A click on a uniform superposition of two marked pixels then leaves a 50:50 mixture, while each pixel alone gives the same click probability as in a coherent apparatus. A common sign product and parallel normalized cross axes give \(g_{jk}=1\). A two-address interference fringe with balanced accepted powers measures \(|g_{jk}|\). Projecting a retained polarization onto a known mode can erase a polarization record probabilistically. A polarization measurement cannot remove independent scalar sign phases. A coarse flag that silently combines distinguishable detector or material records sums their probabilities.

There is a further phase test for interfering the accepted amplitude with a **bypass**. The probe, material and phase records must also match a calibrated reference arm. A common fair random sign cancels between marked addresses but has zero mean relative to that arm. The projector as an isolated successful operation can therefore be perfectly coherent even when a direct bypass interferometer has no fringe.

## Canceling signs and probe rotations

Use the dark operation twice at the same address with the *same* film realization. Its square is \(-b^4t_j I\) for any signs and cross axis because \((u_j\cdot\sigma)^2=I\). Alternatively, send two polarization targets in a singlet, with independent order controls, through the same frozen openings and accept two dark outputs. The two equal Pauli transformations return the singlet up to a known sign. Both constructions leave the same target at every successful address. They require that no address record escapes on successful transmission. Unknown propagation phases also accumulate twice and need calibration.

Two fresh, independently randomized attempts have the same double-dark *probability* \(b^8t_j^2\) at each individual pixel. Their product carries the signs from two different draws and a product of different Pauli rotations. With independent pixel signs, averaging again removes all off-diagonal terms between distinct marked addresses. Measuring only the two flags cannot distinguish the frozen and refreshed mechanisms by their single-pixel acceptance rates.

**A chronological optical construction.** Send two target photons through \(A\) then \(B\). Each starts in a polarization singlet with its own retained qubit. For target 1, project the output and reference back onto the singlet. Its amplitude is \(\operatorname{Tr}(BA)/2=a^2+b^2v_j\), where \(v_j=s_{Aj}s_{Bj}\,n_{Aj}\cdot n_{Bj}\). For target 2, swap its polarization with its reference after \(A\), preserving the vacuum if \(A\) absorbed it. Its singlet-return amplitude is \(-\langle S|A\otimes B|S\rangle=-(a^2-b^2v_j)\), since swapping a singlet changes its sign. On two successful projections the address amplitude is exactly

\[
 -\big(a^4-b^4+b^4t_j\big).
\]

For ideal polarizers \(a=b=1/2\), this equals the two-use switched result, including its phase. The two unconditioned transmission probabilities are \((a^2+b^2)^2\pm4a^2b^2v_j\). Their sum gives true mean absorption \(2[1-(a^2+b^2)^2]\), or **1.5 photons** for the ideal films. This also equals the mean absorption of two balanced switched probes after averaging the fair film signs. Randomizing the ordinary order balances the mean dose between the two films. The ordinary apparatus needs a vacuum-preserving polarization swap with memory. A passive variant replaces the swapped module with two singlet photons going separately through the two films and costs 1.75 absorbed photons in the ideal sign-averaged model. These operations combine the address paths coherently before the common herald is recorded.

Even with only one illumination per film, an ordinary Bell probe at each film can reproduce the one-use Gram test. Project each transmitted Bell pair onto its three-dimensional traceless sector, yielding \(bs_{ij}|n_{ij}\rangle\). Project the pair of real vectors onto their antisymmetric subspace. Identifying this subspace with a three-vector gives \(b^2r_j\sqrt{t_j}|u_j\rangle/\sqrt2\), up to a fixed phase. This has the switched Gram matrix at half its acceptance probability per launch.

## Projecting, learning and applying a Boolean phase

Suppose \(t_j=t_* f(j)\) for a stable Boolean function and calibrated nonzero \(t_*\). After canceling the signs with ideal films, the clean marker is \(K=\kappa\Pi_f\), with \(\kappa=t_*/16\) after a known sign correction. It can already learn a structured pattern. For \(f(j)=u\cdot j\bmod 2\) with nonzero \(u\), input a uniform address and apply a Walsh transform after a successful marker. The only outcomes are \(0\) and \(u\), each equally likely conditional on success. The probability of learning \(u\) in a launch is \(\kappa^2/4\), the same for the matched ordinary and switched constructions. A spatial array still needs the physical resources to address all its locations coherently.

To apply the reflection \(I-2\Pi_f\) to arbitrary data, coherently interfere the clean marker with a bypass and erase the route. Preparing and postselecting the route with the appropriate beam splitter weights gives the successful amplitude

\[
 L=cI-(2c/\kappa)K=c(I-2\Pi_f),
 \qquad c=\frac{\kappa}{2+\kappa}.
\]

The absolute coefficients sum to one, so these are physical interferometer amplitudes. Success has probability \(c^2\) on every data input, including entangled inputs. At \(t_*=1/4\) this is **1/16,641 per attempted reflection**. The partial-film ordinary marker has known offset \(h=a^4-b^4\); the corresponding coefficients are \(c(1+2h/\kappa),-2c/\kappa\), with \(\kappa=b^4t_*\) and \(c=\kappa/(2+\kappa+2h)\).

**A direct ordinary reflection.** For ideal films, prepare two target photons and two retained qubits as the singlet of two spin-one registers. Send both targets through \(A\), apply a heralded contraction \(W=\sum_{J=0}^2 w_J\Pi_J\) on the total-spin sectors, send the targets through \(B\), and project back onto the original singlet. Only two surviving targets can give success. After transmission by \(A\), both targets point along its bright direction and both memory spins point opposite, with joint amplitude \(1/\sqrt3\). The return projection contributes the same factor along the bright direction of \(B\). The spin-one product \(|1,1\rangle|1,-1\rangle\) has squared components \(1/3,1/2,1/6\) in the \(J=0,1,2\) sectors, each with zero total magnetic number. Their rotational overlaps are \(1,v_j,(3v_j^2-1)/2\), respectively. The return amplitude is therefore

\[
 g(v_j)=w_0/9+w_1v_j/6+w_2(3v_j^2-1)/36.
\]

Selecting \(w_0=(3t_*-4)/8,\ w_1=0,\ w_2=1\) gives \(g=(t_*/24)(1-2f(j))\). All weights have magnitude at most one, so a coherent spin measurement and a flag qubit can implement the contraction. This circuit has no whole-sample bypass. Its successful gate probability is \(t_*^2/576\), or **1/9,216** for the same example. It uses two target photons per illuminated address with one opening per film. The coherent four-qubit filter is an additional operation outside the specimen.

These success probabilities are constructive bounds. To obtain the controlled Boolean response \((-1)^{b f(j)}\), a calibrated reference pixel \(j_0\) with \(f(j_0)=0\) suffices. Store \(j\), address \(j\) on the \(b=1\) branch and \(j_0\) on the \(b=0\) branch, then uncompute the physical address after a common successful projection. A bare phase oracle has an unobservable overall sign without such a reference. Computing with the gate also requires handling failures. An absorbed photon can leave the pixel address in a private bath, destroying coherence of the work register on a failed attempt. Repeating on that register is justified only by a separate recovery or a verified address-independent failure action. Coherent amplitude amplification would require access to the inverse of a suitable dilation.

Shen and Choi distill a specified noisy Boolean *unitary* oracle, with hypotheses on index errors and query access. An independent sign per spatial pixel can dephase an entire binary address, and a marked-subspace projection has input-dependent acceptance. The film flag alone supplies neither their oracle nor their noise assumptions. The reflection construction gives an explicit interface whose successful action can be checked. Its failure channel and physical sampling cost determine whether an algorithm can exploit it. [Shen and Choi, especially Sections III–IV](https://arxiv.org/html/2609.31596) · [Model that directly implements their noisy oracle](addressed-oracle.md) · [Reproduce the interference and dose calculations](check_filter_oracle.py)
