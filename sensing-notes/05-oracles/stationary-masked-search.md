# Locating a reversed sinusoidal response with two stationary devices

One of $M$ addressable regions has reversed susceptibility to a common drive. Its phase is unknown and refreshes between probe packets. For $M=1,024$ and **16 internal modes**, a switch of two stationary, correlated unitaries locates the region with at least **95.36% success in 34 packets**. A receiver committed to one spatial order per packet needs **at least 65** for 95%. At 4,096 locations and 32 modes the comparison is **67 versus at least 262**. Both receivers can address the whole region coherently and retain arbitrary quantum memory. The counts assume one use of each realized device per completed packet, then fresh settings. This note derives the source and a first bound based on the trace distance. The sharper counts use a direct bound on the physical marked and unmarked outputs. [Stronger bound, including fixed internal dimension](../supporting/response/stationary-pauli-progress.md)

The signal variable is a material response sign. Opposite electro-optic responses in an integrated interferometer give one physical motivation. Implementing the matched internal transformations specified below throughout an array is an additional experimental requirement. The sinusoidal drive supplies the phase and the switch turns it into a flagged operation on spatial amplitudes. This connects the sensing task to Shen and Choi's question of obtaining a reliable operation from access to a noisy unknown system. [Demonstrated push–pull electro-optic response](https://opg.optica.org/ol/abstract.cfm?uri=ol-20-3-288) · [Oracle Distillation](https://arxiv.org/abs/2609.31596)

## Two boxes that each have the same action at either arrival time

Let $s_m=-1$ at the one exceptional region, $s_j=1$ elsewhere and $S_m=\sum_j s_j|j\rangle\langle j|$. The carrier encodes an address $j$ and an internal register of dimension $d=2^k$. For each packet sample two uniform signed, anticommuting Hermitian Pauli strings $Z,G$ on this register. Define $V=iZG$. The signed nonidentity Pauli marginals of $Z$ and $V$ agree by permutation symmetry of the anticommuting pairs. The drive is $u=1.6\cos\phi$ with independent uniform $\phi$. The model holds this drive constant throughout the two contacts. At each $j$ draw an independent uniform Pauli mask $C_j$ from the unsigned strings commuting with $Z$. Draw independent uniform cube roots of unity $x_j$ per address and one further common root $\zeta$. Masks and rotations may depend on the common frame as specified. The random choices themselves are independent of the unknown location.

In a single packet the two devices are block diagonal in $j$, with fixed blocks

$$
 R_j=e^{i s_j uG/2},\qquad
 A_j=x_j R_j Z C_j R_j,\qquad
 B_j=\zeta\bar x_j R_j^\dagger C_j^\dagger R_j^\dagger .
$$

The sample supplies the local sign inside $R_j$. Constructing this source means implementing two oppositely coupled half-pulses at each of the two sites, matched Pauli masks across sites and a common frame over the aperture. A known classical control that programs $m$ and hands the settings to the receiver would already reveal the answer. The boxes are opaque to both receivers. The benchmark counts full-width packets, with one allowed interrogation of each device per packet and no reuse of its settings. It grants ideal local receiver operations. The total carrier dimension is $Md$.

There is a useful reduction in the physical coupling. A single common Clifford $U$ can realize $Z=U Z_1 U^\dagger,\ G=U X_1 U^\dagger$ on all regions. A uniform Clifford samples the required signed anticommuting pair because these pairs form one orbit (extend them to a symplectic Pauli basis). Thus the unknown specimen only needs to rotate **one** internal two-level degree of freedom in that representation. The other $k-1$ qubits, and the common frame changes, belong to the source. In that basis the masks on the first qubit are $I$ or $Z_1$; those on the other qubits are single-qubit Pauli products. Each complete route still uses four signed half-pulses in total. Enclosing this transducer in the specified masks, permitting two spatial orders, and preventing a direct unmasked readout of the same coupling are substantive requirements on a proposed realization.

The stated independently sampled pixel arrays give an exact finite-setting variant with shorter private seeds. The charge-sector calculation uses products of at most four $x_j$ phases in one density matrix, so four-wise independent uniform trits give exactly the same packet map. Index regions by distinct elements of $\mathbb F_{3^r}$, $3^r\ge M$, evaluate a uniformly random cubic of degree at most three, and apply a fixed nonzero $\mathbb F_3$-linear functional to obtain each trit. Four-point independence follows by interpolation. For the $C_j$ it suffices to have pairwise independent centralizer elements conditional on $Z$; the only cross-address mask moment in a same-address sector involves two such elements. In exposed sectors the complete map may change under the shorter mask distribution, but it still agrees with the null whenever $m$ is outside the exposed addresses, which is all the lower bound uses. Label the $2^{2k-1}$ commuting Paulis by $2k-1$ bits. With $n=\max(\lceil\log_2 M\rceil,2k-1)$, two private uniform elements $a,b$ of $\mathbb F_{2^n}$ suffice: take $2k-1$ independent linear coordinates of $aj+b$. For $M=1024,d=16$, this takes 20 binary bits for the address-dependent Pauli masks and 28 trits for the scalar masks per packet, plus the common frame, piston and drive. This counts random settings, excluding the hardware needed to deliver them to the array.

Since $C_j Z=Z C_j$ and $ZG=-GZ$, the two forward orders have outputs

$$
 B_j A_j=\zeta W_j,\quad A_j B_j=\zeta\bar W_j,\qquad
 W_j=Z e^{i s_j uG}=\cos u\,Z+s_j\sin u\,V,\quad
 \bar W_j=Z e^{-i s_j uG}.
$$

The bar on $W$ denotes the opposite drive here. Interfering the two orders in the plus/minus basis leaves the address unchanged on plus and applies $S_m$ on minus. In either case the internal output factors from the address for a product input. Even with an existing reference on the address, the receiver can refresh the internal target and reuse the address. Minus occurs with probability $q=\mathbb E\sin^2 u=[1-J_0(3.2)]/2=0.660094\ldots$, independently of the input.

Prepare uniform address amplitudes. After each minus apply Grover diffusion; after each plus do nothing. With a hard deadline of $N$ packets, the measured-location success probability is exactly

$$
 \sum_{t=0}^N {N\choose t}q^t(1-q)^{N-t}
       \sin^2\!\left[(2t+1)\arcsin(1/\sqrt M)\right].
$$

The internal frame and sampled drive need never be estimated. One can also stop after a fixed number of successes and reserve enough attempts for that count. The fixed-confidence cost is $O(\sqrt M)$ at constant $q>0$.

## What a receiver with a classical choice of spatial order can retain

Assume packets are completed consecutively. The receiver can inspect its past record to select either order, change addresses, use entangled ancillary carriers or memories, and take coherent superpositions of a forward use, its true adjoint and a bypass at each site. A reference that reveals the mask settings, a second use of the same sampled operation, multiples of its pulse area or a separate physical time-transpose are additional resources. The lower bound below covers the stated access to the two stationary boxes.

Purify the receiver and take the output cut directly after its last unknown contact, before its known decoder. Average the $x_j,\zeta$ phases, keeping the resulting charge sectors in an inaccessible environment. Any nonzero indexed phase charge is supported on at most two addresses. All occupied addresses in such a history are in that support because there are at most two contacts. A change at any other location leaves its map invariant. The zero indexed charge permits both contacts forward on the same $j$, or both adjoint on the same $j$, and the two are distinguished by the common $\zeta$ charge. Empty use is independent of the mark. No sum of two identical charges vanishes modulo three.

In each of the two same-address sectors, condition on $Z,G,u$. For different $j$, the masks $C_j$ are then independent. The conditional outer product of amplitudes splits into the outer product of the sum of their means, plus a positive covariance at each individual address. The latter can change only when that address is marked. Collect these local terms and the earlier bounded-support terms as the **exposed sectors**.

To evaluate the remaining mean let $K_j$ be the same-address, chosen-polarity block of the intermediate contraction, carrying all interposed receiver memory. For an internal matrix $F$ put $k_{F,j}=d^{-1}\operatorname{Tr}_{\rm int}[(F\otimes I)K_j]$ and $k_{0,j}=d^{-1}\operatorname{Tr}_{\rm int}K_j$. The internal Pauli strings invariant under conjugation by the entire commuting subgroup of $Z$ are $I,Z$. The twirl of any $K$ is therefore $I\otimes k_0+Z\otimes k_Z$. Applying this identity to the middle block of $B_j K_j A_j$ gives the conditional mean with the scalar phase removed,

$$
 W_j\otimes k_{0,j}+I\otimes k_{\bar W_j,j}.
$$

For example the twirled middle block is $R_j^\dagger K_j R_j$. Its $Z$ coefficient is $k_{\bar W_j,j}$ by cyclicity of the partial trace on internal factors. The same formula holds for $B$-first with both adjoints; the two other combinations exchange $W_j,\bar W_j$.

For either sector, write $T_j$ for the input amplitude on address $j$ and the indicated first polarity, before the unknown first contact. For a uniform nonidentity signed Pauli $F$ define

$$
 P_F=\sum_j |j\rangle (F\otimes k_{0,j})T_j,\qquad
 Q_F=\sum_j |j\rangle (I\otimes k_{F,j})T_j .
$$

The address ket refers to the outgoing physical rail. Sum the completely positive maps from the two polarities, using independent sector labels in the Kraus representation. Write $\Phi_c=\mathbb E\,\mathrm{Ad}(P_F+Q_F)$, $\Phi_s=\mathbb E\,\mathrm{Ad}(P_F-Q_F)$ with that sector sum understood. Here $\mathrm{Ad}(L)\rho=L\rho L^\dagger$. The cosine term couples to $F=Z$, the sine to $F=V$. Their cross term averages to zero because the drive is symmetric and independent of the masks. A change of sign of the entire sine amplitude for one order or polarity changes none of these maps. The complete mean-sector operation is consequently

$$
 \mathcal A^{\rm mean}_m=(1-q)\Phi_c+q\,\mathrm{Ad}(S_m^{\rm out})\circ\Phi_s,\qquad
 \Phi_0=(1-q)\Phi_c+q\Phi_s
$$

where $\Phi_0$ is its null operation (all signs positive) and $S_m^{\rm out}$ acts on the last physical address. The two maps $\Phi_c,\Phi_s$ can differ; an intermediate instrument can learn something about a mark's application without direct access to the switch.

## Bounding the cost of this residual information

Define a comparison packet that keeps every exposed sector and replaces only the mean operation by $(1-q)\Phi_0+q\,\mathrm{Ad}(S_m^{\rm out})\circ\Phi_0$. It is completely positive. For each input, the new mean has precisely the original mean's total trace because output conjugation preserves trace. Thus the complete packet is trace preserving and agrees with the physical null experiment.

Pauli Parseval for a contraction $K_j$ gives

$$
 \sum_{F\ {\rm unsigned,\ all}}k_{F,j}^\dagger k_{F,j}
    =d^{-1}\operatorname{Tr}_{\rm int}(K_j^\dagger K_j)\preceq I .
$$

Hence $\mathbb E_{F\ne I} k_{F,j}^\dagger k_{F,j}\preceq I/(d^2-1)$ and $\|k_{0,j}\|\le1$. The outgoing $j$ rails are orthogonal. The sum of $\|T_j\psi\|^2$ over $j$ and **both** polarities is at most one for normalized input: they select disjoint address/polarity components at the first unknown contact. Branches of a classical order choice can likewise be conditioned on its retained record. This yields $\mathbb E\|P_F\psi\|^2\le1$ and $\mathbb E\|Q_F\psi\|^2\le1/(d^2-1)$, including a purifying reference. Expanding $\Phi_c-\Phi_s$ gives only $2\mathbb E(P\rho Q^\dagger+Q\rho P^\dagger)$; trace-norm Cauchy–Schwarz bounds its norm on any extended input state by $4/\sqrt{d^2-1}$.

The physical-minus-comparison difference equals $q(1-q)(\mathrm{Ad}(S_m^{\rm out})-I)(\Phi_s-\Phi_c)$. The half trace distance per completed packet is at most

$$
 \varepsilon_d=\frac{4q(1-q)}{\sqrt{d^2-1}} .
$$

By contractivity and telescoping, the two experiments' probabilities of any declared outcome differ by at most $N\varepsilon_d$ after $N$ independent completed packets, including protocols retaining quantum memory across them.

For completeness, dilate the null comparison packet to an isometry $J$. Let $E_m$ select exposed sectors whose support contains $m$ and $F_m$ select the mean-sector output on address $m$. These act on disjoint sectors with $\sum_m E_m\le2I$, $\sum_m F_m\le I$. A valid subchannel of the marked comparison experiment is obtained by retaining the amplitude $(I-E_m-2qF_m)J$. In the exposed sectors this omits only terms that may have changed; in the mean sector it uses the mean amplitude of the mixture of identity and mark, with their positive covariance as remainder. Across packets compare this subnormalized amplitude with the fully purified null vector. On a projection attenuated by $1-k$, the increase in squared distance is at most $k/(2-k)$ times the squared norm of the corresponding null projection, by completing the square. With $k=1,2q$ and the disjoint families above, the sum over $m$ of squared distances grows by at most $\max(2,q/(1-q))=2$ per packet. If the physical strategy succeeds uniformly with probability $1-\delta$, the comparison strategy succeeds with probability at least $1-\delta-N\varepsilon_d$. Comparing the shadow outside the correct answer to the probability assigned there by the null and applying Jensen's inequality gives

$$
 2N\ \ge\ M\,[\sqrt{1-1/M}-\sqrt{\delta+N\varepsilon_d}]_+^2 .
$$

This proof does not assume identical polarization states at intermediate steps. The receiver may transfer the first output to memory and send a fresh entangled system to the second device. Interleaving unfinished stationary packets is open. The related time-dependent aperture admits a separate interleaving proof. [Full shadow argument and interleaving result for that aperture](../supporting/response/push-pull-search-converse.md)

## Sizes from the trace-distance bound and comparison with the sharper proof

At fixed $q,\delta$ away from trivial endpoints, the displayed inequality implies $\Omega(\min\{M,d\})$ ordinary calls: either $N\varepsilon_d$ is bounded below by a positive constant or the square bracket has a positive lower bound. Thus $d=\Theta(M)$ suffices for $O(\sqrt M)$ versus $\Omega(M)$ in packets. At fixed $d$, this argument makes no asymptotic separation. For ideal receivers the following finite cases need many fewer internal modes than locations.

| Locations | Internal modes | Switched packets | Achieved success | Fixed-order packets required for 95% |
|---:|---:|---:|---:|---:|
| 1,024 | 64 | 34 | 95.3677% | ≥36 |
| 1,024 | 128 | 34 | 95.3677% | ≥57 |
| 1,024 | 256 | 34 | 95.3677% | ≥86 |
| 4,096 | 128 | 67 | 95.6774% | ≥84 |
| 4,096 | 256 | 67 | 95.6774% | ≥141 |
| 4,096 | 512 | 67 | 95.6774% | ≥226 |

The same flagged mark/idle instrument permits a restart upon destructive packet loss and two-reference verification of candidates. With independent 5% full-address loss and 0.5% independent errors in recording the surviving flag, the switched receiver succeeds with probability at least 95.0443% by packet 194 at 1,024 sites. At $d=2,048$ the ideal fixed-order floor is 202. With 4,096 sites, 5% loss and 1% independent flag errors, 780 switched packets suffice for 95.0105%; $d=8,192$ gives an ideal fixed-order floor of 808. These dimensions illustrate the price of this particular proof under sizeable loss. An address-dependent mask or phase error need not look like a classical flag error. [Verified restart protocol](restarting-a-lossy-phase-search.md) · [Pauli identities and conservative numerical checks](check_stationary_masked_search.py)

The physically consequential unknown is how much internal masking a small probe really needs. A conventional path interferometer that implements both complete orders realizes this switch. Some reciprocal optical implementations offer a second resource that exactly cancels the proposed separation. Suppose each device supplies a coherent choice between its forward transformation and its transpose including the same scalar mask. An ordinary receiver in fixed spatial order can superpose $BA=\zeta W_j$ and $B^T A^T=(AB)^T=\zeta\bar W_j^T$. Feed half a maximally entangled pair to the internal register and measure its output in the Pauli Choi basis. Only the $Z$ and $V$ labels are possible, regardless of their unknown identities. Every observed unsigned Pauli $F$ has a computable transpose sign $\epsilon_F=(-1)^{\#Y(F)}$. On the $Z$ component the two path amplitudes have relative sign $\epsilon_F$; on the $V$ component it is $-\epsilon_F$. Correcting the interference result by this known sign perfectly labels the identity and $S_m$ on the spatial register, reproducing the switch's search at any $d=2^k$. A native adjoint conjugates the scalar phases and does not supply this access. An experiment would have to establish which transformations its ports actually provide. [Experimental coherent time direction in optical polarization](https://doi.org/10.1103/PhysRevResearch.6.023071)
