# Searching for a reversed response through two oppositely driven routes

A fluctuating drive can apply an unknown spatial phase mark some of the time. If the carrier follows both site orders coherently, the interference port flags exactly when that mark was applied. For **1,024 possible locations**, at most **157 fresh packets** locate a single reversed response with **97.029% success** in the model below. An ideal receiver committed to a fixed spatial order needs **at least 309 packets for 95% success** if it finishes each packet before starting another, or **at least 206** if it interleaves their named link openings. Both bounds allow coherent access to all 1,024 locations, arbitrary quantum memory and inverse visits. At 4,096 locations the corresponding counts are **289 routed, at least 1,235 consecutive fixed-order or at least 823 interleaved fixed-order**. The separation scales as \(O(\sqrt M)\) versus \(\Omega(M)\) for fixed drive statistics. It concerns two physical sites with distinct early and late links. A conventional interferometer allowed to follow both complete routes coherently can implement the faster search.

## The packet and the measure of cost

For \(M\ge3\) locations, let \(s_j=+1\) except at the unknown location \(m\), where \(s_m=-1\). Write \(S_m=I-2|m\rangle\langle m|\). The signal is the location of the exceptional sign; an overall reversal of all signs leaves a phase oracle unchanged. The carrier has an address register and a \(d\)-mode internal target, \(d\) even. During one packet let

\[
 H_j=\exp(iu s_j G),\qquad G^2=I,\quad \operatorname{Tr}G=0 .
\]

Here \(G\) is a common involution with an independently randomized isotropic eigenbasis, so \(\mathbb E G=0\). The scalar drive \(u\) is common to all addresses and both routes of the packet, and independent of all mixers and of \(G\). Each \(X_j,Y_j\) is an independent Haar \(U(d)\) matrix. A separate Haar matrix \(Z\) is common across the aperture. All these nuisance variables refresh independently from packet to packet. The four forward links are

| Site | Early link at \(j\) | Late link at \(j\) |
|---|---|---|
| \(A\) | \(X_j\) | \(Z H_j^\dagger Y_j^\dagger\) |
| \(B\) | \(Y_j\) | \(Z H_j X_j^\dagger\) |

The opposite signs on the two late arms are essential. They differ from the [single-retarder Wilson source](../../03-models/noncentral-wilson-sensing.md). A packet is one realization of the full aperture. A branch may use each site once, on a superposition of addresses, with a forward operation, an adjoint including the corresponding scalar phase, or a bypass. For the ordinary receiver, the first site is chosen classically before its first unknown contact. It may change on the next packet. Early–early and late–late visits are allowed sequentially within the indicated opening. Late followed by early is unavailable. The receiver can change address, entangle another carrier, measure, feed back and relay memory between the two visits. It can carry the resulting memory into the next fresh packet. The second converse below also allows a laboratory-chronological interleaving of the four named openings of different packets.

## A heralded mark followed by standard quantum search

The complete histories \(A_E\to B_L\) and \(B_E\to A_L\) give \(ZH_j\) and \(ZH_j^\dagger\). Recombine their equal superposition. The two amplitude maps on the address and internal target are

\[
 K_+=\cos u\,(I\otimes Z),\qquad K_-=i\sin u\,(S_m\otimes ZG).
\]

The plus outcome leaves the data unchanged and the minus outcome implements the exact mark on arbitrary data, including an entangled input. Each flag is independent of the input address. The mutable internal mode may be discarded. The timing or route flag must be available without measuring the computational address. If \(u=.7\cos\phi\) with fresh uniform \(\phi\), successful marks occur independently with probability \(q=[1-J_0(1.4)]/2=.21657244\). The receiver has no phase reference for \(\phi\).

Perform Grover diffusion after each successful mark, and retry after each idle flag. For \(t\) successful marks at \(M\) sites the conditional success is \(\sin^2[(2t+1)\arcsin(1/\sqrt M)]\). With a cap of \(N\) attempts multiply this by \(\Pr[\mathrm{Binomial}(N,q)\ge t]\), counting timeouts as failures. The first example uses \(t=25,\ N=157\), or at most **314 occupied site contacts**. The second uses \(t=50,\ N=289\). For constant \(q>0\) the usual fixed-confidence search needs \(O(\sqrt M/q)\) packets. A given single forward route supplies the unflagged mixture \(q\,\mathrm{Ad}(S_m)+(1-q)\,\mathrm{id}\) after the common output and eigenframe are averaged. The following proof covers the individual physical links and intermediate processing as well. [Faulty unstructured-search oracle](https://arxiv.org/abs/1202.1027) · [Numerical checks](check_push_pull_search_converse.py)

## Which address coherences survive one fixed-order packet?

It suffices to describe \(A\) first. Keep all accessible memory, purify measurements, and place the output cut directly after the last unknown operation. A known decoder can subsequently erase or recombine paths. For a late \(B\) use, the controlled physical address at this cut has orthogonal output rails \(|j\rangle\). Start by expanding ket histories. The independent scalar rotations of \(X_j,Y_j\) label each word by its integer charge at every location; the scalar rotation of \(Z\) gives an additional integer. Averaging the phases eliminates cross terms between different charge labels. We may retain the label in an inaccessible environment.

**Sectors exposing at most two addresses.** An occupied elementary link contributes one signed unit to exactly one \(X_j\) or \(Y_j\) charge. There are at most two contributions. If the resulting indexed charge vector is nonzero, its support specifies all occupied addresses in that sector, a set \(J\) of size at most two. Cancellations at some additional address would require at least three contributions. For any \(m\notin J\), the entire sector map under mark \(m\) equals its null map, where the null has all \(s_j=+1\). This holds for every input, independent of how the receiver chooses its second contact. The empty word is signal-independent.

**Two sectors retain a superposition of many addresses.** Vanishing indexed charges require the two contacts to use the same location and mask in opposite powers. In fixed chronological \(A\)-before-\(B\) order only \(A_{E,j}\to B_{L,j}\) works. The polarities can both be forward or both adjoint. The charges of \(Z\) are \(+1,-1\), so these two sectors are independent. A classical \(B\)-first commitment interchanges the site labels, \(X,Y\), and \(H,H^\dagger\); the resulting formula has the same \(q\).

For each polarity, condition on \(u,G,Z\) and average the address-local \(X_j\) amplitude before taking its outer product. Different \(j\) use independent masks. The complete sector map splits into the outer product of this sum of means and positive fluctuation covariances, one per address. Each covariance can depend on a mark only at that particular address. Include it among the preceding single-address sectors. This split is a valid completely positive decomposition even with rectangular memory maps.

To verify the mean maps explicitly, let \(T_j\) be the amplitude entering the first visit and \(K_j\) the pertinent block of the intermediate contraction. Both include all memory, branches and controls; a target matrix in the formulas acts trivially on that memory. For two forward uses the amplitude is \(Z H_j X_j^\dagger K_j X_j T_j\), with \(X_j\)-mean

\[
 ZH_j\left(I\otimes\frac{\operatorname{Tr}_{\rm target}K_j}{d}\right)T_j.
\]

For two adjoints the amplitude is \(X_j H_j^\dagger Z^\dagger K_j X_j^\dagger T_j\), with \(X_j\)-mean

\[
 \left(I\otimes
 \frac{\operatorname{Tr}_{\rm target}[(H_j^\dagger Z^\dagger\otimes I)K_j]}d\right)T_j.
\]

In the first expression the two terms of \(ZH_j\) are proportional to \(Z\) and \(s_j ZG\). In the second they are proportional to \(Z^\dagger\) and \(s_j(ZG)^\dagger\). The two corresponding base matrices have the same Haar law, and their cross moments vanish because \(\mathbb E G=0\) conditional on \(Z,u\). Thus for either mean-sector map, writing its null completely positive map as \(\Phi_0\), the marked map is exactly

\[
 (1-q)\Phi_0+q\,\mathrm{Ad}(S_m^{\rm out})\circ\Phi_0 .
\]

Here \(S_m^{\rm out}\) acts on the last physical address rail, before the known decoder. The null controls may attenuate the coherent branch or transfer information into memory. The identity requires neither a unit success rate in this sector nor an address-independent probability of reaching it.

## The lower bound across completed packets

For each packet, dilate the complete null experiment to an isometry \(V\) that retains all preceding sector and Kraus labels. Let \(E_m\) project onto the nonzero-charge and fluctuation sectors whose exposed address set contains \(m\). Let \(F_m\) project onto the two coherent mean sectors with final address \(m\). These are orthogonal. Within the exposed sectors \(\sum_m E_m\le 2I\), and on the disjoint coherent part \(\sum_m F_m\le I\). Both vanish on the empty sector.

In the marked experiment one may retain a subnormalized **shadow amplitude**

\[
 \widetilde V_m=(I-E_m-2q F_m)V .
\]

Tracing its environment gives a completely positive subchannel of the marked experiment. Indeed exposed sectors avoiding \(m\) are unchanged; those containing \(m\) are omitted, leaving a positive remainder. On each coherent sector the identity
\[
 (1-q)\rho+qS\rho S
  =[(1-q)I+qS]\rho[(1-q)I+qS]
     +q(1-q)(I-S)\rho(I-S)
\]
shows that the displayed shadow is the first term. Different sector labels occupy orthogonal environment registers. Composing across independent completed packets preserves positive domination of the shadow in the actual marked state. Known controls and classical choices of first site can be incorporated isometrically and act identically in both experiments.

Write \(\alpha\) for the fully purified null vector, \(\beta_m\) for the propagated marked shadow, and \(h_m=\|\alpha-\beta_m\|^2\). In a subspace with attenuation \(1-k\), the change in squared distance for vectors \(a,b\) is

\[
 \|a-(1-k)b\|^2-\|a-b\|^2
 =2k\Re\langle a,b\rangle-k(2-k)\|b\|^2
 \ \le\frac{k}{2-k}\|a\|^2 .
\]

Apply this at the isometry output with \(k=1\) on \(E_m\), \(k=2q\) on \(F_m\), and no change elsewhere. Summing over marks bounds the total progress per packet by \(\max\{2,q/(1-q)\}\), since the two families of projections live on disjoint subspaces. The null vector has unit norm. This controls an arbitrary adaptive receiver without requiring a causal sampler for its sector labels.

For uniform error at most \(\delta\), let \(p_m\) be the null probability of reporting \(m\). Dilate the last measurement to outcome projectors. The part of the actual marked state outside outcome \(m\) has weight at most \(\delta\), so the shadow there has norm at most \(\sqrt\delta\). The null vector there has norm \(\sqrt{1-p_m}\). Therefore \(h_m\ge[\sqrt{1-p_m}-\sqrt\delta]_+^2\). This is convex decreasing in \(p_m\), and \(\sum_m p_m\le1\). Jensen's inequality and the progress bound give

\[
 \boxed{\displaystyle
 N_{\rm fixed}\ \ge\
 \frac{M[\sqrt{1-1/M}-\sqrt\delta]_+^2}
      {\max\{2,q/(1-q)\}} ,\qquad 0<q<1.}
\]

The null was used as a mathematical reference. The task can promise there is exactly one exceptional location. Packet counts constrain the number of available specimens and opportunities; some comparator histories bypass contacts, so these are not absorbed-energy lower bounds. The [verifier](check_push_pull_search_converse.py) enumerates the fixed-order charge sectors in both directions, checks both coherent-map identities using noncommuting two-mode matrices, and recomputes the endpoint numbers.

## Interleaving unfinished packets

Take the physical elementary operations in an \(A\)-first packet to be \(A_E,B_E,A_L,B_L\), with the ability to skip or branch at each named opening. A path occupying \(B_E\) cannot then occupy \(A_L\) under its fixed spatial order. \(B\)-first has the site-swapped sequence. Allow arbitrary chronological shuffling of these operations across independent packets, including visits to other specimens between the two late-site openings. All three coherent choices of address, occupancy and polarity remain. The following proof uses **one named elementary invocation per port and time**. A continuous access period permitting additional invocations of the same stored matrix supplies a different circuit.

Represent the physical latent settings by private registers of square-integrable functions of that packet's independent random variables. A gate multiplies its amplitude by its value at those variables. Receiver controls and other packets' operations do not act on this private register. Distinct scalar-charge labels are orthogonal subspaces there. In an indexed-charge-zero sector, the part independent of all \(X_j\) is an orthogonal projection onto the conditional means used above; its residual functions depend on one \(X_j\) with zero \(X_j\) average. Residuals for different addresses are orthogonal. For \(B\)-first, use \(Y_j\) instead. Thus the exposed-sector projection \(E_m\) can be performed entirely on a packet's private register.

**A private projection realizes the final contraction.** Put \(H_0=\exp(iuG)\) and \(H_m=\exp(-iuG)\) for the marked location. In the forward free mean sector, additionally project the private functions of \(Z,G,u\) onto the span of the \(d^2\) entries of \(ZH_0\). Its null amplitudes are already in this span. On a marked-address amplitude the projection sends every entry of \(ZH_m\) to \(1-2q\) times the corresponding entry of \(ZH_0\). Indeed

\[
 \mathbb E\big[\overline{(ZH_0)_{ab}}(ZH_m)_{ij}\big]
   =\delta_{ai}\delta_{bj}(1-2q)/d,
 \qquad
 \mathbb E\big[\overline{(ZH_0)_{ab}}(ZH_0)_{ij}\big]
   =\delta_{ai}\delta_{bj}/d .
\]

The first identity uses the first Haar moment of \(Z\) and \(\mathbb E H_0^\dagger H_m=(1-2q)I\). In the adjoint free mean sector use the conjugate span. The earlier formulas hold entry by entry for arbitrary intermediate maps, including maps on other unfinished packets and their memories. Project away the exposed sectors containing \(m\); on the remaining nonfree sectors the two physical hypotheses agree. These projections solely on private registers can be postponed to the end of the whole network. Their joint acceptance gives a legitimate shadow with a positive remainder in the physical marked output. They are proof devices, with no herald given to the receiver.

**Move the comparison to the actual gate times.** Every early elementary gate is physically mark-independent. At the first *late* site in a packet, temporarily delete every active branch occupying address \(m\) immediately after its contact and before its known decoder. For \(A\) first this is \(A_{L,m}\). Its \(Y_m\) charge cannot be cancelled by a future \(B_L\), whose mask is an \(X\); an occupied earlier \(B_E\) on the same path was excluded by the order. Thus each such term of the full history expansion already vanishes under the final private projection \(E_m\). Deleting it early leaves the final projected vector unchanged, also with other packets' controls in between. On the terms that remain, the physical action at this first late site agrees with the null gate. The temporary deletion therefore costs at most one extra unit of summed squared-distance progress per packet, by the \(k=1\) inequality on the orthogonal active-address rails. This reasoning about final private postselection is needed: filtering accessible data mid-experiment alone would not imply positive domination.

At the last late site, commute its own private projection back to just after the contact. A full free amplitude terminates on that late site's outgoing address \(j\), so the marked private-projected action equals the null action followed by \(I-E_m-2qF_m\) at this location in the network. For early-only and bypass histories only the private sector label is needed. No later operation revisits the completed packet. Equivalently, expand all histories first, make the redundant first-late deletions in each packet, and apply each independent private-register projection at its respective last late opening. Intervening controls are linear and independent of this packet's latent variables; the local mean identities still hold with all other registers retained. This construction handles a classical first-site decision by conditioning on the permanent commitment record.

The same final minimum squared distance is now paid for by at most \(1+\max\{2,q/(1-q)\}\) units per packet. Consequently the preceding lower bound holds with that denominator in the interleaved experiment. At \(\delta=.05\) this requires **206 packets for 1,024 locations** and **823 for 4,096**. The sharper consecutive-packet bound avoids charging the temporary filter twice when the complete packet can be analyzed in one step. [Check the uncancellable first-late charges, private-span identities and both floors](check_push_pull_search_converse.py)

## What would make the comparison observable?

The internal polarization is optional if the array supplies a symmetric scalar drive. A separate construction uses three phase settings per private scalar mask, a common piston and equal-and-opposite time-dependent propagation phases. It also records which calibration settings and reference paths would let a laboratory receiver recover the mark directly. [Scalar phase-array construction](scalar-push-pull-search.md)

- **Clock and device boundary.** The physical task exposes early and late transformations in laboratory time. For fixed hidden settings the two forward routes have a formal clock-register realization: let each port apply its early or late matrix conditioned on a clock qubit, then increment that clock modulo two. Initialize it to early and keep the clock private. Switching the two enlarged unitaries gives the two displayed forward histories and returns the clock to its initial value. Both devices share the sampled nuisance settings. Independently averaging the two channels before switching them would lose the matching of the masks. The laboratory comparator receives the adjoint of the matrix at the **current** named opening. The literal inverse of the enlarged clock-increment unitary would move the clock backward *before* applying its conditional matrix, exposing the late adjoint at early input. The private clock represents the forward construction; it does not grant that inverse, explain same-window visits, or supply a programmable timestamp. Replaying an early gate after a late one changes the allowed histories.
- **Opposite response and hidden frames.** An integrated lithium-niobate Mach–Zehnder with one domain-inverted arm has demonstrated push–pull electro-optic response. The present design further needs matched coherent access to each location from both routes, inaccessible \(X_j,Y_j\) including their scalar phases, matched inverses at the corresponding late links, and a common output mixer and response axis within each packet. At 1,024 locations this means 2,048 independently sampled internal masks per packet, and the corresponding matched late settings. Both receivers get the same aperture, registers, link dimension and refresh schedule. The attainable refresh speed, total transmission and endurance of this array remain experimental questions. For the 157-packet example, if every destructive loss aborts and everything else is ideal, survival of at least \((.95/.97029452)^{1/157}\) per attempt suffices to retain 95% success. [Domain-inverted push–pull experiment](https://opg.optica.org/ol/abstract.cfm?uri=ol-20-3-288)
- **Carriers per realization.** If many simultaneous carriers can see the same masks, a fixed-order array can compare every signal-route Choi state to copies from a reference location. Equal signs give identical states. For opposite signs their overlap has modulus \(\lvert\operatorname{Tr}(e^{2iuG})/d\rvert=|\cos 2u|\), so an antisymmetric SWAP outcome identifies a difference with probability \(\sin^2(2u)/2\). Such tests can run in parallel with order \(M\) carriers per realization. The quoted lower bound counts single-carrier packets; many photons and reference copies in the same optical frame change that budget.
- **Direct alternatives.** Calibration records, a second simultaneous traversal of the same links, a physical transpose operation, a separate signed reference field, or a parallel image of the whole sign pattern can change the experiment. If the output mixer and axis persist long enough for two phase-opposite times on a common signal route, an entirely fixed-order time-bin interferometer obtains the heralded gate. It requires exactly the coherence that the fresh packet model removes. Any Mach–Zehnder or spatial interferometer already accessing both complete opposite trajectories reads the same flag as the switch. Distinguishing these cases experimentally requires measuring cross-address and cross-packet transfer coherence and accounting for reference and camera access. [Half-cycle fixed-order construction](../../05-oracles/wilson-clock-oracle.md)
