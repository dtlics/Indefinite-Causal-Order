# Reading a hopping phase or an exchange sign between two hot spins

A travelling probe can identify the phase of an excitation hop between two hot spins with **95.11% success in nine preparations**. For a specified distribution of collective magnetic-field fluctuations, a receiver that fixes which named site comes first needs **at least 230** even with a coherent bypass and arbitrary local meters. **Two stationary probes with coherent early/late activation recover the same nine-preparation result.** They use one pulse at each site. The experiment tests coherence between local activation times and does not uniquely identify a travelling quantum switch. A second example below treats the sign of isotropic exchange.

## Complete excitation transfer

Start two spins \(A,B\) in \(I/4\). A fixed local pulse can be applied at either site in either time window. Between the windows one excitation transfers according to

$$
|10\rangle\longmapsto-i e^{i\phi}|01\rangle,\qquad
|01\rangle\longmapsto-i e^{-i\phi}|10\rangle .
$$

The empty and doubly occupied states keep their amplitudes. During the transfer, the dimer acquires an unknown common Zeeman phase \(e^{i\alpha (N_A+N_B)}\), with a fresh draw on each preparation. Compare \(\phi=+\pi/4\) with \(-\pi/4\). On a single link that phase is defined relative to the calibrated local transverse pulse axes. Superconducting circuits have realized complex hopping amplitudes by modulating qubit couplings. Sensing an unknown link phase additionally requires a sample mechanism and maintenance of the relative pulse reference. [Roushan et al., complex hopping in superconducting circuits](https://www.nature.com/articles/nphys3930)

Apply \(X\) at \(A\) and \(Q_\beta=X\cos\beta+Y\sin\beta\) at \(B\), superposing \(A\)-early then \(B\)-late with \(B\)-early then \(A\)-late. Write \(M=X_AQ_{\beta,B}\) and \(\mathcal W_\phi\) for the noisy evolution between windows. The mixed-spin input and commuting *spatial* pulses reduce the \(X\) fringe of the order control to

$$
L_\phi=\tfrac14\operatorname{Tr}[M\mathcal W_\phi(M)]
=\tfrac12\big(\operatorname{Re}\mathbb E e^{2i\alpha}+\cos[2(\phi-\beta)]\big).
$$

The two terms come from the \(00\leftrightarrow11\) and \(01\leftrightarrow10\) coherences. For uniform \(\alpha\) the first vanishes. For an arbitrary common-phase law, choose \(\beta=\pi/4\) or \(3\pi/4\) with equal probabilities and reverse the sign of the reported bit on the latter setting. Its expectation is then \(+1/2\) or \(-1/2\) under the two hypotheses. Thus one specimen gives 75% success under each sign. A comparison to complete loss of the single-excitation coherence, with the same population transfer, gives 62.5% equal-prior success against a specified coherent sign.

**Why a chronological receiver is blind for uniform phase.** The phase average removes coherences between different total occupations. The only remaining terms that depend on the hopping phase map \(|10\rangle\langle01|\) to \(e^{2i\phi}|01\rangle\langle10|\), and likewise for the adjoint. Each such term is traceless on every one of the four qubits that label the initial and final sites in the channel's Choi matrix. In any pair of chronological ket and bra histories, four distinct site-time positions occur only if both histories make two full visits in opposite orders. A fixed-order strategy therefore misses at least one position, even in an interference term between different bypass histories. Its contraction with the signed difference has an identity on that leg and vanishes. Expanding arbitrary local interactions into an operator basis leaves this argument valid with auxiliary systems, adaptive interventions and joint readout across fresh dimers. It also holds for an exact random parity flip \(\alpha=0,\pi\) with equal weights, since the surviving even-sector coherence is identical for both signs.

**Imperfect collective dephasing.** If each preparation has a uniform phase with probability 0.99 and a fixed phase with probability 0.01, all ordinary outputs are identical on the event that all \(T\) phases came from the uniform component. Hence the chronological trace distance is at most \(1-0.99^T\), giving the 230-preparation floor at 95%. More generally let \(r=|\mathbb E e^{i\alpha}|\). Composing the phase average with complete parity dephasing removes only the even-to-odd and odd-to-even blocks. On those blocks the removed map equals \(r\) times a diagonal unitary conjugation applied to identity minus parity dephasing. The latter is half the difference of two unitary channels. A one-specimen replacement thus changes either hypothesis by at most \(r/2\) in trace distance, yielding ordinary distance at most \(T\,r\) after \(T\) trials. At \(r=0.01\) this gives a 90-preparation floor for any common-phase distribution.

If the exchange angle is \(g=\pi/2+\delta\), the switched bias after the two-setting correction is \(\sin^2(g)/2\) in magnitude. The diamond distance divided by two between either exchange unitary and its calibrated full-transfer value is \(|\sin\delta|\) for \(|\delta|\le\pi/2\), from the eigenphases \(0,\pm\delta\) of the relative unitary. Replacing each contact interval with its full-transfer value gives chronological distance at most \(T(r+2|\sin\delta|)\). Even at \(r=0.01,\ |\delta|=0.01\) radians this requires at least 31 ordinary trials at 95%, while the switched majority still takes nine.

**Stationary controls.** Give each site its own timing qubit with states \(E,L\). For the entangled clock state \((|EL\rangle+|LE\rangle)/\sqrt2\), each site fires once and exactly one contact occurs in each window. Measuring \(X\) on each clock and multiplying the outcomes gives the original fringe. The named-site order is coherently superposed, while both probes remain stationary. If simultaneous contacts are possible, even independent local clocks in \(|+\rangle|+\rangle\) work. Their measured parity is \(\tfrac12\operatorname{Re}(K_{EL,LE}+K_{EE,LL})\), where \(K\) is the interference between the indicated pulse histories. Both terms prepare \(M/4\) at the early boundary and read \(M\) at the late boundary, so both equal the same fringe. The local controls must retain coherence between early and late activation, share calibrated readout axes and leave no distinguishing time record.

A third receiver sends one arm through \(A\) twice and another through \(B\) twice. Its early cross term also prepares \(M/4\) and its late cross term reads \(M\). A specimen that limits only the total number of pulses permits all three versions. [Reproduce the history kernels and stationary-clock measurements](check_exchange_sign_dimer.py)

## Isotropic exchange with the same illumination constraint

Prepare two spins \(A,B\) independently in \(I/2\). During the delay between an early and a late local contact, they undergo

$$
W_h=cI-ihsP,\qquad c=\cos\theta,\quad s=\sin\theta,\quad h\in\{-1,+1\},
$$

where \(P\) swaps the two spins. Since \(P=(I+X_AX_B+Y_AY_B+Z_AZ_B)/2\), \(h\) sets the sign of isotropic Heisenberg exchange. A third candidate applies \(I\) or \(P\) with probabilities \(c^2,s^2\). All candidates use the same initial state, and each preparation gets fresh spins. The unknown sign stays fixed throughout the experiment. Electrical control of exchange and a square-root-of-SWAP operation have been demonstrated on double-quantum-dot spins. The two-time router and its path records are additional experimental requirements. [Petta et al.](https://pubmed.ncbi.nlm.nih.gov/16141370/) · [Partial-SWAP collision model](https://doi.org/10.1103/PhysRevA.65.042105)

Each history has two interaction windows, at most one local site contact per window, and at most one visit per site. The two histories share the same dimer and the same intervening evolution. A conventional receiver can choose its location order classically, prepare and store auxiliary systems, and apply arbitrary local instruments at the visited sites.

### The switched measurement

Prepare the order qubit in \(|+\rangle\) and a travelling qubit in \(|0\rangle\). Each site flips the travelling qubit. The local spin pulse depends on that qubit's incoming value. At \(A\) the pulses are \(X,Z\) for incoming \(0,1\). At \(B\) they are \(I,Y\). These are two fixed unitary contacts, including a physical passage through \(B\) on its identity setting. The travelling qubit returns to \(|0\rangle\) in both orders.

The two operators on the dimer are \(V_{AB}=Y_BW_hX_A\) and \(V_{BA}=Z_AW_h\). Their interference is

$$
L_h=\tfrac14\operatorname{Tr}(V_{BA}^\dagger V_{AB})=-hcs .
$$

In the expansion, the terms containing zero or two swaps vanish. For the two remaining traces use \(\operatorname{Tr}[(M\otimes N)P]=\operatorname{Tr}(MN)\). Their opposite imaginary parts come from \(\operatorname{Tr}(ZXY)=2i\) and \(\operatorname{Tr}(XZY)=-2i\). The stochastic exchange gives \(L=0\). At \(\theta=\pi/4\) a control-\(X\) measurement gives \(75\%\) success for the two coherent signs and \(62.5\%\) for one specified coherent sign versus the stochastic exchange, at equal priors. Independent order visibility \(v\) multiplies the fringe by \(v\).

### The chronological comparison

If \(A\) is visited first, the other spin still enters the evolution in \(I/2\). Tracing the early spin after \(W_h\) gives the transfer channel

$$
\Lambda_{A\to B}(X)=s^2X+c^2\operatorname{Tr}(X)I/2 .
$$

It is the same for either sign and for stochastic exchange. This operator identity remains valid on a subsystem entangled with an arbitrary laboratory memory. The early instrument can therefore prepare any joint state and the late instrument can make any measurement, with identical resulting statistics under the three candidates. Interchanging \(A,B\) gives the reverse-order result. Even two conventional contacts at the same site see the sign-independent return channel with \(s^2,c^2\) interchanged.

Coherently omitting a visit introduces an additional phase reference. Model a physical visit by a phase \(e^{i\phi_i}\) at site \(i\), shared by early and late passage, independent between sites and refreshed on each preparation. A uniform phase is equivalent here to an inaccessible flag recording **whether** the site was visited. The switch always visits both sites, so these phases cancel between its arms. In a definite-order experiment, phase averaging preserves cross terms only between histories with the same set of visited sites. The empty set is trivial. A single-site visit superposed across times depends on the same-site return channel. Visiting both sites in a given order fixes their time assignment and gives the transfer channel above. Thus with complete visit records all three candidates remain indistinguishable, including under temporally coherent bypasses and adaptive processing across preparations.

For partial records, write \(v_i=|\mathbb E e^{i\phi_i}|\), after compensating a known mean phase. The visit/no-visit dephasing map is a mixture of full dephasing with weight \(1-v_i\) and the identity with weight \(v_i\). Over \(T\) independent preparations the branch with both site records fully dephased every time has weight \([(1-v_A)(1-v_B)]^T\) and carries zero information. The chronological trace distance is at most one minus that weight. At \(v_A=v_B=0.01\), **95% success requires at least 115 chronological preparations**. The nine-preparation switched calculation assumes unit order visibility. The visit-record visibility and order visibility refer to different pairs of paths. [Reproduce the history kernels, fringes and sample counts](check_exchange_sign_dimer.py)

### Controls that change the comparison

- **Local clocks.** The stationary-clock construction also reproduces the pulse-counter fringe. Program \(X,Z\) at \(A\) and \(I,Y\) at \(B\) according to the chosen local time bin. The timing-insensitive visit records are the same in every clock history. Entangled complementary clocks respect the one-contact-per-window limit. Independent clocks need capacity for simultaneous activations.
- **Phase-referenced bypass.** In one arm apply \(X_A\) early and \(Y_B\) late. In the other apply \(Z_A\) late and skip \(B\). Both arms respect \(A\)-before-\(B\) whenever they visit both sites. Their bath operators reproduce \(V_{AB},V_{BA}\), and a stable bypass phase gives the full switched fringe. With the visit records above, this fringe acquires the factor \(v_B\).
- **Two contacts in a single time window.** With a second carrier and simultaneous access to both sites, the latter arm can make a dummy visit to \(B\) while applying \(Z_A\) late. Its visit set now agrees with the other arm. Even a complete timing-insensitive visit record then preserves the conventional fringe.
- **Polarization and direct spin readout.** If the untouched spin has Bloch-vector length \(p\), the transferred state acquires a term proportional to \(ihcs[\rho_B,X]\). Preparing the early spin along a perpendicular axis and reading the late spin gives trace distance \(p|cs|\) between signs. With complete two-spin preparation and readout, a \(|01\rangle\) input instead produces orthogonal outputs at \(\theta=\pi/4\).
