# Finding one reversed optical response when photon loss destroys the search state

One of 1,024 addressed sites responds with the opposite phase to an alternating field. A two-route receiver locates it in at most **194 single-carrier packets with 95.0443% success**, even when **5% of all packets destroy the address state** and **0.5% of surviving route flags are read incorrectly**. An ideal receiver that fixes the two sites' spatial order needs at least **309 completed packets**, or **206** if it can interleave packets. At 4,096 locations, 5% loss and 1% flag errors, the corresponding counts are **780** versus **1,235** or **823**. These are theoretical comparisons for the same masked optical aperture and the same sinusoidal drive. [Access model, fixed-order lower bounds and interferometer requirements](../supporting/response/push-pull-search-converse.md)

The optical model has two named sites with distinct early and late transformations. On address \(j\), the two complete paths encounter equal and opposite phases \(+us_j,-us_j\), up to a common output frame. The unknown spatial response \(s_j\) is \(+1\) except at the exceptional site. Both paths encounter the same drive \(u=A\cos\phi\); \(\phi\) is uniform and fresh in every packet. Fresh private matched masks conceal the individual paths. Recombining the routes gives an input-independent flag. One output applies \(S=\mathrm{diag}(s_j)\) to the entire address superposition, the other leaves it unchanged. Opposite electro-optic responses have been demonstrated in a domain-inverted integrated interferometer. The addressed two-time apparatus and its noise model are assumptions of this calculation. [Push–pull electro-optic experiment](https://opg.optica.org/ol/abstract.cfm?uri=ol-20-3-288)

Here the **peak optical phase is 1.6 radians**, higher than the 0.7-radian example in the base proof. It gives \(q=\mathbb E\sin^2u=[1-J_0(3.2)]/2=0.660094\ldots <2/3\). The ideal fixed-order lower bounds therefore keep denominators 2 for completed packets and 3 with interleaving. A packet can interact once with each named site on a coherent spatial superposition. The figures count launches, including all restarts and candidate verification. They do not bound the cost of building the aperture, the number of pixels or the performance of a bright camera with unrestricted photons.

## Which physical visibility errors are covered?

In the scalar array, conditioned on survival, let the two path amplitudes be \(\sqrt h\) and \(e^{i\Delta}\sqrt{1-h}\), uniform across all addresses. After the balanced recombiner, the amplitude at each exit is \([\sqrt h\,e^{iu S}\pm e^{i\Delta}\sqrt{1-h}\,e^{-iu S}]/\sqrt2\). Expanding into \(I,S\) and averaging the fresh symmetric drive removes the cross term because \(\mathbb E[\sin u\cos u]=0\). The physical joint instrument on flag and address is then exactly a true mark/idle instrument followed by a classical bit flip \(e=(1-V)/2\), where \(V=2\sqrt{h(1-h)}\,\mathbb E\cos\Delta\). Common phase jitter or deterministic common phase offset and path imbalance are allowed when independent of the sampled drive. Under these conditions the 0.5% and 1% flag-error examples correspond to **99% and 98% path visibility**. Address-dependent relative phases require a different model. [Scalar implementation and mask accounting](../supporting/response/scalar-push-pull-search.md)

## A restart that never announces the wrong location

1. Start a carrier in the uniform superposition of locations. On a reported phase-mark flag apply Grover diffusion. On a reported idle flag continue. A destructive loss returns this search to its starting state.
2. After \(t\) reported marks measure the address to obtain a candidate \(j\). Store that index classically. The short searches in the examples need between 9 and 15 marks.
3. Choose two distinct comparison sites \(r_1,r_2\), both different from \(j\). For each comparison, prepare \((|j\rangle+|r_i\rangle)/\sqrt2\) on a fresh carrier. Repeat the comparison after loss or a reported idle. On a reported mark, measure whether the relative sign changed. Always complete both comparisons. Accept the candidate only if both changed; otherwise start a new search.

If the candidate is wrong, at least one comparison site has the same susceptibility as the candidate. Neither identity nor \(S\) can flip that pair's relative sign. Consequently classical route-flag errors cannot result in accepting a wrong candidate. The deadline can expire without an answer. This property assumes an accurate final relative-sign measurement, exactly one exceptional site, and pure \(S\) or identity as the two physical outputs before classical flag errors. A lossy branch erases the whole data register, with a detectable loss indication independent of the address. Other errors, including path-dependent attenuation, phase-mask mismatch, spatial cross talk and diffusion error, require a different bound.

One realization uses a stationary address register. Coherently correlate its computational-basis label with the spatial mode of a fresh photon, \(|j\rangle_R|0\rangle_P\mapsto|j\rangle_R|j\rangle_P\). Detect the photon's exit port \(f\) and its spatial mode in the discrete Fourier basis \(k\). The induced operation on the register is \(c_f Z_M^{-k} S^f/\sqrt M\) up to global phase, where \(Z_M|j\rangle=e^{2\pi i j/M}|j\rangle\) and \(|c_f|^2\) is the port probability. The Fourier record is uniform even for an address entangled with a reference. Correct the known \(Z_M^{-k}\) phase and act on the reported flag. This uses destructive optical detection while preserving the stationary search state on each detected photon. A lost photon can carry the whole address label into the environment; the protocol discards and resets the search. Simply counting the carrier in a resolved spatial pixel would instead measure the unknown address. This version requires a coherent register-to-mode interface, Fourier optics, quantum memory and conditional diffusion. At 1,024 sites that is ten address qubits and 1,024 optical modes. The cost metric charges all packets and assumes ideal local register operations. [Relation to noise protection for oracle queries](https://arxiv.org/abs/2609.31596) · [Loss of the physical address and the protected-memory bound](../supporting/oracles/marked-interface-address-loss.md)

## Hard deadline calculation

Write \(\ell\) for destructive packet loss, \(\eta=1-\ell\) and \(e\) for the independent probability of reversing a surviving route flag. In a search step the probabilities of correctly advancing and correctly staying idle are \(a_0=\eta q(1-e)\) and \(b_0=\eta(1-q)(1-e)\). A false advance occurs with probability \(\eta(1-q)e\), and a false idle with probability \(\eta q e\). The total observed advance probability is \(a=a_0+\eta(1-q)e\). If no flag was wrong before reaching depth \(t\), the probability that the measured candidate is correct is
\[
 p_M(t)=\sin^2[(2t+1)\arcsin(1/\sqrt M)] .
\]
The two verification attempts with reported marks are both genuine with probability \((a_0/a)^2\). Conservatively give zero success credit to a search with any mistaken flag, let it finish paying for its two verifications and reset. An actual success in such a run can only make the protocol stop earlier.

Propagate nonnegative probabilities over clean and contaminated search depths, the two verification stages, and a completed outcome. The verifier bounds \(J_0\) by rational alternating-series endpoints, computes \(p_M(t)\) exactly, rounds transition probabilities and propagated mass down, and charges each clock step as a fresh query. Its certificate is an achieved lower bound without a Monte Carlo sampling error. [Standalone checker](check_restart_phase_search.py)

| Locations | Loss | Flag errors | \(t\) | Routed packet cap | Guaranteed success | Ideal ordinary, completed | Ideal ordinary, interleaved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 256 | 5% | 0.5% | 9 | 64 | 95.0623% | ≥77 | ≥52 |
| 1,024 | 5% | 0.5% | 13 | 194 | 95.0443% | ≥309 | ≥206 |
| 4,096 | 5% | 1% | 15 | 780 | 95.0105% | ≥1,235 | ≥823 |
| 4,096 | 10% | 0% | 10 | 1,153 | 95.0112% | ≥1,235 | ≥823 |

The bounds establish separations in both timing models in the middle two rows. The other rows establish one for completed packets.

## A constant loss rate can leave a constant-factor advantage

At fixed \(t\), the probability of finishing the search stage before a loss is \(r^t\), \(r=a/(a+\ell)\). Its mean cost is \((1-r^t)/\ell\) since each live pass loses with probability \(\ell\). Two verifications then cost \(2/a\) on average. A complete cycle has mean length \(\mu_t=(1-r^t)/\ell+2r^t/a\). Its guaranteed success probability is \([a_0/(1-b_0)]^t(a_0/a)^2p_M(t)\). Each cycle starts with a new carrier, and the lengths have finite variance independent of \(M\).

For large \(M\), \(M p_M(t)\to(2t+1)^2\). Repeating independent cycles, the limiting upper coefficient of \(M\) in the packet cap required for 95% success is therefore
\[
 \frac{\log(20)\,\mu_t}{[a_0/(1-b_0)]^t(a_0/a)^2(2t+1)^2}.
\]
To justify a hard deadline, provision an arbitrarily small positive fractional allowance on the mean total length for a prescribed number of cycles. By the law of large numbers the probability of exceeding this allowance tends to zero; choose a correspondingly stricter timeout error before taking the limit. Independence between the length and the success of an individual cycle is unnecessary. At \(\ell=0.05,\ e=0.005,\ t=19\) the coefficient is **less than 0.158**. The ideal interleaved ordinary lower bound has asymptotic coefficient \((1-\sqrt{0.05})^2/3>0.2009\). Both costs here are linear in the number of locations. At zero destructive loss and with accurate flags the routed protocol has the stronger square-root scaling. Heralded destruction of every address qubit differs from an idle flag that preserves the address. [Whole-register noise in quantum search](https://arxiv.org/abs/2309.14944)
