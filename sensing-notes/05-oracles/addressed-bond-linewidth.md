# Can a spin linewidth mark a location in a quantum search?

A two-spin bond can reveal a linewidth that is invisible in ordinary local spectra. An array of such bonds raises a different question: can an unknown broader line mark its *location* without destroying a superposition of locations? For independent dimers, directly addressing the two-contact spin experiment reads one noisy classical sample per call, even on a coherent address. For a collective disturbance and a calibrated reference, a modified device can return a clean phase mark. In a 64-site example, 50 global shots suffice for 95.54% location success with explicit errors. A receiver that can select only one classical location per global shot needs at least 240. The signal echo has a conventional implementation when a local contact is reusable. [Original dimer spectroscopy](../supporting/response/spin-dimer-linewidth.md) · [Soonwon Choi’s physical-oracle talk slides](https://events.perimeterinstitute.ca/event/1107/contributions/1949/attachments/141/281/Soonwon_Choi_talk_QSS_PI.pdf)

## Independent spin dimers measure their address

Let the unknown sample be an array of \(M\) modules. Each has two spins and the local Pauli contacts \(A=X_1,B=Y_2\). A query addresses one module \(j\) and applies the two full pulses, in the order selected by a route qubit. The other modules undergo the same free evolution they would have undergone without a query. Only the address, route and private receiver memory are returned. Each shot starts with independent Bell-diagonal specimens and independent reservoirs at the modules. States can be mixed, even at different fixed temperatures. The address is allowed to be entangled with arbitrary external data.

For a single module, \(P=X_1X_2\) preserves the state and commutes with its gap dynamics as a conjugation symmetry. It leaves \(A\) invariant and flips \(B\). In an off-diagonal address block \(|j\rangle\langle k|\), \(j\ne k\), module \(j\) sees one \(B\) on its ket history and none on its bra. Conjugating its trace by \(P\) reverses the sign of that block. Independence from the other modules makes the block exactly zero. The loss of coherence holds for every spin temperature in the model and every order input. Restoring the receiver’s physical address wire cannot restore the discarded information.

At an exchange revival, the order channel on a fixed module is dephasing with visibility \(g_j=e^{-4a_j\tau}\). Thus the complete interface is

\[
 {\cal N}(\rho)=\sum_j |j\rangle\langle j|\otimes
 [(1-p_j)\rho_{jj}+p_j Z\rho_{jj}Z],\qquad p_j=(1-g_j)/2.
\]

Here \(Z\) acts on the route and identity acts on all private memory. Measuring the address, obtaining one Bernoulli sample at that address and applying its Pauli \(Z\) simulates the channel. Conversely, an \(X\) readout on a route initialized in \(|+\rangle\) reads the Bernoulli bit exactly. This equivalence composes under adaptive queries with fresh specimens. It concerns the given two full pulses and the returned registers. Other controls on a specimen can implement a different oracle.

**Finite location test.** There are either no broad lines or exactly one. A narrow line has \(p_0=1/8\), a broad line \(p_1=3/8\). Require at least 95% correct under the null and at every possible location. Write \(N_j\) for the number of interrogations of \(j\). The adaptive log-likelihood chain rule gives \(D(P_0\|P_j)=\mathbb E_0N_j\,d(p_0\|p_1)\), with \(d\) the binary relative entropy in nats. The total probability of reporting any location under the null is at most .05. Applying data processing to the event “report \(j\),” summing, and using convexity gives

\[
 \mathbb E_0 N\ \ge\ M\,d(.05/M\|.95)\,/\,d(p_0\|p_1).
\]

For 64 locations this requires **at least 1,216.98 launches on average** under the null. An integer worst-case budget must allow at least 1,217. At 90% route visibility and 80% flagged survival the two registered dark probabilities *conditional on survival* are .1625 and .3875. The lower bound becomes 1,977.99 launched shots on average. A sequential classical receiver achieves the linear scaling. Test each module's log likelihood until it crosses \(\log(M/.025)\) or \(-\log(1/.025)\). The likelihood-ratio bounds give at most .025 total false-positive probability and .025 miss probability at the broad site. The excess beyond a boundary is at most one observed log-likelihood step. Wald's identity gives at most 1,641 ideal expected shots under the 64-site null and at most 1,659 under any one broad location. These figures are costs for searching the array; the earlier 55-shot test concerns two linewidth hypotheses at one known site.

**Which-site marks and a corrective echo.** Set the known longitudinal coupling \(K=0\) and use the transverse-exchange revival \(2J\tau=\pi\). The gap evolution is \(D R\) up to a known scalar, where \(R=Z_1Z_2\) and \(D\) is a product of random \(X_1X_2,Y_1Y_2,R\) jumps. Appending \(C=AB\) coherently at the selected module converts the two histories into \(A(DR)A\) and \(B(DR)B\). These differ from the idle evolution by scalar signs. This removes the deterministic specimen record and requires two extra named local pulses, or a direct bond operation. A chronological pair of repeat visits to \(A\) or \(B\) gives the same histories if allowed.

For the independent-jump model with known \((a+b)\tau=0.4\), both signs have the same mean \(r=-e^{-0.8}\). The corrected oracle preserves cross-address blocks with factor \(r^2\), independent of \(a_j\). Within address \(j\) the route visibility is still \(g_j\). Hence the whole oracle is the mixture of identity with probability \(r^2\) and a classical address read followed by dephasing of visibility \((g_j-r^2)/(1-r^2)\) with probability \(1-r^2\). The latter factor is a valid visibility by the covariance bound for the two signs. Some address coherence survives while all parameter-dependent information is still classically sampleable.

## A collective disturbance can supply a heralded phase mark

For an unknown continuous rotation angle, an additional [phase test and inverse echo](analogue-bond-oracle.md) locate a broad class of strong responses without calibrating the angle of each module. Preparing a known bond parity also reduces the signal to two contacts in the binary example below.

Now change the physical correlation of the noise. Each module has a fixed susceptibility \(s_j\in\{0,1\}\) to a spatially common impulsive exchange disturbance. In a given exposure the binary event \(f\) is shared by *every* site, with known probability \(p\); a second common random sign is denoted by \(\xi\). Apart from known evolution, the unitary jump at module \(j\) is

\[
 D_j=R_j^{\,\xi} P_j^{\,f s_j}.
\]

This model describes a global, fluctuating pulse producing a Pauli rotation at resonant modules, with a common background \(ZZ\) flip. Its binary, calibrated response is an experimental assumption. One stochastic realization uses the parity of a Poisson train of rate \(\lambda\), for which \(p=(1-e^{-2\lambda\tau})/2\). The bond of a susceptible module has contrast \(1-2p\), giving a measurable decay width \(2\lambda\). The fixed-fractional-pulse version has the same binary law at the chosen setting. The same preparation of the unknown susceptibility pattern is used for every shot.

Use the corrective echo on the addressed module. Since \(R\) anticommutes with each contact, and \(P\) commutes with \(A\) but anticommutes with \(B\), the joint action on address \(j\) and route bit \(b\) is exactly

\[
 |j,b\rangle\ \longmapsto\ -(-1)^\xi(-1)^{b f s_j}|j,b\rangle.
\]

The specimen and reservoir experience the same evolution on every address, up to the displayed phases. The first factor is global. A calibrated reference with \(s_{\rm ref}=1\) measures \(f\) with the two-contact order bit during the *same exposure*. A failed illumination applies identity to unknown data; the successful one implements the controlled phase \((-1)^{b s_j}\). No unknown location is disclosed. With perfect heralds, the expected cost is \(1/p\) global shots per usable mark. An unobserved \(f\) gives the familiar faulty search oracle that sometimes applies identity. Regev and Schiff proved a linear search lower bound for that black-box error model at constant fault probability. Shen and Choi study different, specified input-register noise models under which weak queries and error correction can distill an oracle. The physical origin and availability of an error flag determine which comparison applies. [Faulty search oracle](https://arxiv.org/abs/1202.1027) · [Shen and Choi, *Oracle Distillation*](https://arxiv.org/abs/2609.31596)

**Finite search on the collective field.** Promise exactly one susceptible site among 64, take \(p=1/4\), and initialize the uniform address. Six successful phase marks interleaved with the ordinary Grover reflection give \( \sin^2[13\arcsin(1/8)]=0.996586\) success. Six marks take 24 global shots on average; with a 40-shot deadline, success is 95.3459% even when a timeout scores zero.

For noisy heralds, use three known references independently misread with probability 1% each *conditional on the shared event*. Take their majority. Local data errors in the table are additional independent phase flips on every individual address with probability \(\epsilon\) per attempted illumination. Quantum memory, beam delivery, reference timing, echo pulses and Grover reflections are otherwise ideal.

| Maximum global shots | Reference scheme | Independent address phase flip \(\epsilon\) | Probability of locating the marked module |
|---:|---|---:|---:|
| 40 | One perfect reference | 0 | 95.3459% |
| 42 | Three references with 1% readout errors | 0 | 96.2637% |
| 42 | Same three references | 0.01% | 95.6712% |
| 50 | Same three references | 0.05% | 95.5429% |

The calculation propagates the true phase on every shot, including an unreported pulse, and performs the Grover reflection only on a reported pulse. It stops at the sixth reported pulse. In the one-mark permutation-symmetric density matrix an independent local flip multiplies each distinct-address coherence by \((1-2\epsilon)^2\). The [verifier](check_addressed_bond_linewidth.py) evaluates the resulting finite recursion with rational arithmetic and checks the physical phase identities using explicit two-spin matrices.

For the same collective illumination, grant a classical receiver the value of \(f\) for free and the exact susceptibility of its chosen site whenever \(f=1\). With a uniform marked location and \(k\) informative pulses it can succeed on at most \(\min(1,(k+1)/64)\) of the locations. Failed pulses carry no susceptibility information. Over \(N\) attempts its average success is at most \((Np+1)/64\). Thus 95% worst-case location requires **at least 240 global shots** for any receiver addressing at most one classical location per illumination. Parallel detectors at all 64 sites are another physical resource.

The comparison counts global illuminations with one coherently addressable signal path. Each signal query uses four local pulses on its occupied branch, and each reference uses two more. Three references therefore raise the total to ten occupied contact applications per illumination. The model also provides coherent addressing across 64 modules, stable phases, protected memory across failed shots and an independent supply of common pulses. Multiple interrogations of the same passive snapshot would change the budget. The launch separation establishes the value of coherent addressing plus a shared reference. A site that admits repeated fixed-polarization local echoes implements the corrected signal operations in chronological order. This remains a sensing and oracle construction with an explicit equal-illumination benchmark; its gain is not specific to reversing contact order.
