# Measuring a bond linewidth with two fixed spin contacts

**Two stationary probes with independent coherent clocks measure the same finite bond-linewidth signal as a travelling quantum switch.** Each probe visits its own site once, in a superposition of an early and a late time. Multiplying their local readouts suffices. At 90% effective parity visibility and 80% usable-pair throughput, **55 independently prepared dimers** distinguish two finite linewidths with both error probabilities below 5%. Every experiment that assigns the two spatial contacts to the windows classically gives identical data for the two hypotheses, even with quantum memory and all-lag calibration. The resource exposed by this example is coherent access to alternative contact times. The fixed probes provide it without moving a quantum system between sites.

## The exchange model and its spectra

Two spin-½ sites have $P=X_1X_2, Q=Y_1Y_2, R=Z_1Z_2$. In angular-frequency units their XXZ Hamiltonian and Markov generator are

\[
H=J(P+Q)+KR,\qquad
\mathcal L(\rho)=-i[H,\rho]+\sum_{D=P,Q,R}\gamma_D(D\rho D-\rho),\qquad (\gamma_P,\gamma_Q,\gamma_R)=(a,a,b).
\]

This describes coherent exchange and dephasing from independent white fluctuations of the three exchange couplings. Since $D^2=I$, each dissipator also equals $-\gamma_D[D,[D,\rho]]/2$. The dynamics preserve a Gibbs state of $H$ at any temperature, and more generally any state diagonal in the common Bell eigenbasis of $P,Q,R$. Each independent run starts in the same such state under both hypotheses. The unknowns are exchange-noise rates, with the sum $a+b$ fixed. Experiments on double quantum dots have measured charge noise through detuning-dependent exchange oscillations. Anisotropic exchange dynamics have also been resolved in spin-dimer spectroscopy. The independently fluctuating tensor components and coherently routed local ports are specifications of this model. [Dial et al., exchange-noise spectroscopy](https://doi.org/10.1103/PhysRevLett.110.146804) · [Kolezhuk et al., anisotropic dimer spectra](https://doi.org/10.1103/PhysRevB.70.020403)

The two fixed contacts address $A=X_1$ and $B=Y_2$. For a Pauli operator $O$, its Heisenberg evolution is its coherent evolution under $H$ times $e^{-2t\sum_{D:\{O,D\}=0}\gamma_D}$. This follows because the three exchange products commute. At infinite temperature, the local autocorrelations and bond autocorrelation for $C=AB=X_1Y_2$ are

\[
R_A(t)=R_B(t)=e^{-2(a+b)|t|}\cos(2Jt)\cos(2Kt),\qquad
R_C(t)=e^{-4a|t|}\frac{1+\cos(4Jt)}2 .
\]

Both ordered cross-correlations between $A,B$ vanish. The bond spectrum has a central Lorentzian and two components at angular frequencies $\pm4J$, each of half-width $4a$. Each component of the local spectra has half-width $2(a+b)$. At finite temperature, line weights change. The response of each local observable still has precisely the same damping factor $e^{-2(a+b)t}$, and both local spectra still coincide **between the two hypotheses**. This bond observable is a product of the two accessible spin components. Its correlation requires more information than their two-point spectral matrix.

## What full chronological access to the two windows reveals

There are two shared laboratory times, $0,\tau$, with one instantaneous local encounter available at each. The bath evolves for $\tau$ on both routes. A visit to either port can implement any operation on a meter controlled by the named spin component. The receiver may keep quantum memory, choose signed pulse angles, perform spectral readout, entangle meters across specimens and coherently bypass a contact. Each history uses each named component at most once. For an ordinary $A$-before-$B$ decision, the allowed history words are the empty word, either single contact at either time and the full $AB$ word. A classical choice of $BA$ permits the opposite full word. The delay may be chosen anew on different attempts, including in response to earlier outcomes.

Because $A^2=B^2=I$, every local controlled operation expands in $I,A$ or $I,B$, with coefficients acting on meter and memory. The bath factor multiplying a pair of ket and bra histories is exactly

\[
\operatorname{Tr}\!\left[L\,e^{\tau\mathcal L}(E\rho E'^{\dagger})L'^{\dagger}\right],
\]

where $E,L$ are the early and late Pauli monomials, and a prime labels the other history. Conjugation by $P$ changes only the sign of $B$, and conjugation by $Q$ changes only the sign of $A$. Both symmetries preserve the state and dynamics. Every coefficient containing an odd count of either port vanishes. Two remaining copies of one port at the same time contribute one. At different times they give its ordinary ordered autocorrelation or its conjugate, with damping depending only on $a+b$. If both ports occur twice, both histories must have taken the identical full order. Trace preservation gives one. This exhausts the ordinary coefficients, so the two chronological processes agree at every classical lag. The conclusion composes over independent preparations. It also includes classical feedback after the early contact within a fixed pair of windows, by expanding each branch's meter operation in the same monomials.

Classically reusing a named port also leaves the ordinary receiver blind. In a fixed $AA$ or $BB$ sequence with coherent bypass, histories with one or three copies of that Pauli vanish. Two copies give either one or its autocorrelation, and four give one. This covers ordinary protocols that select any of $AA,AB,BA,BB$ classically, including a choice of the late site based on the early measurement record. A coherent selection between two different complete spatial histories has a different consequence below.

## The two routed orders

Set each pulse area to $\pi/2$, so a visit applies its named Pauli operator up to a common phase. The order control compares $A$ early, $B$ late with $B$ early, $A$ late on the same forward-evolving dimer. Its complex fringe is

\[
L_{\rm sw}=\operatorname{Tr}[C\,e^{\tau\mathcal L}(A\rho B)].
\]

At infinite temperature this is $R_C(\tau)$. At an exchange revival $2J\tau=\pi$, the coherent evolution returns $C$ to itself and the adjoint gap map sends $C\mapsto e^{-4a\tau}C$. Therefore **$L_{\rm sw}=e^{-4a\tau}$ for every initial state**. The ordinary indistinguishability proof uses the common Bell-diagonal preparation. For continuously unknown $a$, the ideal order bit has Fisher information $16\tau^2e^{-8a\tau}/(1-e^{-8a\tau})$. Estimating $a$ at one revival requires calibrated contrast. Multiple revivals separate an unknown constant contrast from an exponential decay.

For a finite decision take $J\tau=\pi/2, K\tau=\pi/7, (a+b)\tau=0.4$. The two bond linewidths are $4a_0\tau=\ln(4/3)$ and $4a_1\tau=\ln4$. The switched fringes are $3/4,1/4$. A single ideal dark/bright decision succeeds with probability **62.5%** at equal priors. At 90% contrast and 80% independently flagged throughput, the probabilities of a registered dark event per launch are **0.13 and 0.31**. Reporting the broader line after at least 12 such events in 55 launches gives **4.7600% false alarms and 4.8830% misses**. For a single launch, using the erasure as an uninformative outcome gives **59%** equal-prior success. Every ordinary two-window decision on independently prepared dimers stays at 50%.

Finite pulse duration can give the ordinary meter information during a contact. There is a sufficient short-pulse comparison. Take rectangular windows of length $w$ separated by a free gap $\tau$, and let the stated bath generator continue to act throughout both windows. For hypothesis $h$, write $D_h=(\lambda_{\max}(H)-\lambda_{\min}(H))/2+2a_h+b_h$. The generator has diamond norm at most $2D_h$. Integrating the difference from suppressing bath dynamics during a window changes any outcome probability by at most $wD_h$, even in the presence of arbitrary meter controls. Over both windows the equal-prior success of **each** receiver can move by at most $w(D_0+D_1)$. At the example above $(D_0+D_1)\tau=7.50168$. Thus $w/\tau<0.0059986$ already guarantees that the one-shot 59% receiver still exceeds the best chronological success with ideal readout. The 55-packet guarantee uses the instantaneous-window model.

## Separating thermal energy relaxation from pure dephasing

The same 55-packet comparison works when the parameter to be sensed is a **thermal relaxation rate**. Add a common-temperature reservoir with generator $\delta_h[\rho_\beta\operatorname{Tr}(\cdot)-\mathrm{id}]$ to the coherent exchange and dephasing dynamics above. It resets the dimer to its Gibbs state at Poisson times of rate $\delta_h$. A physical realization swaps the specimen state with a fresh Gibbs dimer at each such event. Equivalently, in the energy eigenbasis its jumps $\sqrt{\delta_h p_i}\,|i\rangle\langle j|$ repopulate level $i$ with Gibbs weight $p_i$. For $\rho_\beta\ne I/4$ the channel is nonunital. It exchanges energy with its reservoir when the specimen is displaced from equilibrium.

The reset map commutes with the original evolution, which preserves $\rho_\beta$ and trace. In the adjoint representation it contributes $e^{-\delta_h t}$ to each of $A,B,C$, whose Gibbs means vanish by the two spin symmetries. Thus the single-site width is $\delta_h+2(a+b_h)$ and the bond revival decays as $\exp[-(\delta_h+4a)\tau]$. Keep $a$ known, let the longitudinal dephasing $b_h$ compensate the change in $\delta_h$, and start each run in the common Gibbs state. Every classically assigned route remains blind by the same history expansion, including repeated visits to either transverse site. With $a\tau=0.02$, choose

\[
\delta_0\tau=\ln(4/3)-0.08,\qquad
\delta_1\tau=\ln 4-0.08,\qquad
b_h\tau=\frac{1.5-\delta_h\tau}{2}-0.02.
\]

All rates are positive. Both single-site linewidths equal $1.5/\tau$, and the two revival fringes remain $3/4,1/4$. The same finite decision and coherent stationary-arm alternative apply. The short-pulse constants above were calculated for the original generator. Resolving a population or reservoir excitation directly also changes this comparison.

## Conventional alternatives and a common exchange fluctuation

### Local time-bin probes with one contact at each site

Place a stationary probe at each site. Each probe has a coherent clock with orthogonal states $E,L$ that select the early or late window for its full local Pauli pulse. Prepare the two clocks independently in $(|E\rangle+|L\rangle)/\sqrt2$, keep them coherent through the gap and read both in the $X$ basis. Let $\mathcal E$ denote the physical gap channel. There are four complete histories. The expectation of the product of the two local readouts is

\[
\frac12\operatorname{Re}(K_{EL,LE}+K_{EE,LL}),\qquad
K_{EL,LE}=\operatorname{Tr}[C\,\mathcal E(A\rho B)],\qquad
K_{EE,LL}=\operatorname{Tr}[C\,\mathcal E(C\rho)].
\]

The first pair of histories supplies the routed fringe. The second pair supplies a new interference term because both local Pauli pulses can occur at once. Its late and early products are $C$ since the site operators commute. At the revival $\mathcal E^\dagger(C)=kC$, with $k=e^{-4a\tau}$ (or $e^{-(4a+\delta_h)\tau}$ with thermal resets). Both terms then equal $k$ for **every initial state**, so the product of two ordinary local bits has the same complete binary likelihood as the switched readout. The finite numbers assume the same contrast and usable-pair probability for the measured parity. Independent local detector efficiencies multiply, and both local readout phases must select the real quadrature.

The fixed probes also recover the whole bond line shape away from the revival. Since $A\rho B=C B\rho B$, their real fringe equals $\operatorname{Re}\operatorname{Tr}[C\,\mathcal E(C\widetilde\rho)]$, where $\widetilde\rho=(\rho+B\rho B)/2$. Conjugation by $B$ reverses $R$, giving $\operatorname{Tr}(\widetilde\rho R)=0$ for every input. With $U=e^{-iH\tau}$, the Hermitian part of $U^\dagger C U C$ is $(I+R)/2+(I-R)\cos(4J\tau)/2$. Thus the two fixed probes measure $e^{-4a\tau}\cos^2(2J\tau)$ independent of the specimen's initial state. Thermal resets add $e^{-\delta_h\tau}$ as a multiplicative factor. At infinite temperature, the two history terms coincide for **any** gap channel since $A\rho B=C\rho$.

When the apparatus permits only one local interaction in each window, prepare the **anticorrelated** clocks $(|EL\rangle+|LE\rangle)/\sqrt2$. Only the two routed histories now occur. Their parity reproduces the real switched fringe at every lag, for every specimen state and gap channel, with each site used exactly once and no simultaneous visits. A local phase shift selects its imaginary part. The entire logical order state on this two-dimensional subspace can also be recovered on one clock by measuring the other in $X$, communicating its sign and applying a known local correction. This version consumes shared timing entanglement. The independent-clock version consumes the ability to contact both sites at the same instant on some histories. Both need local control over when the pulse acts, phase-preserving storage of the timing alternatives, and an environment that retains no extra record of which local clock activated a pulse.

### Other access to the same data

**A stationary two-arm interferometer also reproduces the entire linewidth bit.** If each site can be visited twice, keep one coherent arm at the first site for both windows and the other at the second site for both. The early pair inserts $A\rho B$ in the off-diagonal block in both experiments. The late pair closes it with $BA$ for the stationary arms and $AB$ for the traversing arms. The equality $BA=AB$ holds because the contacts act on different sites. The two binary fringes therefore agree for every initial state, every gap map and every lag. This uses a coherent choice between $AA$ and $BB$, with two local contacts on each physical path. For a sample that permits stationary coherent arms and port reuse, the measured bond linewidth gives no advantage specific to reversing the visit order. The separation from a receiver with classically assigned spatial paths persists even when that receiver can revisit either fixed axis.

A reconfigurable local port can measure $Z_1$ at the two endpoints. At the revival its product of projective outcomes has mean $e^{-4a\tau}$ for every initial state, exactly reproducing the ideal switched binary law. At infinite temperature the agreement holds at every lag. Alternatively measure the commuting pair $X_1,Y_2$ at both endpoints. Their product is $C$, and those four local encounters give its autocorrelation at infinite temperature, or the same linewidth bit at the revival for every initial state. A detector coupled directly to $C$ has the same option. Access to repeated passages on one persistent specimen, free axis changes, simultaneous use of both sites at either time, or interrogation of the dephasing reservoirs changes the comparison. Coherent routing must leave no record of the site sequence outside the control. The experiment measures an exchange-noise rate in a quantum dimer. By itself that result does not certify a quantum origin for the exchange fluctuations.

One can instead preserve excitation number in every realization. Give the entire transverse exchange $P+Q$ a common Brownian fluctuation of variance $d t$ over time $t$, and the longitudinal exchange $R$ an independent Brownian fluctuation of variance $b t$. The random exchange angles have means $Jt,Kt$. Each local port couples only Bell levels whose $P+Q$ and $R$ eigenvalues both differ in magnitude by two. Its damping is therefore $e^{-2(d+b)t}$. The same chronological proof applies to any two alternatives with common $d+b$. With $w_{\rho}=(1+\operatorname{Tr}\rho R)/2$, the real switched fringe becomes

\[
\operatorname{Re} L_{\rm sw}=1-w_{\rho}+w_{\rho} e^{-8d\tau}\cos(4J\tau).
\]

Here the inelastic bond sidebands have half-width $8d$. The elastic component survives. At infinite temperature $w_{\rho}=1/2$. A sample supported on a single parity of $R$ can give $w_{\rho}=0$, so its population matters in this variant. This gives a second physical mechanism for the same fixed-port identifiability difference, with a single fluctuating transverse exchange strength. Independent local time bins average the two parity weights, giving $[1+e^{-8d\tau}\cos(4J\tau)]/2$ for every initial state.

The checker builds the three quantum gap models, evaluates every allowed pair of ordinary histories in both directions, checks the routed probability and the local $Z_1$ alternative at three temperatures and four delays, evolves the complete two-clock interference measurement for independent and anticorrelated local probes, and evaluates the finite decision from binomial probabilities. [Run the NumPy checker](check_spin_dimer_linewidth.py)
