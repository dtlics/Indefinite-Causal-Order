# Local time-bin probes and a switched SWAP read a dimer linewidth

A mobile probe and two stationary probes can each distinguish fluctuations of a dimer’s charging energy from fluctuations of its common chemical potential with **one SWAP at each site**. The two noise models have identical population transport and identical single-quantum linewidths. They differ in the decay of the coherence between an empty dimer and a doubly occupied dimer. Both receivers exploit coherent early and late contact times. The stationary probes stay at their own sites, exchange no quantum data during the dwell, and can use local measurements at the end. A receiver restricted to classically assigned addresses and contact times needs access to both sites before and after the dwell. Four local SWAPs suffice under that restriction.

At the operating point below, either receiver with anticorrelated contact times needs 13 independently prepared dimers for 95% success. With 90% interference visibility and 80% readout efficiency, 34 dimers suffice for the two stationary probes and 40 for the mobile probe. Even independent local clocks recover the signal. Two-quantum spectroscopy already measures biexciton binding energies and dephasing in solids, and joint Bell-state readout resolves noise correlations in spin devices. The contact comparison here concerns proposed qubit receivers. [Two-quantum spectroscopy of GaAs quantum wells](https://doi.org/10.1126/science.1170274) · [Bell-state noise spectroscopy in silicon](https://doi.org/10.1103/PhysRevB.101.235133)

## A sample with the same one-quantum response under either hypothesis

The left and right sites each hold zero or one excitation. Write $n=n_L+n_R$, $P_{ij}=|ij\rangle\langle ij|$, and $D[A]\rho=A\rho A^\dagger-\{A^\dagger A,\rho\}/2$. In one dwell of duration $t$, the two candidate Lindblad generators are

$$
\mathcal L_h\rho=-i[H/\hbar,\rho]+\gamma\{D[|01\rangle\langle10|]+D[|10\rangle\langle01|]\}\rho+2\lambda D[A_h]\rho,
$$

$$
H/\hbar=J(|10\rangle\langle01|+|01\rangle\langle10|)+U P_{11},\qquad A_0=(n-1)^2=P_{00}+P_{11},\qquad A_1=1-n=P_{00}-P_{11}.
$$

The term proportional to $J$ transports excitation coherently. The two jumps at rate $\gamma$ exchange excitation incoherently. The last term models white fluctuations of the charging curvature or common site energy. Both generators preserve the stationary input $(P_{01}+P_{10})/2$. The receiver gets a fresh specimen with this diagonal state for each dwell. The environment that generates the gap dynamics is inaccessible and common to the two paths of a given specimen.

For a diagonal $A$, $2\lambda D[A]$ damps $|i\rangle\langle j|$ at rate $\lambda(A_i-A_j)^2$. The two candidate rates agree on every matrix unit except $|11\rangle\langle00|$ and its adjoint. These two matrices span separate one-dimensional subspaces of excitation-number difference $+2$ and $-2$. Hopping and exchange leave this pair of subspaces invariant. The double-quantum free-induction signal in the frame of the bare site frequencies is therefore

$$
C_h(t)=e^{-iUt-\Gamma_h t},\qquad \Gamma_0=0,\quad\Gamma_1=4\lambda .
$$

$\Gamma_h$ is the added angular-frequency half-width of the exponential coherence. A shared background decay can be calibrated separately. The zero-linewidth setting below assumes that common contribution is negligible over the dwell.

An unknown continuous linewidth follows by including both noises with dephasing generator $2\lambda[(1-s)D[A_0]+sD[A_1]]$, $0\le s\le1$. The single-quantum linewidth is the same throughout this family and the double-quantum width is $\Gamma=4\lambda s$. For the stationary sample and calibrated $Ut=0$, the ideal dark count below gives Fisher information $t^2e^{-2\Gamma t}/[(1-e^{-\Gamma t})(3+e^{-\Gamma t})]$ per dwell at an interior value of $s$, for estimating $\Gamma$.

## A protected reference and a dark outcome

Let the order bit $c=0$ visit left then right and $c=1$ visit right then left. Prepare the mobile probe $P$ and a protected reference $R$ jointly with that bit in $(|a\rangle+|b\rangle)/\sqrt2$, with

$$
|a\rangle=|0\rangle_c|1\rangle_P|0\rangle_R,\qquad
|b\rangle=|1\rangle_c|0\rangle_P|1\rangle_R .
$$

Both components have one excitation in the probe and reference together. The preparation and the measurement of $(|a\rangle\pm|b\rangle)/\sqrt2$ can conserve that number. They require a stable relative phase of the routing and laboratory reference arms. Each branch swaps $P$ with its first site, waits for the same physical channel $e^{t\mathcal L_h}$, and swaps with the other site. The two branches share the dimer and its gap environment. An external record of which site was visited first reduces the interference.

For initial $|01\rangle$, the first contacts prepare $|11\rangle$ in the left-first branch and $|00\rangle$ in the right-first branch. After the second contacts both branches leave the dimer in $|10\rangle$. The detected coherence is $C_h(t)$ at unit amplitude. For initial $|10\rangle$, both branches enter the dwell with the same dimer in $|10\rangle$. The fraction $p_{\rm hop}=\Pr(01,t\mid10,0)$ contributes a common positive interference signal in the detected subspace. If $f$ denotes the initial fraction in $|01\rangle$, tracing out the dimer gives

$$
\langle a|\rho|a\rangle+\langle b|\rho|b\rangle=f+(1-f)p_{\rm hop},\qquad
2\langle a|\rho|b\rangle=f\,C_h(t)+(1-f)p_{\rm hop}.
$$

A phase scan of the final projection measures the complex coherence. At calibrated $Ut=0$ modulo $2\pi$, the projection onto $(|a\rangle-|b\rangle)/\sqrt2$ has probability $f(1-e^{-\Gamma_h t})/2$. The transport background cancels at any $J$ and $\gamma$. The stationary preparation gives $f=1/2$. Preparing a known oriented excitation gives $f=1$ and requires initializing that orientation immediately before the first contact.

## Two stationary probes with one interaction per site

Prepare the stationary left probe in $|1\rangle$ and the right probe in $|0\rangle$. At each site a clock chooses whether its single exchange occurs early ($E$) or late ($L$). First take the two clocks in $(|EL\rangle+|LE\rangle)/\sqrt2$, with the left clock written first. For an initial dimer $|01\rangle$, the two schedules write $|11\rangle$ and $|00\rangle$ during the dwell. Both leave the dimer in $|10\rangle$ and the probes in $|01\rangle$ at the end. For an initial $|10\rangle$, the $EL$ schedule fixes the outgoing left probe at 1 on the early exchange. The $LE$ schedule fixes the outgoing right probe at 0. Consequently, observing final probe occupations $01$ selects exactly the initial $|01\rangle$ component, with probability $f$. Conditional on that record, the clock coherence is $C_h(t)/2$ between $EL$ and $LE$.

Each laboratory can measure its own clock in the $X$ basis, then compare the signs by classical communication. Opposite signs in the selected population record have raw probability $f(1-\operatorname{Re} C_h)/2$. This equals the ideal mobile-probe result. With the same visibility $v$ on the opposite-time-bin coherence and independent whole-record efficiency $\eta$, it becomes $\eta f(1-v\operatorname{Re} C_h)/2$. The population record removes the hopping background even when the visibility is imperfect.

Independent local clocks also work. Prepare $|+\rangle_L|+\rangle_R$ in the early/late basis and compare the following two readouts.

- Bringing the clocks together after both contacts allows a projection onto $(|EL\rangle-|LE\rangle)/\sqrt2$. This automatically discards $EE$ and $LL$. With the same population record, the dark probability is half the anticorrelated value. At the ideal benchmark, 27 dimers suffice.
- For local readout throughout, randomly agree to measure both clocks in $X$ or both in $Y$, with equal probabilities. Use the product of the signs on the $01$ record and a fair coin otherwise. The mean signed outcome is $f\operatorname{Re} C_h/2$, since $(X\otimes X+Y\otimes Y)/2$ selects only the $EL,LE$ coherence. At the ideal benchmark the probabilities for a positive sign are $0.625$ and $0.516917$. Calling the protected line on at least 132 positives in 230 dimers gives errors of 4.85% and 4.78%. This version uses local clock coherence, shared classical randomness and calibrated local phase references.

Intrinsic noise or emitted light that reveals a contact time can suppress the clock interference. The two local SWAPs do not simulate arbitrary transport of an unknown mobile qubit. They suffice for this linewidth decision. The same timing observation applies to a variant with site-local $\pi$ rotations: anticorrelated local clocks implement the two sequences of site rotations on the same dimer without a transported data register.

## The ordinary receiver and the four-contact benchmark

Allow arbitrary local quantum operations and coupling to laboratory memory at either boundary of the dwell. The receiver can use classical feedback to choose a site and a boundary, revisit a site, and coherently activate or skip a contact to a specified site in its assigned window. Each such contact has a classically assigned address and timing. Between the two boundaries only the dimer and its environment evolve.

If just one site is accessible early, the other site still has equal ket and bra occupations because the input is diagonal. The entire joint state with memory has zero $|11\rangle\langle00|$ component. The two gap channels then have identical outputs, even with a joint late measurement. Conversely, arbitrary early preparation can yield a difference between the two gap outputs only of the form $|11\rangle\langle00|\otimes B+\mathrm{h.c.}$ for an operator $B$ on memory. Tracing either site removes this difference. A late sequence accessing only one site is consequently blind. These two arguments cover each branch of a classically adaptive protocol with at most three contacts per specimen. Independent repetitions and coherent memory across specimens preserve the equality. The best decision with equal priors succeeds with probability $1/2$.

Four contacts attain an ordinary measurement of $C_h(t)$. Prepare a lab Bell pair $(|00\rangle+|11\rangle)/\sqrt2$, swap its two modes into the two sites before the dwell, then swap them out after the dwell and read the joint parity in the Ramsey basis. A protected excitation reference permits a fixed-total-charge encoding here as well.

A second comparator keeps one interferometer arm at the left site and one at the right. The same two laboratory branches now execute $LL$ and $RR$. For initial $|01\rangle$, the dimer again carries $|11\rangle\langle00|$ during the dwell, then both histories restore $|01\rangle$. For initial $|10\rangle$, the histories give an identical logical-sector contribution with probability $1-p_{\rm hop}$. Replacing $p_{\rm hop}$ by $1-p_{\rm hop}$ in both displayed readout equations gives **exactly the same ideal dark-outcome probability** with two interactions per path. This construction needs coherent access to different spatial addresses and a second activation of the same site within a path. The switched paths each activate both sites once. Counting local interactions per path, counting couplers, and specifying which site can be reactivated lead to different hardware comparisons. Coherent routing in a laboratory clock suffices for either construction. Direct collective pulses, a pre-existing coherent specimen, access to emitted noise, or continued access over several dwells also change the available measurements.

An imperfect restriction on early access also admits a finite bound. If the trace norm of the early $|11\rangle\langle00|$ block, including any reference, is at most $\delta$, then even unlimited late access gives at most $\delta(1-e^{-4\lambda t})$ trace distance per fresh specimen. This follows by taking the trace norm of the two off-diagonal blocks. A hybrid argument sums this bound over adaptive uses when the preparation limit holds uniformly with memory. At $\lambda t=0.5$ and $\delta=0.01$, 95% success under both hypotheses needs at least 105 conventional specimens. This comparison requires an experimental bound on that residual coherence.

## Finite noisy readout

Choose $Jt=0.8$, $\gamma t=0.3$, $\lambda t=0.5$, $Ut=0$, and the stationary dimer. Starting from $|10\rangle$, the excitation reaches $|01\rangle$ with probability $0.5370770$. For these parameters the population imbalance is

$$
1-2p_{\rm hop}=e^{-3\gamma t/2}\left[\cos(\Omega t)-\frac{\gamma}{2\Omega}\sin(\Omega t)\right],\qquad \Omega=\sqrt{4J^2-\gamma^2/4}.
$$

With ideal readout the dark outcome has probabilities $0$ and $0.2161662$. One or more dark outcomes in 13 independent packets gives a false-alarm probability of zero and a miss probability of $0.0421611$. To model imperfect readout, multiply only the branch coherence by visibility $v=0.90$ and accept a final measurement independently with probability $\eta=0.80$. Count an erasure as no dark outcome. For the mobile probe the two raw dark probabilities become $0.0307415$ and $0.1863812$. Declaring common chemical-potential noise on four or more dark outcomes in 40 packets gives false-alarm probability **3.39%** and miss probability **4.44%**. For separate probes with anticorrelated local clocks the probabilities are $0.0200000$ and $0.1756396$. Three or more dark outcomes in 34 packets gives **3.02%** false alarms and **4.74%** misses. The verifier evolves all sixteen dimer matrix units and explicitly follows the mobile SWAPs and the four local time-bin histories. [Reproduce the gap channels, receivers and error probabilities](check_dissipative_swap_dimer.py)
