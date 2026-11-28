# Can timing a nonlinear oscillator pulse reveal a weak force?

A known parity, Kerr or lens pulse can turn a weak force into a fringe on a control qubit. Two chronological measurements can reproduce that fringe under conditions spelled out below. A hot oscillator with ordinary photon loss gives a sharper distinction. With ten initial quanta on average, 90% transmission and a random force that adds 0.01 quanta, **a registered increase in photon number detects 2.566% of signals with zero ideal false alarms**. The timing experiment with a parity pulse clicks on 33.33% of null trials and 35.38% of signal trials.

## What an early or late pulse measures

The two candidate times surround one force interval. In the interaction picture let its joint oscillator–environment evolution be \(V\), and let \(U\) be the known oscillator pulse. The early history is \(VU\), the late history \(UV\). Initialize the order qubit independently of the target. With the oscillator and environment discarded, its populations stay fixed and its upper off-diagonal element is multiplied by

\[
C=\operatorname{Tr}\!\left[U^\dagger\mathcal E(U\rho)\right],
\]

where \(\mathcal E\) is the channel for the shared interval and the initial oscillator and environment are independent. The switched dark probability from a balanced input is \((1-\operatorname{Re}C)/2\). A continuous classical force is allowed. For a linearly driven harmonic oscillator its interaction-picture propagator is a displacement determined by the time integral of the force against the oscillator phase, times a common scalar phase. Correlated increments should be averaged over their joint distribution. The example below uses independent oscillator packets.

If known controlled pulses are available at both times, apply \(U\) controlled on label zero at the first time and on label one at the second. The resulting fixed-clock circuit is exactly \(|0\rangle\langle0|\otimes VU+|1\rangle\langle1|\otimes UV\). This full-state identity applies trajectory by trajectory, even with private environmental memory. It costs one force interval, two time-addressed control windows and one occupied pulse per history. A sealed device offering a single untriggerable use supplies a different interface.

## Number and parity pulses on a hot oscillator

Suppose \(U=e^{if(N)}\) and \(\rho=\sum_k p_k |k\rangle\langle k|\). A chronological receiver registers \(k\) at the start and \(m\) at the end, by quantum nondemolition number measurement at the start. The probability is \(p(k,m)=p_k\langle m|\mathcal E(|k\rangle\langle k|)|m\rangle\). Expanding the trace gives

\[
C=\sum_{k,m} p(k,m)e^{i[f(k)-f(m)]}.
\]

Applying the sampled phase to a qubit reproduces the entire reduced order channel, including its action on a qubit entangled with a spectator. One record serves any postprocessed choice of \(f\), including parity and Kerr phases. The channel \(\mathcal E\) can produce number coherences. The equality then concerns the reduced qubit and measurements diagonal in the terminal number. If every \(\mathcal E(|k\rangle\langle k|)\) is itself diagonal in number, keeping the final state \(|m\rangle\) also reproduces the **joint** oscillator and control output. This follows by expanding all four control blocks in the same terminal number basis. A phase-covariant single-mode attenuator with circular random drive satisfies this condition. For parity and an arbitrary initial state, the real fringe still equals the two registered parity signs' product mean because both are one half the expectation of the anticommutator of the initial and evolved parity operators. The two-energy-measurement characteristic function and its forced-oscillator specialization have established derivations. [Talkner, Lutz and Hänggi](https://doi.org/10.1103/PhysRevE.75.050102) · [Talkner, Burada and Hänggi](https://doi.org/10.1103/PhysRevE.78.011115)

Let \(n\) be the initial thermal mean, \(\eta\) the power transmissivity, and \(n_B\) the bath occupation. The interval comprises thermal attenuation and an independent circular Gaussian displacement with output variance \(s=\mathbb E|\beta|^2\). Define \(\nu=(1-\eta)n_B+s\), \(A=(1+n)\nu\), \(B=n(1-\eta+\nu)\) and \(a=1+A+B\). The exact number-increment law is characterized by

\[
\mathbb E z^{m-k}=\frac{1}{a-Az-Bz^{-1}},\qquad |z|=1.
\]

To derive it, weight the thermal input by \(u^k\) for \(0<u<1\). This gives a thermal state of mean \(nu/(1+n-nu)\) with trace \(1/(1+n-nu)\). The channel takes any thermal mean \(h\) to \(\eta h+\nu\). The joint generating function is consequently \(\{(1+n-nu)[1+\nu(1-v)]+\eta n u(1-v)\}^{-1}\) for endpoint weights \(u^k v^m\). Continuity from the unit disks sets \(u=z^{-1},v=z\).

Set \(H=\sqrt{a^2-4AB}\) and \(r_+=2A/(a+H)\). Expanding the two geometric factors gives \(\Pr(m=k)=1/H\), \(\Pr(m-k=j)=r_+^j/H\) for \(j>0\), and the corresponding negative tail with \(A\) replaced by \(B\). The probability of a parity change is \((A+B)/[1+2(A+B)]\). With a cold bath and no force, \(A=0\). The event \(m>k\) therefore has zero false alarms; its hit rate is \(r_+/[H(1-r_+)]\). With a coupled positive-temperature bath and \(n>0\), every integer increment has positive null probability. Finite counting range, missed or spurious photons, and readout backaction change these ideal probabilities. Repeated parity readout and finite-range number readout have both been demonstrated on stored microwave modes. [Sun et al.](https://doi.org/10.1038/nature13436) · [Curtis et al.](https://doi.org/10.1103/PhysRevA.103.023705)

At \(n=10,\eta=0.9,n_B=0,s=0.01\), \(A=0.11,B=1.10\). These give the 2.566% increase flag quoted above. At unit transmission the same force produces a 14.789% parity change and a 16.085% change of any number. With independent packets, detecting at least one such event with probability 95% takes 19 and 18 packets respectively, with zero ideal false alarms. The closed formula also appears in the notebook's two-force comparison. [Hot-oscillator parity](../dark-matter/hot-parity.md)

## A lens on one oscillator quadrature

Take \([Q,P]=i\), \(D_x=e^{-ixP}\), and \(U=e^{if(Q)}\). Align the early and late lenses to the same interaction-picture quadrature. A general displacement may also kick momentum. Only its position translation \(x\) enters the relative unitary because \(D_x^\dagger QD_x=Q+x\). Therefore

\[
C(x)=\mathbb E_{q\sim\rho_Q}\,e^{i[f(q)-f(q+x)]}.
\]

This holds for any initial oscillator state. The two pulled-back quadratures commute, so a pair of ideal, chronological nondemolition position readings gives \((q,q+x)\) and exactly simulates the reduced control. For a finite-resolution Gaussian QND instrument diagonal in \(Q\) the recorded difference becomes \(x+e_2-e_1\), with independent imprecision of variance \(\delta^2\) per reading and total added variance \(2\delta^2\). These are different instruments at finite resolution. Free evolution that rotates the measured quadrature between times can couple the initial readout backaction into the second reading. Oscillator phase alignment, meter resolution and probe power belong in the comparison. Single-quadrature backaction-evading mechanical readout has experimental precedent. [Hertzberg et al.](https://www.nature.com/articles/nphys1479)

For \(f(q)=\kappa q^2/2\), thermal \(\operatorname{Var}Q=v=n+1/2\), and independent \(x\sim N(0,V_x)\), Gaussian averaging gives

\[
C=[1+V_x(\kappa^2v+i\kappa)]^{-1/2}.
\]

At \(n=4,\kappa=0.75,V_x=0.04\) the dark probability is 2.3672%, with zero ideal background for a closed oscillator and zero force. The null joint state is \(|+\rangle\langle+|\otimes U\rho U^\dagger\). At positive temperature the oscillator factor has full support, so every joint zero-false-alarm effect is supported on the dark control subspace. Measuring that subspace is optimal for this criterion and fixed thermal initialization. An ideal two-time position record is at least as informative. This bound covers the initialized control and target, and presumes no accessible external purification of the thermal state.

## Full force statistics from one ordinary pure probe

There is a stronger comparison when arbitrary fixed state preparation and measurement are available. For a single unknown scalar translation \(D_x\), strip the known final branch gates from the joint output. With histories \(j\) of weights \(w_j\), the state becomes \(\sum_j\sqrt{w_j}|j\rangle D_x|\psi_j\rangle\), where the normalized \(\psi_j\) include the known gates preceding the force. Prepare one oscillator with momentum amplitude

\[
\phi(p)=\sqrt{\sum_j w_j |\psi_j(p)|^2}.
\]

For every \(x,y\) the overlap between the two possible ordinary outputs is \(\int dp\,e^{-i(y-x)p}|\phi(p)|^2\). This is exactly the switched joint-output overlap. Linear extension maps \(D_x\phi\) isometrically to the switched output for each \(x\), because all norms of finite superpositions agree. Pulling any joint switched measurement back through this fixed isometry gives the ordinary measurement for **every** classical force distribution. An accessible reference can be included by treating each \(\psi_j(p)\) as a vector and using its norm. Multiple commuting translation directions give the same conclusion with joint momentum density. [Pure-state transformation criterion](https://arxiv.org/abs/quant-ph/0307227)

The ordinary state matches the average incident \(\langle P^2\rangle\). Cauchy–Schwarz applied to the derivative of the vector norm gives \(\int |\phi'|^2\le\sum_j w_j\int|\psi_j'|^2\), so its incident \(\langle Q^2\rangle\) and mean oscillator energy can only decrease. The construction can demand non-Gaussian preparation, a general output measurement, and a pure input. It proves equality of achievable switched statistics for this fixed-probe, commuting-force experiment. It leaves hardware-restricted thermal preparation and forces with unknown displacements in both noncommuting quadratures as separate cases. [Numerical checks](check_force_number_and_lens.py)
