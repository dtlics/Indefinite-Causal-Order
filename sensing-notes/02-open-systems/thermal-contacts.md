# An exact ordered benchmark for qubit thermometry

Fresh thermal contacts with a known energy basis give a sharp negative result for the switch. For bath excited-state population $0<p<1/2$ and fixed damping probability $0<g<1$, the best ordinary receiver prepares a fresh ground-state probe for each contact and measures its energy. Its Fisher information for $p$ is exactly $N g/[p(1-gp)]$ in $N$ contacts. Even a general positive, normalized $N$-slot process tester cannot exceed this value. The bare two-contact switch falls strictly below it.

Mothe, Branciard and Abbott already showed how a parallel thermal-probe circuit overturns the apparent equilibrium advantage reported by Mukhopadhyay, Gupta and Pati. Here the comparison covers every finite contact strength, any fixed number of fresh contacts and physical trajectories on which both thermal populations and relaxation rates change. It concerns local precision. [Original proposal](https://arxiv.org/abs/1812.07508) and [Mothe et al., Sections III and Appendix A](https://doi.org/10.1103/PhysRevA.109.062435).

## Fixed-strength thermal contacts

Each contact is an independent generalized amplitude-damping channel. Its upward and downward transition probabilities are $gp$ and $g(1-p)$, and its surviving coherence is multiplied by $s=\sqrt{1-g}$ in the interaction picture. An energy-conserving exchange with a fresh thermal qubit realizes this map. Set $A=1-gp$, $B=1-g(1-p)$. A ground probe yields a Bernoulli observation with probability $gp$ and information $u=g/(pA)$. For a population-inverted bath, exchange the two energy labels. [Fujiwara's single-contact analysis of the damping parameter](https://doi.org/10.1103/PhysRevA.70.012317)

To see why the ground probe is optimal, use the two diagonal Kraus operators $\sqrt{1-p}\operatorname{diag}(1,s)$, $\sqrt p\operatorname{diag}(s,1)$ and the two jumps $\sqrt{g(1-p)}|0\rangle\langle1|$, $\sqrt{gp}|1\rangle\langle0|$. Differentiate in $p$, and allow the two diagonal Kraus labels to undergo an infinitesimal real rotation before differentiation. This preserves the physical channel. Choose the rotation so that the derivative of the ground probe's no-jump amplitude vector is parallel to that vector. Explicitly, subtract $s/[2\sqrt{p(1-p)}A]$ times a $90^\circ$ rotation of the vector from its derivative. Write $D_i$ for the resulting Kraus derivatives. Direct substitution gives

$$
\sum_i D_i^\dagger K_i=0,\qquad
4\sum_iD_i^\dagger D_i=\operatorname{diag}(u,u-d),\qquad
d=\frac{g(1-2p)(1-g)}{p(1-p)A^2}.
$$

The largest diagonal entry upper-bounds the information for any target and ancilla. For a bare switch, differentiate both ordered Kraus products. The vanishing first sum removes their cross terms, and the upper bound becomes $2u-gp d$ for either control branch. At $p=1/5,\ g=1/2$, two ordinary probes attain $50/9$, whereas the whole switch output, including its ancilla, has information at most $1175/216$. The latter number is a bound, not an estimate of the switch optimum.

## When the total relaxation rate depends on temperature

For a bosonic bath one often has upward and downward rates $a=\kappa\bar n$, $b=\kappa(\bar n+1)$. Both $p=a/(a+b)$ and $g=1-e^{-(a+b)\tau}$ now depend on temperature at contact duration $\tau$. The simple fixed-$g$ formula must be replaced by the best one-contact information $u_T$, including an ancilla when useful. Independent preparation still attains the exact $N u_T$ optimum for any fixed scalar temperature path. This also covers a real relaxation-rate parameter with fixed energy eigenstates. A temperature-dependent coherent phase or a persistent common bath can change the conclusion. [Sequential thermal-probe Fisher information](https://doi.org/10.1088/1367-2630/ad345c)

The reason is symmetry. Write $J$ for the unnormalized, full-rank Choi matrix of one contact and $\dot J$ for its local tangent. The standard channel-purification formula is

$$
u_T=\min_{Q+Q^\dagger=\dot J}
4\left\|\operatorname{Tr}_{\rm out}(QJ^{-1}Q^\dagger)\right\|_\infty.
$$

This convex objective admits a real optimizer invariant under energy-phase rotations whenever $J,\dot J$ have both symmetries: average an optimizer over the rotations and complex conjugation. Then $\operatorname{Tr}_{\rm out}Q$ is real diagonal and its Hermitian part vanishes by trace preservation, so it is zero. [Fujiwara and Imai's purification formula](https://doi.org/10.1088/1751-8113/41/25/255304)

For the finite-use consequence, let $T$ be the sum of a physical receiver's positive measurement effects on the $N$ Choi slots. It normalizes every tuple of independently variable trace-preserving channels. The receiver measures a state $\sqrt{T}J^{\otimes N}\sqrt{T}$. Differentiate its product purification with the gauge $Q$. Cross terms contain $Q$ in one slot and $Q^\dagger$ in another. Each is a complex linear combination of differences of trace-preserving channels because its output partial trace vanishes. Multilinearity of the normalization therefore kills every cross term. Fixing the other $N-1$ slots in a diagonal term leaves a normalized one-contact tester, so that term contributes at most $u_T$. Repeating an optimal one-contact experiment attains the sum. The same argument works slot by slot for prescribed unequal durations. This is also the zero-overlap case of the general channel bound. [Wei, Li and Pang, Eq. 9](https://arxiv.org/abs/2609.05355)

## What can a thermometry experiment identify?

Ground-probe energies alone identify $gp$. An unknown contact strength requires another measurement, for example excited-probe decays with probability $g(1-p)$. If absorption and emission records are available, both receivers should get them. For Markov rates $a,b>0$, continuous jump counting with mean ground occupancy $x$ gives information per unit exposure $\operatorname{diag}(xa,(1-x)b)$ for $(\log a,\log b)$. With unknown overall coupling, the optimal rate over controlled occupancies for the detailed-balance parameter $\log(b/a)$ is $ab/(\sqrt a+\sqrt b)^2$. Ordinary short contacts with ground fraction $\sqrt b/(\sqrt a+\sqrt b)$ and energy readout approach this number when preparation and readout time are negligible. Real dead time and the shortest physically realizable contact set the wall-clock benchmark. [Sekatski and Perarnau-Llobet on dynamical thermometry](https://quantum-journal.org/papers/q-2022-12-07-869/)

The accompanying [standard-library verifier](check_thermal_contacts.py) constructs rational Kraus derivatives, checks the one- and two-contact information bounds, and verifies the profiled jump-counting rate.
