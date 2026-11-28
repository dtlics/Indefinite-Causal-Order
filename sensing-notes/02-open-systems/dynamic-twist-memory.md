# Do two orientational defects switch together?

Two sites can have identical equilibrium angle distributions and identical local switching rates while differing in whether they reorient together. In the model below, **four independent packets distinguish common Poisson flips from independent Poisson flips with 92.37% success**. Even complete knowledge of the four endpoint orientations cannot improve that decision. A single carrier constrained to one fixed site order has exactly 50% success under the specified random propagation phases. A conventional pair of coherently timed, site-local probes reproduces the crossed-path readout with the same two occupied sample contacts.

## What the packet measures

At sites \(A,B\) and times \(t=0,1\), an equatorial director of angle \(\phi_{st}\) induces a spin-\(j\) inversion. Take integer \(j\ge1\), \(n=2j\). Up to a known constant the pulse acts as \(R_\phi|m\rangle=e^{2im\phi}|-m\rangle\). Give every occupied passage an additional scalar \(e^{i\chi_{st}}\), for example an optical propagation phase. Prepare \(|j\rangle\), superpose the histories \(A_0B_1\) and \(B_0A_1\), erase the path record, and read the order control. Two inversions return both branches to \(|j\rangle\). With \(\delta_t=\phi_{At}-\phi_{Bt}\), the complex fringe is

\[
 \mathbb E\exp i\!\left[n(\delta_0+\delta_1)+\chi_{A0}+\chi_{B1}-\chi_{B0}-\chi_{A1}\right].
\]

Thus each common angle cancels within its time slice. Any scalar of the form \(\chi_{st}=\alpha_s+\beta_t\) also cancels realization by realization. A scalar with a remaining site-by-time interaction enters the measured phase directly. Both candidate sites must be available in each window, giving **four available spacetime contacts and two occupied contacts per path**. With changing directors this measures a four-event property of a trajectory. Treating the operation as a switch of two fixed captured channels would require holding the local settings across both paths. [Time-delocalized operations](https://quantum-journal.org/papers/q-2019-12-02-206/) · [Static spin transducer](../supporting/response/fourfold-orientation.md)

For continuous angles the displayed observable involves the **sum** of the two relative angles. A common known equatorial inversion between the two windows instead gives their **difference**, the usual harmonic of orientational persistence, with both arms ending at the same spin level. The two harmonics agree on the binary orientations below.

## Identical local kinetics and different joint kinetics

Let \(S_{st}=\pm1\) be the local orientation sign and set \(\phi_{st}=\Phi_t+\pi(1-S_{st})/(2n)\). For \(j=1\) the two orientations differ by \(90^\circ\). The common frame \((\Phi_0,\Phi_1)\) has any class-independent joint law and is independent of the signs. The real fringe becomes the product of the four signs for each specimen. Define \(F_s=S_{s0}S_{s1}\). An ideal control readout returns \(F_AF_B\) exactly.

Start each specimen with independent fair site signs. For a one-packet decision, draw a fair sign \(F\). In the first ensemble set \(F_A=F_B=F\). In the second set \(F_A=F,\ F_B=-F\). The first has both flips or neither, and the second has exactly one. **Every proper subset of the four sign snapshots has the same law**, yet the ideal crossed paths distinguish the two with certainty.

For a continuous rate model, a common Poisson process of rate \(\kappa\) flips both signs together. Each site also has its own independent process of rate \(\mu-\kappa\), with \(0\le\kappa\le\mu\). At lag \(\tau\) each site has the same autocorrelation \(m=e^{-2\mu\tau}\) for every \(\kappa\). Any triple of sign snapshots contains at most one complete local pair. A singleton at the other site is uniform even conditional on the two increments, because its initial sign was fair and independent. Thus **every proper marginal of the four actual angles is independent of \(\kappa\)**, including equal-time pairs. This holds even for a slowly drifting common frame. By Poisson parity,

\[
 C=\mathbb E[F_AF_B]=e^{-4(\mu-\kappa)\tau},\qquad
 \Pr(X=-1)=(1-C)/2.
\]

At known \(\mu\), the Fisher information about \(\kappa\) in one ideal packet is \(16\tau^2/[e^{8(\mu-\kappa)\tau}-1]\) in the interior. With unknown \(\mu\), this readout identifies the private flip rate \(\mu-\kappa\). An independently calibrated measurement of single-site kinetics relative to the common frame supplies \(\mu\). Independent rms angle errors \(\sigma\) at the four contacts, if Gaussian, multiply \(C\) by \(e^{-8j^2\sigma^2}\).

**Finite decision.** Compare fully shared flips (\(\kappa=\mu\)) with independent flips (\(\kappa=0\)) at \(\mu\tau=(\ln2)/2\). The two odd-parity probabilities are \(0\) and \(3/8\). For \(N\) independent specimens and equal priors, report independence if any odd parity appears. Success is \(1-\tfrac12(5/8)^N\). This is optimal even for access to the underlying endpoint signs. Under shared flips an even pair of increments \((f,f)\) has probability \(p_f=(1+fm)/2\), versus \(p_f^2\) under independence. Every even record favors shared flips, while any odd record certifies independence. Four specimens therefore give 92.3706% with eight occupied contacts. Continuous observation between the endpoints supplies additional data.

## The single-carrier fixed-order lower bound

Give the ordinary receiver arbitrary protected ancillas, spin control, coherent bypasses, time delays, and measurements. Each single-carrier history must obey a fixed site order, either \(A\) before \(B\) or the reverse. Classical mixtures of these orders are allowed. Model unreferenced site delays and clock phases by independent uniform \(\alpha_A,\alpha_B,\beta_0,\beta_1\), fresh on each specimen and inaccessible through other channels. A forward visit contributes its scalar once, including when the spin is in an insensitive level. An inverse device or an independent pilot measuring the same phases would change this access.

Expand a measurement probability in pairs of carrier histories by inserting spatial and temporal projectors at each sample interaction. This expansion permits coherently controlled interaction times. Each history has a \(2\times2\) table of occupied contacts, with rows \(A,B\) and columns early, late. Averaging the scalar phases leaves only bra and ket histories with the **same row sums and column sums**. Two distinct integer tables with those margins differ by a nonzero multiple of

\[
 \begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
\]

For two contacts the only such pair whose union covers all four settings is \(A_0B_1\) versus \(B_0A_1\). It contains both site orders. If the tables agree and the order is fixed, their union omits an event. Every surviving coefficient therefore averages against a proper marginal of the sign snapshots, which agrees under both hypotheses. This is equality of the entire accessible output, including postselection flags and quantum memory. Independent packets remain indistinguishable under adaptive reuse of the receiver.

The same proof allows any number of **forward site-monotone** contacts within the two windows. If two compatible tables differ, one must have positive counts at both \(B_0\) and \(A_1\), violating a fixed \(A\)-before-\(B\) order. For \(B\)-before-\(A\) the opposite diagonal gives the contradiction. For a tighter physical timing contract of at most one contact per window and one per named site on each path, the two-contact lower bound even holds with calibrated scalar phases. Only \(A_0B_1\) can be a complete fixed-\(AB\) history, so two allowed histories never cover all four events.

**Exact result for partially referenced phases.** Let the scalar offsets have any joint law independent of the angles and signs. Measure the two visibilities

\[
 v_s=\left|\mathbb E e^{2i(\alpha_A-\alpha_B)}\right|,\qquad
 v_t=\left|\mathbb E e^{2i(\beta_0-\beta_1)}\right|.
\]

With at most two occupied contacts per path, the optimal fixed-site-order single-carrier success on the perfect sign twins is **\([1+\max(v_s,v_t)]/2\)** if both conventional arrangements in the first two rows below are available. For example, \(v_s=0.25,\ v_t=0.40\) gives 70% against the crossed measurement's 100%. The conventional optimum quadratures require calibration of the respective phase means. Without those particular arrangements the expression remains an upper bound.

To prove it, fix the director realization and attach an independent, fictitious test phase \(\theta_{st}\) to each of the four contacts. Group the purified output amplitudes by their occupation tables \(k\), obtaining \(X(\theta)=\sum_k e^{ik\cdot\theta}X_k\). The physical protocol is normalized for every test phase. Parseval's identity therefore gives \(\sum_k\|X_k\|^2=1\), even if paths recombine many times and the vectors \(X_k\) are nonorthogonal. This argument includes all measurement outcomes coherently. Put \(w_k=\mathbb E\|X_k\|^2\), identical under the two twins by the proper marginals.

Only complementary two-event histories can distinguish the twins. In fixed order their possible pairs are \(A_0A_1/B_0B_1\) and \(A_0B_0/A_1B_1\) (reverse within-window site labels for fixed order \(BA\)). They are disjoint pairs of occupation tables. Their cross terms are attenuated by \(v_s\) and \(v_t\). By the triangle inequality and Cauchy–Schwarz a given pair \(k,l\) contributes at most \(2v\sqrt{w_k w_l}\) to trace distance between the two output states. Summing and using \(2\sqrt{w_k w_l}\le w_k+w_l\) proves the claim. The first two rows below attain the corresponding values on every same-frame angular realization. For two Poisson hypotheses with fringes \(C_0,C_1\), the difference of their sign distributions is exactly \((C_0-C_1)/2\) times the difference for the two perfect twins: its only nonzero binary Fourier coefficient is the four-sign parity. Hence the optimum one-packet trace distance is \(|C_0-C_1|\max(v_s,v_t)/2\) under the same access.

## Which conventional controls recover the signal?

| Ordinary arrangement | Access and consequence |
|---|---|
| Two stationary interferometer arms | One carrier takes \(A_0A_1\) or \(B_0B_1\). A common known middle inversion reproduces \(n(\delta_0+\delta_1)\) on every angular realization. Both visits occur at one site on each arm. Its additional scalar is \(2(\alpha_A-\alpha_B)\), so this receiver needs a relative site-phase reference. |
| An early or late \(A\)-then-\(B\) doublet | Both arms traverse the sites in the same order. Send \(+j\) on the early arm and \(-j\) on the late arm, then erase the spin tag. If each doublet fits inside its frozen window, the relative phase is exactly the required sum. Its additional scalar is \(2(\beta_0-\beta_1)\), so it needs a clock-phase reference. A finite transit \(d\) and an angular speed bounded by \(L\) at \(B\) give a phase discrepancy at most \(4jLd\) for the two doublets. |
| Two site-local probes | Oppositely timed probes contact one site and one time on each branch. Entanglement and coherent time-bin erasure reproduce the crossed channel, even with arbitrary site-by-time scalar phases. This uses two probes with two occupied contacts in total. [Full comparator, separable probes and losses](../supporting/response/twist-time-bins.md) |
| Direct images of both sites at both times | The registered angular images give the four-angle harmonic with ordinary data processing. At ideal angular resolution they attain the endpoint decision above. Video microscopy has already measured related rotational four-point heterogeneity in colloidal ellipsoids. The published overlap statistic differs from this signed harmonic. [Zheng et al.](https://doi.org/10.1038/ncomms4829) |

The spin–director transfer, coherent two-time sampling and usable scalar-phase correlations require experimental characterization in a candidate material. In particular, a crossed interferometer that records the occupied site or time in its environment can lose the signal. A time-resolved camera with adequate angular precision is an especially direct comparator for optically resolved particles. [Reproduce the endpoint laws, decision, phase cancellation and history bounds](check_dynamic_twist.py)
