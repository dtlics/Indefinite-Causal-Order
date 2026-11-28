# Do two magnetic contacts sense the same nuclei?

**A two-contact quantum switch can detect a shared nucleus even when both specimens are quantum spin baths and their ordinary measurements have exactly the same distribution.** The task is to tell whether two local couplings see disjoint sets of nuclei or at least one common nucleus. At 90% order visibility, **11 independent pairs** give at most **1.53% false positives** and **3.28% misses**, for any nonzero number of common nuclei. The distinguishing resource is one coherent encounter with each fixed coupling. A conventional three-contact echo reproduces the signal with the same integrated pulse area. [Numerical and exact binomial checks](check_shared_spin_sources.py)

## What is hidden from two ordinary measurements?

An unresolved, unpolarized bath contains spin-\(1/2\) nuclei in the product state \(I/2^n\). Let \(S,T\) be two sets of \(K\) nuclei and \(m=|S\cap T|\). The contacts couple to fixed orthogonal spin components,

\[
F_A=\sum_{i\in S}a_i X_i,\qquad F_B=\sum_{j\in T}b_j Z_j .
\]

Only the assignment of sites to the two sets changes. Each port's marginal coupling strengths and multiplicities are fixed across hypotheses. Within a single visit an ordinary meter may perform any operation controlled by that port's spectral value. It may store that value, use ancillas, choose how to interrogate the next port, or measure both meters jointly. The bath remains inaccessible between visits except through the specified ports.

Write \(P_a,Q_b\) for the spectral projectors of \(F_A,F_B\). In the ordinary order \(A,B\), the bath trace of a ket–bra history is

\[
2^{-n}\operatorname{Tr}(Q_b P_a P_{a'} Q_{b'})
=\delta_{aa'}\delta_{bb'}\,2^{-n}\operatorname{Tr}(P_a Q_b).
\]

The full product \(X\) and \(Z\) bases have squared overlap \(2^{-n}\) for every pair of basis vectors. Coarse-graining their values therefore gives \(2^{-n}\operatorname{Tr}(P_aQ_b)=2^{-n}\operatorname{Tr}(P_a)\,2^{-n}\operatorname{Tr}(Q_b)\), including degenerate spectra. The reverse order gives the same independent spectral values. Consequently every ordinary two-contact output is independent of \(m\), even with exact spectral readout. Repeating on rethermalized specimens preserves the result. Both hypotheses can contain the same total number of nuclei.

## Existence, count, and identity

Apply bath rotations \(A=e^{-igF_A}\) and \(B=e^{-ihF_B}\) in opposite orders in the two branches of a balanced control. The real order fringe is

\[
L=2^{-n}\operatorname{Tr}(A^\dagger B^\dagger A B)
=\prod_{i\in S\cap T}\left[1-2\sin^2(ga_i)\sin^2(hb_i)\right].
\]

Only shared nuclei contribute. Each factor is the normalized trace of one spin's rotation commutator. With visibility \(v\) the dark probability is \((1-vL)/2\). For equal normalized couplings, write \(c=1-2\sin^2g\sin^2h\), giving \(L=c^m\). Cappellaro and colleagues derived this product of one-spin factors in 2009 for a conventional Hahn echo. If the two states of one electronic sensor already select the two nuclear Hamiltonians, flipping that sensor halfway through puts its two branches through opposite orders and reads the same fringe. The bounds here concern sensing overlap with **separate fixed-axis ports**. Full rotations give the established commuting-versus-anticommuting test. [Original electron-spin echo calculation, p. 3](https://web.mit.edu/pcappell/www/pubs/Cappellaro09.pdf) · [Optical demonstration of the commutation test](https://doi.org/10.1038/ncomms8913)

| Task | Pulse choice | Decision and performance |
|---|---|---|
| Is any nucleus shared? | \(g=\pi/4,\ h=\pi/2\), giving \(c=0\) | At full visibility the disjoint case stays bright. Every nonzero overlap gives a dark click with probability \(1/2\). Five pairs give 96.875% detection with zero false alarms. At \(v=0.9\), report overlap after at least three dark clicks in 11 pairs. |
| Is the number odd? | \(g=h=\pi/2\), giving \(c=-1\) | One ideal readout gives \(m\bmod2\) exactly. Even positive overlaps remain distinguishable using the existence setting above. |
| How many, for \(0\le m\le4\)? | \(g=h=\arcsin[(1.77/2)^{1/4}]\), giving \(c=-0.77\) | At \(v=0.9\), 160 pairs identify the exact number with at least **93.44% probability for every count**. The rule and its exact binomial probabilities are in the checker. |

There is an application to identifying **which** unresolved nucleus is shared. Suppose at most one is common, \(B\) makes a full flip at that site, and \(A\) has distinct calibrated hyperfine strengths. The fringe is then \(\cos(2ga_i)\) for the common site, or 1 when none is shared. Thus varying just the first pulse measures a coupling fingerprint. As a finite example, for candidate strengths \(a,2a,4a,8a\), try \(g=\pi/(2a),\pi/(4a),\pi/(8a),\pi/(16a)\) in sequence, stopping at the first dark result. Each ideal setting makes the next candidate dark and all stronger candidates bright. At most four pairs distinguish five possibilities. Distinct known strengths at \(A\) alone still give the ordinary receiver the same two marginal spectra under all five hypotheses.

## Pulse cost and imperfections

A local precision calculation for positive \(c\), treating \(m\) as a continuous parameter, gives \(F_m=v^2 c^{2m}(\log c)^2/(1-v^2c^{2m})\) per detected pair. For actual integer counts the finite decision probabilities above avoid this approximation. At equal maximum normalized rotation rate \(u\), one switch attempt takes at least \((g+h)/u\) plus routing, readout and bath-reset time. For fixed \(c\), equal areas minimize \(g+h\) on \([0,\pi/2]\) because \(\log\sin g\) is concave. The 160-pair example consumes \(423.97/u\) of driven time, plus the overhead of each pair. Heralded losses increase the number of attempted pairs.

The presence decision tolerates nonuniform pulse strengths. Allow each local area to drift independently by up to 10% around \(\pi/4,\pi/2\), and let the absolute cosine of the angle between axes be at most 0.05. The single-spin reduction then contains an extra factor \(1-r_i^2\) multiplying \(2\sin^2(ga_i)\sin^2(hb_i)\), where \(r_i\) is the local axis cosine. Every shared site's fringe factor has magnitude below 0.18. At 90% visibility, at least three dark clicks in 13 pairs gives under **2.46% false positives** and **4.40% misses** for any \(m\ge1\). Exact counting still depends on the coupling calibration. In the weak-drive regime the fringe measures the weighted overlap \(\sum_{i\in S\cap T}a_i^2b_i^2\) to leading order.

Tilting the axes also gives the ordinary receiver information. With exactly one common nucleus, \(K=8\), equal couplings and axis cosine 0.05, an exact bound requires at least **104,608 ordinary pairs** to reach 90% equal-prior success. The full-flip switch gives **99.875%** in one ideal pair for this binary comparison. Resolving individual coupling strengths makes the ordinary receiver stronger. The corresponding bound for one common nucleus drops to 1,634 pairs. Finite bath polarization also changes the ordinary statistics. [Axis errors, spectral resolution and bath polarization](../supporting/shared-spin/axis-mismatch.md)

## The extra ordinary contact that recovers the signal

Measure \(F_A\), apply \(B\), and measure \(F_A\) again. A shared nucleus with initial \(X\) value \(x_i=\pm1\) flips that value with probability \(\sin^2(hb_i)\). The initial values are independent and fair. If \(\ell_i\) records a flip, the measured difference is \(\Delta=-2\sum_{i\in S\cap T} a_i x_i\ell_i\). Its characteristic function is exactly

\[
\mathbb E[e^{ig\Delta}]=L(g,h).
\]

One spectrally resolved chronological record thus serves every chosen \(g\) in post-processing. With a full middle pulse and exactly one common site, \(|\Delta|/2=|a_i|\) identifies its coupling in a single ideal three-contact shot. Such a record requires two sufficiently resolved measurements of the collective field.

A simpler ordinary Ramsey echo uses only a binary meter. In branch \(s=\pm1\), run \(U_s=A_{-sg/2} B A_{sg/2}\), with \(A_t=e^{-itF_A}\). Cyclicity of the tracial bath gives the same real fringe from \(2^{-n}\operatorname{Tr}(U_-^\dagger U_+)\). The signed half pulses require two visits to \(A\) but their total area is \(g\). If the apparatus can freely rotate all nuclei by a known quarter turn between the two contacts, an ordinary receiver can instead measure parallel components. Their covariance is then \(\sum_{i\in S\cap T}a_i b_i\). Port axes, free bath controls and the cost of a revisit decide the practical comparison.

For example, suppose either design spends the same time \(P\) on driven pulses, reset and readout, and each encounter adds dead time \(H\). The echo costs \(P+3H\); the switch costs at least \(P+2H\). At equal visibility and throughput the largest possible speedup from saving one encounter is 1.5×. At a fringe zero with nonzero slope, information per attempted pair is proportional to \(\eta v^2\) for throughput \(\eta\). A switch with 80% throughput and 90% visibility can then achieve at most \(1.5(0.8)(0.9)^2=0.972\) of an ideal echo's information per unit time in this timing model. A strict two-encounter limit, or unusually costly third access, changes that comparison.

Two independently controlled probes may also be able to drive both ports **simultaneously**. An entangled Ramsey pair can then couple to the difference of the two collective fields. For equal port populations and full local pulse areas its fringe is 1 for disjoint sites and \(\cos(\pi\sqrt{2-2r})\) for one shared spin of axis cosine \(r\). At \(r=0.05\), two such ordinary acquisitions already distinguish the two cases with **95.08% equal-prior success**. Comparing sequential two-window receivers is relevant only if concurrent couplings are physically excluded. [Derivation and simultaneous-probe benchmark](../supporting/shared-spin/axis-mismatch.md) · [Entangled NV covariance sensing](https://doi.org/10.1038/s41586-025-09760-y)

## Laboratory interpretation

### Even when the ordinary receiver can align the two axes

For the decision between zero and **exactly one** common nucleus, the equal-weight model permits a stronger conventional comparison. Allow each ordinary receiver to choose the relative axis classically at each specimen, including a perfect parallel alignment. Let $x,y$ be the two measured sums of $K$ signs and $r$ the cosine of the angle. When there is no overlap the sums have independent binomial laws $p_0$. With one common nucleus their likelihood ratio is

$$
\frac{p_1(x,y)}{p_0(x,y)}=1+\frac{rxy}{K^2}.
$$

The parallel record at $r=1$ simulates any other $r$ by flipping the sign of the reported $y$ with probability $(1-r)/2$. This remains valid if the angle is chosen after observing $x$. Its one-specimen chi-squared divergence is exactly $1/K^2$. Thus at fixed confidence ordinary sensing needs order $K^2$ specimens, even with freely chosen global axes. The empirical mean of $xy$ achieves that scaling: it has respective means 0 and 1 and second moment $K^2$ under both hypotheses. Its variance after $N$ samples is at most $K^2/N$. In contrast, one orthogonal switched pair tells the two cases apart perfectly in the ideal pulse model. Uniformly driving all $K$ sites per port is part of this resource count.

For $K=8$ the affinity $\sum_{x,y}\sqrt{p_0p_1}$ at parallel alignment is 0.99795456. Since success is at most $(1+\sqrt{1-H^{2N}})/2$, **at least 250 ordinary specimens** are needed for 90% success. With a fixed axis cosine of 0.05 the ordinary requirement rises to **104,608**, while the switch succeeds **99.875%** with one specimen at that angle. Distinct addressable spin labels, sufficiently unequal resolved couplings, or simultaneous application of the two Hamiltonians change this comparison. [Finite checks](../supporting/shared-spin/check_axis_mismatch.py)

In an electron–nuclear spin system a conventional electron echo can already send two conditional bath Hamiltonians through opposite orders in two chronological intervals. Cappellaro and colleagues derived the same group-commutator fringe and product over independent spins in 2009. The comparison here concerns two spatially distinct, separately available contacts and the inference of a common nucleus. If an electron or simultaneous drives grant both Hamiltonians on demand, the ordinary comparison changes. At the eight-site operating point in the supplement, two concurrent ordinary interrogations can exceed 95% success under a suitable signed drive. [Original spin-echo calculation](https://doi.org/10.1103/PhysRevLett.102.210502) · [Independent-axis errors and stronger experimental controls](../supporting/shared-spin/axis-mismatch.md)

Experiments have measured correlated magnetic noise with two diamond NV sensors, mapped 20 and 29 nuclei around two NV centers, and used chronological fourth-order spectroscopy to distinguish single-spin signals and study spin number. Those results establish useful capabilities and strong conventional comparisons. A switch experiment would also have to preserve the same nuclei through both order histories, fix the effective orthogonal couplings while suppressing unmodeled precession, and erase any drive record of the order. A switch of two independently reduced meter channels would discard the common bath responsible for the signal. If spectral labels already identify each nucleus globally, direct comparison of the two local spectra can identify shared sites. [Covariance magnetometry](https://doi.org/10.1126/science.ade9858) · [Mapping nuclear clusters](https://doi.org/10.1038/s41467-022-28935-z) · [Conventional quantum nonlinear spectroscopy](https://doi.org/10.1038/s41467-022-32610-8)
