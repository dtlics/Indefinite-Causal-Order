# Broadband detection of a precessing magnetic-noise axis

A line of unknown phase and frequency can be detected by asking whether the *axis* of a fluctuating magnetic interaction moves between two samples. For a line anywhere in a **32:1 continuous band**, one switched measurement has at least **6.170% detection probability** at **0.16875% false alarms**. The ideal definite-order two-contact bound is **4.307%** for classically adjustable forward pulse areas with coherent bypass, or **4.455%** when the entire forward pulse area is coherently programmed. The switch calculation includes 90% survival and 99% visibility. With the same two fixed pulse areas, zero false alarms and ideal readout, the exact gain in worst-case detection probability is **16/9** across the full band of frequencies above a known lower cutoff in the instantaneous-sampling model.

This is a variant of Allen et al.’s question about detecting weak oscillatory signals of unknown frequency and phase. Here the signal rotates a three-dimensional *noise director*, a line without a distinguished positive end. A single unknown physical orientation supplies the nuisance. The proof uses a uniform distribution of orientations to bound the worst case and requires no physical basis randomizer for the single-pair comparison. The sample resource is two held interactions with the director; the continuous scalar-field access in the Grover–Heisenberg sensing result has a different resource accounting. [Allen et al., *Quantum Computing Enhanced Sensing*](https://arxiv.org/abs/2501.07625)

## Two contacts and a line at an unknown frequency

In a single specimen, a spin director precesses on a cone,
\[
 \mathbf n(t)=R\big(\sin\beta\cos(\omega t+\phi),\,
       \sin\beta\sin(\omega t+\phi),\,\cos\beta\big),\qquad R\in SO(3).
\]
The quiet specimen has \(\beta=0\). The alternative has \(s=\sin^2\beta>0\), with \(s\le1/2\). The frequency and phase are unknown. At the two chosen sample times, each captured contact gives the probe either \(U_{\epsilon,n}=\sqrt{1-q}\,I-i\epsilon\sqrt q\,\mathbf n\cdot\sigma\), with its own independent fair sign \(\epsilon\), or a phase-stable vacuum bypass. The same sampled sign and direction act on both order histories at each contact.

One possible interaction is isotropic exchange with a frozen local moment of unknown polarity along \(\mathbf n\). In an antiferromagnet, a local probe coupling differently to the two opposing sublattices can experience such a signed field; equal sublattice couplings cancel. Independent polarities at the two sites, the effective pulse strength \(q\), and retention through both possible arrival times must be checked. Optical second-harmonic measurements have observed a coherent 2.8 GHz *in-plane* Néel oscillation in an antiferromagnet. Opposite stable Néel states have separately been measured in atomic spin structures. These are physical precedents for the signal and the sign, respectively. The conical waveform and two coherently addressable contacts are model assumptions. [Direct optical axis measurement](https://doi.org/10.1038/s41467-025-64803-2) · [Stable opposite Néel states](https://doi.org/10.1126/science.1214131)

The one-pair advantage survives a modest unknown polarity correlation. If the local signs agree in 44%–56% of pairs, the routed detector has at least 6.1498% power across the 32:1 band. An ideal definite-order detector with coherent control of forward pulse strengths has at most 5.8702%, at the same 0.189% false-alarm ceiling. [Correlated-polarity calculation](../supporting/spin-noise/correlated-director-polarities.md)

For lag \(\Delta\), the geometric change is independent of \(R,\phi\):
\[
 t=1-(\mathbf n(0)\cdot\mathbf n(\Delta))^2=F(z),\qquad
 z=\sin^2(\omega\Delta/2),\qquad F(z)=4sz(1-sz).
\]
A balanced switch with a Bell target/reference measures the changed-Bell, minus-order outcome. Its ideal probability is \(q^2t\). If a surviving order measurement flips with probability \((1-V)/2\), and \(\eta\) is independent flagged survival, its probability per attempt is
\[
 \alpha+C_{\rm sw}t,\qquad
 \alpha=\eta(1-V)q(1-q),\qquad C_{\rm sw}=\eta(1+V)q^2/2 .
\]
This outcome is unambiguous at ideal readout. At the aligned null, the two signed products generate all scalar and traceless qubit operators as the axis varies. A zero-null effect must annihilate the whole common-order target subspace. The remaining antisymmetric-order amplitude is proportional to \(q(\mathbf n(0)\times\mathbf n(\Delta))\cdot\sigma\), whose squared norm is \(q^2t\) for every input. Thus a general target/control/reference input to the bare switch cannot improve its ideal unambiguous probability.

## Designing the sampling lag

Let \(G=\sup_\mu\inf_{\omega}\mathbb E_{\Delta\sim\mu}F(\sin^2(\omega\Delta/2))\). The single-pair switched detection probability is at least \(\alpha+C_{\rm sw}G\) when an optimal design is used. The ideal ordered upper bound at the same allowed false-alarm probability is \(\alpha+C_{\rm ord}G\), with
\[
 C_{\rm ord}=\frac{9q^2}{16}
 \left(1+\sqrt{\frac{\alpha}{9q(1-q)}}\right)^2,\qquad 0<q\le 8/9 .
\]
At \(\alpha=0\) the coefficient \(9q^2/16\) is exactly attainable in an ordinary two-call circuit. Both ideal receivers consequently optimize the same scalar lag design.

- **One octave.** For \(\omega_0\le\omega\le2\omega_0\), set \(\Delta=2\pi/(3\omega_0)\). Then \(G=F(3/4)\). For any randomized lag, let \(m=\mathbb E z\) at the lower endpoint. At the upper endpoint \(z'=4z(1-z)\), giving \(\mathbb E z'\le4m(1-m)\). The smaller of \(m,4m(1-m)\) is at most \(3/4\). Concavity and monotonicity of \(F\) give the matching upper bound.
- **Any even number \(K\) of harmonic bins.** For candidates \(\omega_j=j\omega_0,\ j=1,\ldots,K\), choose \(\Delta=2\pi m/[(K+1)\omega_0]\) uniformly for \(m=1,\ldots,K\). Set \(A=2s-3s^2/2,\ a_1=2s(1-s),\ a_2=s^2/2\); then \(t=A-a_1\cos(\omega\Delta)-a_2\cos(2\omega\Delta)\). Both cosines average to \(-1/K\) because \(K+1\) is odd. Therefore \(G=A(1+1/K)\). For the converse, give bin \(j\) prior weight \(2(K+1-j)/[K(K+1)]\). Nonnegativity of the Fejér kernel implies that the weighted cosine average is at least \(-1/K\) at every lag, also for the double frequency. Thus the prior average bounds any design's worst-case value.
- **Any real frequency above \(\omega_0\).** Draw the lag with density \((\omega_0/2)\sin(\omega_0\Delta)\) on \([0,\pi/\omega_0]\). Its cosine transform is \([1+\cos(\pi r)]/[2(1-r^2)]\), \(r=\omega/\omega_0\), with value zero at \(r=1\). It is nonpositive for all \(r\ge1\). The switched geometry is therefore at least \(A\) at every frequency, with mean wait \(\pi/(2\omega_0)\), one quarter of the slowest period. Taking arbitrarily large finite harmonic subsets in the preceding converse proves **\(G=A\)** on the half-line. For a finite continuum \([\omega_0,K\omega_0]\), the same design gives at least \(A\), and the harmonic subset bounds \(G\le A(1+1/K)\).

For \(q=3/4,\ \sin\beta=1/4\) (14.48°), \(\eta=.90,V=.99\), all rows use the same false-alarm ceiling \(0.0016875\). The probabilities increase monotonically for larger cone openings up to \(45^\circ\), so the detection guarantees also hold for an unknown amplitude in that range. The ordinary upper bound uses the least permitted amplitude.

| Frequency promise | Guaranteed switched power | Ideal ordered upper bound on worst-case power |
|---|---:|---:|
| One octave | 9.1707% | 6.1866% |
| 32 harmonic bins | 6.3576% | 4.3060% |
| Continuous 32:1 band | 6.1701% | 4.3060% |
| Continuous half-line, instantaneous contacts | 6.1701% | 4.1807% |

Presence detection can work with two ideal samples across this band because every tested frequency causes some relative motion at a random lag while the null stays aligned. It does not locate the line. Finite pulse duration limits the usable band. For a centered rectangular interaction of width \(w\), area \(\vartheta=\arcsin\sqrt q\), and a sign fixed over the pulse, Duhamel’s bound gives \(\|\widetilde U-U_{\rm center}\|\le\vartheta\sin\beta\,\omega w/4\) from integration of \(\|\mathbf n(u)-\mathbf n(0)\|\le\sin\beta\,\omega|u|\). The two hypotheses' null calibration is unchanged. For two contacts in each receiver, the difference between their powers can shrink by at most \(\vartheta\sin\beta\,\omega_{\max}w\). The tabulated 32:1 continuous-band margin consequently remains positive for \(\omega_{\max}w\le0.07\) at the stated cone opening, about 1.1% of the shortest period. This comparison assumes the realized finite pulses themselves can be accessed in both orders. For a finite-width guarantee across a range of cone openings the timing bound must cover that whole range.

## Why memory and ordinary controls do not remove the single-pair bound

Use a uniform physical rotation \(R\) as a least-favorable prior. Averaging over it gives an isotropic two-contact Choi matrix \(J_t\), even when \(\omega,\phi\) are known. In the active two-triplet spin sectors \(P_0,P_1,P_2\), its difference from the aligned null is \(k t(P_1-2P_0-P_2/5)\), \(k=2q^2/3\). For an ordinary effect \(E\) with false-alarm probability \(\operatorname{Tr}(EJ_0)\le\alpha\), the [two-slot dephasing certificate](../02-open-systems/check_rotational_linewidth.py) gives \(R_c=P_1+U\) with \(\operatorname{Tr}(E R_cR_c^\dagger)\le27/32\) when \(q\le8/9\). The correction has range in the single-kick bright sector and \(U^\dagger J_0^+U=3P_1/[32q(1-q)]\), including coherent vacuum. Hence \(UU^\dagger\preceq 3J_0/[32q(1-q)]\). The Hilbert–Schmidt triangle inequality applied to \(E^{1/2}P_1=E^{1/2}(R_c-U)\) proves \(k\operatorname{Tr}(EP_1)\le C_{\rm ord}\).

If the lag is chosen classically, even after an intermediate measurement, let \(E_l\) be the positive effect of a final alarm and choice \(l\). Their sum is an ordinary effect for abstract spins and has the same null budget. The power at frequency \(\omega\) is at most \(\alpha+\sum_l F(z_{\omega,l})k\operatorname{Tr}(E_lP_1)\). These nonnegative weights sum to at most \(C_{\rm ord}\). Normalizing them gives a valid lag distribution, which proves the minimax envelope with \(G\). The same argument integrates over continuous lag choices. Quantum memories, ancillas, coherent bypass of the captured contact and a final joint measurement are covered. A coherent superposition of *sampling times* can require additional available field records. An ordinary adaptive test at a supplied frequency instead has upper bound \(\alpha+C_{\rm ord}F(1)\), equal to 8.0610% here, still below the octave switch. [Exact feasible ordinary dark effect](../02-open-systems/rotational-linewidth.md)

**Independent specimens.** For a narrower cone \(\sin\beta=1/8\), the octave protocol at \(\eta=.995,V=.9999\) reaches **50.824%** worst-case power and **0.05036%** false alarms in 27 pairs, reporting presence on any dark count. At least **30** ideal ordinary pairs are required to attain power 50.8% with false alarms at most 0.0504%, even if supplied the frequency. This comparison uses independently oriented specimens, completed pairs with quantum memory retained between them, and a lag selected before each new pair. It allows adaptive choices between pairs. It gives no repeated-pair bound for one fixed, learnable spin frame.

For the last claim, put \(T=F(1)\), \(d=q/[16(1-q)]\), and \(c=1/(1-T)+d\). An experiment at any smaller \(t\) can be simulated for these two hypotheses by using the \(T\)-pair with probability \(t/T\) and otherwise preparing the aligned-pair process internally. This reduction uses the affine \(J_t\) and knowledge of the alternative frequency and cone opening. The [additive ordinary information bound](../02-open-systems/rotational-linewidth.md) gives \(F_t^{(N)}\le Nq^2[9/(16t)+c]\) between 0 and \(T\). Integrating \(\sqrt{F_t^{(N)}}/2\) bounds the Bures angle by \(\sqrt N(3q/4)\sqrt T(1+8cT/27)\). A binary test of power \(b\) at false-alarm probability \(a<b\) needs angle at least \(\arcsin\sqrt b-\arcsin\sqrt a\). The [rational checker](check_precessing_noise_director.py) excludes \(N=29\).

If the specimen orientation and precession phase persist, ordinary Bell probes can pool directional information across pairs. Recording only the switched alarm bit requires at least 41 pairs for 95% power at zero false alarms, even with adaptive delays. Keeping the spin, route and Bell reference allows a collective routed measurement to reach at least 95.007% in 34 pairs. An ordinary collective measurement with the same timing also reaches 95% in 34 pairs. [Alarm-bit limit and ordinary receiver](../supporting/spin-noise/persistent-director.md) · [Joint readout of retained outputs](../supporting/spin-noise/retaining-director-outputs.md)

## The readout available in a real specimen

For an ordinary **signed** vector field, send the two halves of a spin singlet through the two captures and test singlet return. With a shared pulse polarity and \(u=\mathbf n(0)\cdot\mathbf n(\Delta)\), its dark probability is \(1-(1-q+qu)^2=q^2(1-u^2)+2q(1-q)(1-u)\). It equals or exceeds the proposed switched dark probability at every lag. An unknown absolute field direction offers no protection against this receiver. In a Néel sample, direct measurements of the alignment tensor \(Q=\mathbf n\mathbf n^{\mathsf T}-I/3\) can also give \(Q(0):Q(\Delta)=u^2-1/3\) if enough projections of the same history are available. The optical pump–probe comparator is particularly relevant for a repeatable mode.

Both named orientations must survive through interrogation. Identical couplers following a single live field in time encounter the chronological product on either path. A static spatial helix can instead supply two simultaneously held samples if the separation along its propagation direction is known; the inferred quantity then concerns spatial modulation. Multiple reentries or a mode in which the same unknown spin coupling can be coherently inverted also change the comparison. [Stored records, native inverse response and chronological simulations](../supporting/spin-noise/rotor-local-probes.md)

## If the ordinary receiver can choose the coupling strength

The single-pair numbers in the table still hold if the receiver classically chooses either forward pulse area between zero and \(\vartheta_{\max}=\arcsin\sqrt q\), including a choice of the second strength after the first record. Suppose branch \(l\) uses strengths \(q_1,q_2\) with \(k_l=2q_1q_2/3\). In the preceding proof the correction \(U_l\) uses the second-slot amplitude \(a_2=\sqrt{1-q_2}\). Its range is in the first-triplet, second-scalar sector, whose eigenvalue in the null is \(2q_1(1+2a_2^2)/3\). Hence \(k_l U_lU_l^\dagger\preceq q_2 J_{0,l}/[16(1-q_2)]\). Zero-strength branches have zero contrast. The trace of \(R_lR_l^\dagger\) over the second output is at most \(9P_{\rm triplet}\otimes I_{\rm second\,input}/16\) uniformly for \(q_2\le8/9\). Summing over all intermediate records preserves the first-stage tester normalization, with \(\operatorname{Tr}_{\rm first\,output}P_{\rm triplet}=3I/2\) on the active spin. The triangle inequality in the direct sum over branches consequently gives

\[
 \sqrt{\sum_l k_l\operatorname{Tr}(E_l P_1)}
 \ \le\ \frac{3q}{4}+\sqrt{\frac{\alpha q}{16(1-q)}}=\sqrt{C_{\rm ord}} .
\]

**Coherently chosen forward strengths.** Give the receiver an additional register that programs the pulse angle in superposition, with eigenvalues \(0\le\vartheta_j\le\vartheta_{\max}\). Its interaction in mode \(j\) is \(\exp[-i\epsilon\vartheta_j\,\mathbf n\cdot\boldsymbol\sigma]\). All programming modes experience the same private polarity during a contact. The ordinary receiver may coherently recombine them and entangle programs across ports. With \(q\le8/9\), the one-pair bound holds with the coefficient

\[
 C_{\rm coh}=\left(q\sqrt{M(q)}+\sqrt{\frac{\alpha q}{16(1-q)}}\right)^2,\qquad
 M(q)=\begin{cases}9/16,&q\le 2/3,\\
 1/(4q)+1/[16(1-q)],&2/3<q\le8/9 .
 \end{cases}
\]

To see this, embed a one-mode Choi vector into every matching input/output program mode. Weight its spin-triplet component by \(\lambda_j=\sin\vartheta_j/\sqrt q\) and its scalar component by \(\mu_j=\cos\vartheta_j/\sqrt{1-q}\). Call the resulting linear map \(D\). The single-contact Choi vector in each polarity is exactly the image of its maximal-strength vector; the same embedding on each slot thus lifts the full process, its contrast and the certificate. The bound on \(UU^\dagger\) relative to the null is preserved under this congruence. Tracing out the second output kills cross terms between different second program modes. For each mode, the two eigenvalues of the resulting last-slot witness on the spin-\(3/2\) and spin-\(1/2\) sectors coupled to the first triplet are, respectively,

\[
 (\lambda_j/2+\mu_j/4)^2,\qquad (\lambda_j-\mu_j/4)^2.
\]

Their maximum on the allowed interval is \(M(q)\). This follows by maximizing the first linear combination of sine and cosine and checking the endpoints of the second, which is monotone before squaring. On tracing the first output, the first-triplet block acquires factors \(\lambda_j^2\le1\), so the causal cost is at most \(3M(q)/2\). The same triangle inequality now gives \(C_{\rm coh}\). An ordinary vacuum mode is covered by the zero-angle program mode and a bypass register. [Exact spin-sector and three-mode matrix check](check_precessing_noise_director.py)

At \(q=.75\) this stronger ordinary device has one-octave worst-case power at most **6.403%**, or **4.455%** in the continuous 32:1 band; the switched values remain **9.171%** and **6.170%**. For the stated cone opening the 32:1 gap remains positive for centered rectangular pulses with \(\omega_{\max}w\le.065\). The pulse perturbation bound is uniform across forward program modes because their areas never exceed \(\vartheta_{\max}\). This scope includes a fixed gain operator throughout each pulse. Coherent sign reversal, noncommuting controls applied during a pulse and additional field samples require a different analysis. The 27-versus-30 repeated-pair bound above uses fixed \(q\) and vacuum bypass.

