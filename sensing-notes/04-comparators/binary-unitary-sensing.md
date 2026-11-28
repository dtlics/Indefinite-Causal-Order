# When parallel probes attain the full binary sensing limit

Suppose a sensor can produce exactly two **known lists of unitary responses**. Each list specifies what every exposure does under one hypothesis. An ordinary, possibly entangled, parallel input attains the optimal finite-shot decision for any prior, even against a quantum switch or a general normalized process-matrix tester. The unitaries can differ across exposures, have different dimensions, and fail to commute on a common target. The result locates a boundary for sensing proposals. Hidden orientations, inaccessible thermal inputs, random force histories and open-system contacts change the experiment in ways that a fully specified pair of unitary lists does not.

## Exact decision probability

There are \(k\) finite-dimensional slots. Under sign \(s\in\{-,+\}\), slot \(i\) implements \(U_{i,s}\) once. Each slot is a standard unitary channel with a freely selectable input. The parallel receiver may entangle the inputs, retain memory and make a joint measurement. It can store the probes if the physical exposures occur at different times. Known coupling families, phase references and available auxiliary levels must be specified consistently for both receivers.

Let \(r_i\) be the distance from the origin in the complex plane to the convex hull of the eigenvalues of \(U_{i,-}^\dagger U_{i,+}\). Define \(\theta_i=\arccos r_i\) and \(\Theta=\min\{\pi/2,\sum_i\theta_i\}\). For prior probability \(p\) on the plus hypothesis, the exact optimal probability is

\[
 \boxed{\displaystyle
 P_{\rm success}=\frac{1+\sqrt{1-4p(1-p)\cos^2\Theta}}2 .}
\]

For example, three exposures with single-call angles \(0.1,0.2,0.3\) radians give **78.2321%** success at equal priors and **87.5515%** at \(p=0.8\). Perfect discrimination begins at a total angle of \(\pi/2\). With \(k\) repeated uses of one nonidentical pair this requires \(k=\lceil\pi/(2\theta_1)\rceil\).

## Upper bound for general testers

A tester consists of positive effects \(T_y\) on the product of the slots' input–output spaces. Its sum \(W=\sum_yT_y\) satisfies

\[
 \operatorname{Tr}\!\left[W\bigotimes_i J(\mathcal E_i)\right]=1
\]

for **every independent choice** of trace-preserving completely positive channel \(\mathcal E_i\) in every slot. We use unnormalized Choi vectors \(|U\rangle\!\rangle=\sum_a|a\rangle\otimes U|a\rangle\). Tester probabilities are \(\operatorname{Tr}[T_y\bigotimes_iJ(\mathcal E_i)]\). Normalization only on the two promised hypothesis lists would define a different class. The general-tester convention includes indefinite causal order. [Bavaresco, Murao and Quintino, general testers](https://arxiv.org/abs/2011.08300)

1. **Construct a unit vector for each hybrid.** Replace the minus responses by plus responses one slot at a time. For each intermediate list \(h\) set \(|u_h\rangle=\bigotimes_i|U_{i,h_i}\rangle\!\rangle\) and \(|v_h\rangle=\sqrt W\,|u_h\rangle\). All \(v_h\) have norm one. On the support of \(W\), the operators \(W^{-1/2}T_yW^{-1/2}\) form a POVM and reproduce the tester's outcomes on these vectors. These are mathematical representatives of the probabilities.

2. **Freeze all but one slot.** Contract \(W\) against the fixed Choi vectors of the other slots. The resulting positive operator \(W_i\) obeys \(\operatorname{Tr}[W_i J(\mathcal E)]=1\) for every CPTP \(\mathcal E\). Thus \(W_i=\rho_i^T\otimes I_{\rm out}\) for a density matrix \(\rho_i\). Indeed, a full-rank depolarizing Choi matrix admits small Hermitian perturbations in every direction with zero output partial trace. Orthogonality to all those directions places \(W_i\) in the range of the adjoint partial trace, and normalization fixes trace one. For adjacent hybrids differing in slot \(i\),

   \[
   |\langle v_h|v_{h'}\rangle|
   =|\operatorname{Tr}(\rho_i U_{i,-}^\dagger U_{i,+})|
   \ge r_i .
   \]

3. **Add the angles.** The Fubini–Study distance \(\arccos|\langle v|w\rangle|\) obeys the triangle inequality. The two endpoint vectors therefore have overlap at least \(\cos\Theta\). Their binary Helstrom probability upper-bounds every POVM on them and gives the displayed bound for any prior.

## An ordinary input attains it

A pure parallel input supported on eigenvectors of \(\bigotimes_i U_{i,-}^\dagger U_{i,+}\) can realize any convex combination of its eigenvalues as its two output states' overlap. The input amplitudes are square roots of the desired probabilities. A slot with \(r_i=0\) already permits orthogonal outputs, with all other slots given any product input.

For \(r_i>0\), rotate the spectrum by an irrelevant common phase so the shortest containing arc has endpoints \(e^{\pm i\theta_i}\). If \(\sum_i\theta_i\le\pi/2\), equal weights on the all-plus and all-minus endpoint products give overlap \(\cos(\sum_i\theta_i)\). If this threshold is crossed, stop at the first crossing. Write \(a\) for the preceding partial sum and \(b\) for the last added angle. The conjugate pairs \(e^{\pm i(a+b)}\) and \(e^{\pm i(a-b)}\) are product eigenvalues. Their real midpoints satisfy \(\cos(a+b)\le0\le\cos(a-b)\), so suitable weights give **exactly zero** overlap. Subsequent slots can use any eigenstate of their respective relative unitary. This construction also handles sums that later exceed \(\pi\). [Parallel discrimination and tensor-product numerical ranges](https://arxiv.org/abs/2609.20781)

The same optimal parallel input works for **every decision rule** on these two hypotheses. Its two pure output states have overlap \(c=\cos\Theta\), and a general tester's endpoint vectors have overlap \(b\ge c\). Choose their phases to make the overlaps nonnegative. Attach environment vectors of overlap \(c/b\) to the latter pair, match the two Gram matrices by an isometry, then discard the environment. If \(b=0\), both input and output pairs are orthogonal and the map is immediate. This single hypothesis-independent channel can simulate the tester's full conditional outcome law, including false-alarm and missed-detection probabilities. For a quantum-output procedure, every final POVM obeys the same classical fidelity bound. The minimum classical root fidelity over POVMs equals quantum root fidelity. Uhlmann purifications and the same isometry argument therefore give the corresponding simulation of that particular *pair* of output states.

## Connection to precision and previous work

For a differentiable scalar parameter \(g\), let \(H_i=iU_i^\dagger\partial_g U_i\). The single-slot angle between \(g\) and \(g+dg\) is \(|dg|\,\mathrm{diam}(H_i)/2+o(|dg|)\). The local upper bound on Fisher information is consequently \((\sum_i\mathrm{diam}(H_i))^2\). A parallel superposition of the product maximum-eigenvalue state and the product minimum-eigenvalue state attains it at a calibrated operating point. A wide prior or several unknown parameters can demand incompatible input states and measurements.

Chiribella, D’Ariano and Perinotti proved parallel optimality for different unitary lists against arbitrary causally ordered circuits in 2008. The proof above extends the comparison to every positive tester normalized on all product channels. [Memory effects in quantum channel discrimination, Eq. 20](https://arxiv.org/pdf/0803.3237#page=3)

For **repeated identical slots**, Wei, Li and Pang already prove equality of general and parallel local QFI for every finite \(k\). Their result also implies the repeated-pair finite binary bound. When \(r_1>0\), write the relative unitary up to phase as \(e^{iH}\) with spectral diameter \(2\theta_1\). Along \(U(t)=U_-e^{itH}\) the speed in Bures angle is at most \(\sqrt{\mathcal F}/2=k\theta_1\). Integrating over \(0\le t\le1\) bounds the endpoint angle by \(k\theta_1\), and the parallel construction above attains the resulting decision probability. The direct proof here treats different pairs in different slots and gives the full two-hypothesis simulation. [Wei, Li and Pang, Corollary 1](https://arxiv.org/html/2609.05355v1#S0.E6)

Their result even supplies an indirect bound for **different slots**. For each \(0<\theta_i<\pi/2\), center a logarithm \(H_i\) with eigenvalues in \([-\theta_i,\theta_i]\). Let \(m_i=\lceil L\theta_i\rceil\). Repeating the same direct-sum unitary \(\bigoplus_i e^{itH_i/m_i}\) on block \(i\) exactly \(m_i\) times realizes \(e^{itH_i}\). Known endpoint factors restore the physical signatures. Unused blocks can be discarded by trace-preserving routing. The repeated-call bound limits the endpoint angle to \((\sum_i m_i)\max_i(\theta_i/m_i)\), which tends to \(\sum_i\theta_i\). Zero-angle slots are fixed channels and a perfect slot makes the upper bound immediate. This is a mathematical reduction for the converse. The explicit parallel receiver above uses the original exposure budget. [Repeated-call metrology bound](https://arxiv.org/abs/2609.05355)

Bavaresco, Murao and Quintino explicitly conjectured general-tester equality for **two candidate unitaries and arbitrarily many copies**. Their separate conjecture about arbitrarily many candidates and two copies is outside this argument. Their examples with larger ensembles show why pairwise optimal probes need not combine into one globally optimal experiment. A guide revised in April 2026 and published in November describes the binary question as open. The September metrology preprint supplies the repeated-pair implication above. [Original conjectures, Section VII](https://arxiv.org/pdf/2105.13369#page=9) · [Higher-order operations guide](https://doi.org/10.1103/92c4-g7qs)

For a sensing design with a binary **answer**, first ask how many underlying physical responses remain possible under each answer. For instance, the sign of a current in a fluctuating sample labels distributions over many histories. Shared inaccessible bath states also invalidate the product of independent unitary slots on accessible inputs. A pre-existing thermal specimen can prevent the ordinary parallel preparation used in the proof. The physical access requirements and a chronological pulse sequence that restores equality can be seen in the [double-well force example](../supporting/response/double-well-force.md).

The checker compares 200 tensor-product spectra against polygon distances, with 118 examples admitting perfect discrimination. It tests 50 pairs of hybrid lists on the Oreshkov–Costa–Brukner process, including 100 induced one-slot normalizers and the unequal-prior Helstrom formula. These finite checks illustrate the proof. [Numerical check](check_binary_unitary_sensing.py) · [Original nonseparable process](https://doi.org/10.1038/ncomms2076)
