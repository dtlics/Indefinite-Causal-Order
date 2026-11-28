# What a lost photon reveals about the marked address

The opposite-route receiver returns either a usable phase mark or an identity operation on the search register. Both indicated outcomes preserve the data. A third outcome, absorption of the photon carrying the address, changes the query complexity. With fixed mark probability and fixed nonzero absorption, finding a single exceptional location among \(M\) takes \(\Omega(M)\) launches through this interface, even with ideal external memory and a coherent lossless bypass. At \(M=2^{20}\), a 1% absorption probability and the example drive below, the bound is **34,571 launches** for 95% success. [Physical links and lossless search](../response/push-pull-search-converse.md)

## The physical instrument and its query bound

On an occupied rail there are three flagged outcomes. With probability \(g>0\) the carrier survives having applied \(S_m=I-2|m\rangle\langle m|\). With probability \(h\) it survives with the data unchanged. With probability \(\ell=1-g-h\) it is lost into inaccessible orthogonal modes indexed by the illuminated address. For the independent throughput model, \(g=(1-\ell)q\), where \(q\) is the ideal dark-port probability. A loss flag can be read perfectly. Per encounter at most one photon can occupy the signal rails. The bypass carries no signal. We cut the circuit immediately after the instrument, before any known recombination, so bypass and occupied surviving rails are orthogonal there. Arbitrary coherent occupancy and protected external memory are allowed.

The same bound covers a different architecture where the data address survives a flagged loss in memory. Suppose its loss map on the basis state \(j\) appends a normalized bath tag \(e_j\), without applying any unknown mark. Let \(\mathsf G_{jk}=\langle e_j|e_k\rangle\) and assume \(\mathsf G\succeq\lambda I\), \(0\le\lambda\le1\). Set \(p=\ell\lambda\). For a flying address fully erased into independent loss modes, use \(p=\ell\). At average error \(\delta<1\) under a uniform single marked location, a hard cap of \(T\) launches obeys

\[
 T\ \ge\ \max\!\left\{
 \frac{\sqrt M}{2g}[1-M^{-1/2}-\sqrt\delta]_+,\quad
 \frac{Mp}{4g(g+p)}
 \frac{[\sqrt{1-1/M}-\sqrt\delta]_+^2}{1-\delta}
 \right\}. \tag{1}
\]

For fixed \(g\), a square-root launch count requires the uniquely identifying loss weight \(p=O(M^{-1/2})\). The theorem applies to the compiled two-route instrument. A receiver with extra opportunities to intervene inside its physical links or recover emitted modes has a different channel.

## Proof with protected memory

Use the all-positive address pattern as a reference. Purify the receiver and every flag, and denote the normalized reference trajectory by \(X\). On the marked trajectory keep a subnormalized vector \(Y_m\). For the protected architecture, the Gram hypothesis permits an isometric representation \(e_j=\sqrt\lambda\,|j\rangle\oplus\sqrt{1-\lambda}\,\tilde e_j\). In the flying case the entire loss is in the first component. On each loss into its unique tag at \(m\), multiply the marked amplitude by a filter \(b\in[0,1]\). This environment contraction gives a positive substate of the actual marked output. The unfiltered remainder can be retained as a separate outcome and traced out. Fresh environments ensure the same construction after every adaptive step.

Write \(P_m\) for the incident occupied mode at \(m\), including any auxiliary degrees of freedom. The reference–marked overlap operator is identity off \(P_m\), and has eigenvalue \(z=1-2g-p(1-b)\) on \(P_m\). The filtered marked norm operator has eigenvalue \(v=1-p(1-b^2)\) there and one elsewhere. These identities follow by taking inner products separately on the mark, idle and loss branches. Orthogonal output address rails on survival, and either the surviving memory address or orthogonal bath records on loss, remove all off-diagonal terms. The overlap across bypass and active inputs vanishes at the cut. Known isometries preserve both inner products and norms.

For \(p>0\) choose \(b=p/(p+2g)\), so \(|1-z|^2/(1-v)=4g(g+p)/p=:B\). For any \(0\le a<1\), track \(H_m=\|X-Y_m\|^2+a(1-\|Y_m\|^2)\). One step changes it by at most

\[
 2\operatorname{Re}\{(1-z)\langle P_mX,P_mY_m\rangle\}
 -(1-a)(1-v)\|P_mY_m\|^2
 \ \le\ \frac{B}{1-a}\|P_mX\|^2 .
\]

Let \(n_0\le T\) be the reference mean incident occupation summed over encounters. Then \((1-a)\sum_m H_m\le B n_0\). At readout use the wrong-answer projector for each \(m\), dilating the measurement if necessary. The wrong-answer pieces of the \(M\) reference vectors have total squared norm at least \(M-1\). Those of the marked filtered vectors have total squared norm at most \(M\delta\). Since \((1-a)H_m=\|X-(1-a)Y_m\|^2-a^2\), the triangle inequality on these stacked vectors implies

\[
 \frac{B n_0}{M}\ \ge\
 [\sqrt{1-1/M}-(1-a)\sqrt\delta]_+^2-a^2 .
\]

When \(\delta<1-1/M\), take \(a=\sqrt\delta(\sqrt{1-1/M}-\sqrt\delta)/(1-\delta)\). For larger \(\delta\) the second term in (1) is zero. This proves the linear lower bound and shows that it also constrains reference exposure. A hard cap applies to the reference even if the task promises a mark. An expected stopping cost only on marked inputs requires a further argument.

For the first term in (1), keep normalized marked vectors by taking \(b=1\). The overlap changes by at most \(2g\|P_mX\|\,\|P_mY_m\|\) per encounter. Let \(\bar n_1\) be the mean total occupied signal exposure over marked locations. Summing over encounters and locations and applying Cauchy–Schwarz gives a total overlap change at most \(2g\sqrt{M n_0\bar n_1}\). The final average overlap modulus is at most \(M^{-1/2}+\sqrt\delta\), by bounding the inner product separately on the guessed-\(m\) event and its complement and then averaging. Substituting \(n_0,\bar n_1\le T\) proves (1). This proof extends the two-transmission optical hybrid to a visible idle branch and partially identifying bath records. [Optical dose proof](../optical-dose/lossy-search.md) · [Independent algebra and finite example](check_marked_interface_address_loss.py)

## Which loss events allow another try?

For a passive diagonal one-photon element, isometry gives \(|j\rangle\mapsto t_j|j\rangle|0\rangle+\sqrt{1-|t_j|^2}\,|\mathrm{vac}\rangle|e_j\rangle\). Orthogonality of distinct incident modes forces their loss tags to be orthogonal whenever both loss probabilities are positive. A detector that only announces vacuum has traced out this distinguishing record. Keeping a digital copy of \(j\) outside preserves the address populations and loses their coherences on this branch.

With protected data and equal failure probabilities, a flagged branch appending \(e_j\) multiplies the \(jk\) coherence by \(\langle e_k|e_j\rangle\). Exact deterministic correction on arbitrary address states is possible precisely when all tags are parallel. Sufficiency follows by undoing their relative phases. Necessity follows because the pair of superpositions \((|j\rangle\pm|k\rangle)/\sqrt2\) loses trace distance whenever \(|\langle e_k|e_j\rangle|<1\), and a recovery map cannot increase it. A loss herald obtained before loading the sample address is an example of a harmless failure. Keeping a stored address while coherently collecting every orthogonal loss mode, measuring in a Fourier basis and undoing the reported phase would also recover the coherence in this model. That construction requires actual access to the lost field and a sign-independent loss branch. Distinct physical outcomes in stationary-qubit gates mediated by photons also require tracking their separate effects on memory. [Lim et al., repeat-until-success gates](https://arxiv.org/abs/quant-ph/0508218)

**A sharp interpolation for a protected bus.** If \(\mathsf G=(1-\lambda)\mathbf1\mathbf1^\dagger+\lambda I\), the failure channel is the identity with weight \(1-\lambda\) and complete address dephasing with weight \(\lambda\). At fixed \(g,\ell>0\) and fixed confidence the launch complexity is \(\Theta(\max\{\sqrt M,M\lambda\})\). For achievability, use batches of \(k\) successful Grover steps, taking \(k\) of order \(\min\{\sqrt M,g/(\ell\lambda)\}\), rounded to at least one and stopped before the first Grover maximum. The probability of avoiding harmful dephasing up to the \(k\)-th mark is \([g/(g+\ell\lambda)]^k\), bounded below by a positive constant. Each batch therefore returns the right location with probability \(\Omega(k^2/M)\). A candidate can be verified exactly using two surviving marked calls comparing its phase separately with two other distinct locations. At most one comparison location can be marked. Reprepare each comparison after a failure. Repeating verified batches uses \(O(M/(gk))\) expected launches, which can be capped at a constant multiple for fixed confidence. Equation (1) supplies the converse. The Gram assumption here specifies what all the non-identifying failures do. Its smallest eigenvalue alone gives the lower bound.

At \(q=[1-J_0(1.4)]/2\), \(\ell=.01\), \(M=2^{20}\) and \(\delta=.05\), the two terms of (1), rounded up individually, are 1,852 and 34,571. Each compiled packet occupies two site visits when the photon follows the full signal route. The lower bound counts launch opportunities or specified incident rail occupation. Absorption half-way through the apparatus changes the number of actual site encounters.

## Relation to noisy search and oracle distillation

Rosmanis proves a linear noisy-query bound for marked search even with perfect error flags and protected workspace. In that model a faulty call dephases or depolarizes all query registers. A receiver can discard the corrupted address on the flagged branch to emulate a whole-address erasure. Equation (1) also permits coherent dilution into an unaffected physical rail, counts mean illumination on the reference, and distinguishes an idle click from partial environmental leakage. The earlier optical work of Massar, Mitchison and Pironio treats sparse marks with attenuation and studies the survival of Grover search. [Rosmanis, Theorem 1](https://arxiv.org/pdf/2309.14944) · [Massar, Mitchison and Pironio, §VII](https://arxiv.org/pdf/quant-ph/0102116)

Shen and Choi distill a Boolean oracle with bounded-weight noise on the binary index, and give a separate theorem for independent per-qubit depolarization on the index and response. Losing a single photon carrying \(\log_2 M\) address bits in its spatial mode erases that entire register in one event. The local-noise threshold does apply to architectures meeting their hypotheses. The optical route's successful output supplies a coherent mark, while the failure Gram matrix determines which received heralds allow the algorithm to preserve its state. Li's simulation theorem, in turn, treats general channel black boxes under a worst-case query budget. The present model specifies correlated links, a shared hidden drive and a measured route output. [Shen and Choi, oracle models and threshold](https://arxiv.org/html/2609.31596v1#S4) · [Li, switch simulation and noise characterization](https://arxiv.org/abs/2611.16229) · [Project repository](https://github.com/dtlics/Indefinite-Causal-Order)
