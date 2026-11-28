# Finite changes in interacting sign sources

Two fixed laws for a finite set of hidden signs can be compared through their lowest-order **differing** correlation. If the first difference occurs on \(r\) signs, an ordinary receiver needs and can attain \(\Theta(d^{2\lceil r/2\rceil})\) independent configurations at fixed confidence. A switch with fixed positive visibility needs a constant number in \(d\). This includes sources whose interactions share physical spins and comparisons at finite coupling. The constants depend on the two distributions and their number of spins.

Each configuration supplies \(m\) signs. Each sign selects a Weyl commutation phase \(+i\) or \(-i\) in its own freshly scrambled pair of gates. Frames are independent conditional on the signs, and each port admits one forward visit. The ordinary comparison permits adaptive classical order choices, arbitrary quantum memory and interleaved port visits. Different configurations are independent. The resource below is the number of supplied configurations. Measuring one selected correlator uses only its participating packets in each configuration. Full illumination of a configuration uses \(m\) packets.

## A bound for two specified distributions

Let \(u(z)=2^{-m}\) be the fair product law and \(p_0,p_1\) the two possible source laws. For a nonempty set \(S\), define \(\chi_S(z)=\prod_{i\in S} z_i\) and

\[
 a_S=\mathbb E_{p_1}\chi_S-\mathbb E_{p_0}\chi_S,\qquad
 \kappa_j=\min_z p_j(z)/u(z).
\]

Assume \(\kappa_0+\kappa_1>0\). Either law may have zeros if the other has full support. Let \(A_s\) be the ordinary one-configuration coefficient for the isolated parity law \(u(1+x\chi_S)\). Its quantum Fisher information at \(x=0\) is at most \(4A_s\). For fixed \(s\ge1\), \(A_s=O_s(d^{-2\lceil s/2\rceil})\) for \(d\ge4\) divisible by four. The many-configuration proof allows different disclosed supports, unused independent fair signs and interleaving. [Parity purification and finite constants](parity-information.md)

Write \(R=\sum_{S\ne\varnothing}|a_S|\sqrt{A_{|S|}}\). For any ordinary receiver using \(N\) configurations, the Bures angle between its two final states is at most

\[
 \frac{2\sqrt N\,R}{\sqrt{\kappa_0}+\sqrt{\kappa_1}}.
\]

For equal-prior success at least \(2/3\), this implies

\[
 N\ \ge\ \left\lceil\frac{\arcsin(1/3)^2(\sqrt{\kappa_0}+\sqrt{\kappa_1})^2}{4R^2}\right\rceil .
\]

For the proof, interpolate the actual sign law by \(p_t=(1-t)p_0+t p_1\). The difference has the exact expansion \(p_1-p_0=u\sum_S a_S\chi_S\). Fix an interior point \(t_0\) and let \(b=(1-t_0)\kappa_0+t_0\kappa_1>0\). The distribution \(p_{t_0}\) contains a fraction \(b\) of the fair law. Freeze the remaining nonnegative distribution of mass \(1-b\) at its value at \(t_0\). In the fair fraction, independently draw and disclose a support \(S\) with probability \(\pi_S\), assigning positive mass to every nonzero coefficient. On this branch use the physical parity source with contrast

\[
 x_S(t)=(t-t_0)a_S/(b\pi_S).
\]

Every contrast belongs to \([-1,1]\) in a neighborhood of \(t_0\), since there are finitely many supports. The disclosed flag and support have parameter-independent probabilities. After discarding these extra records the distribution is **exactly** \(p_t\) throughout that neighborhood. For \(b=1\) the frozen branch has zero probability. This local construction can change with \(t_0\) because it bounds the Fisher information of the same physical path at each point.

Conditional on the disclosed independent source flags, the isolated-parity bound sums over the active configurations, with weights \((dx_S/dt)^2\). The frozen configurations can be generated inside the tester. Averaging over flags bounds the full Fisher information at \(t_0\) by \((4N/b)\sum_S a_S^2 A_{|S|}/\pi_S\). Choosing \(\pi_S\) proportional to \(|a_S|\sqrt{A_{|S|}}\) yields \(4N R^2/b\). The Bures path length is the integral of \(\sqrt F/2\), and \(\int_0^1[(1-t)\kappa_0+t\kappa_1]^{-1/2}dt=2/(\sqrt{\kappa_0}+\sqrt{\kappa_1})\). If an endpoint has zero floor, the integrable endpoint limit follows by continuity of the finite-configuration output states. A trace-distance bias of at least \(1/3\) requires a Bures angle of at least \(\arcsin(1/3)\). This proves the bound for arbitrary finite contrasts.

## A measurement attaining the dimension exponent

Take a smallest \(S\) with \(a_S\ne0\) and write \(r=|S|\). The ordinary Bell-assisted routing instrument outputs one qubit from each sign, including its failed heralds. Conditional on \(z_i\), its diagonal entries are \(1-q,q\) with \(q=1/(2d^2)\), and its off-diagonal entries are \(c z_i\) with \(c=1/(2d)\). Pick a bit string \(L\) of weight \(\lfloor r/2\rfloor\) and its bitwise complement \(H\). Project the selected qubits onto \((|L\rangle\pm|H\rangle)/\sqrt2\), scoring \(+1,-1\) on the respective outcomes and zero otherwise. For \(p_z\) denoting either source law and \(p_b=q^{|b|}(1-q)^{r-|b|}\),

\[
 \mathbb E X=2c^r\mathbb E_{p_z}\chi_S,\qquad \mathbb E X^2=p_L+p_H.
\]

The mean shift is \(2c^r a_S\), and the second moment is \(O_r(d^{-2\lfloor r/2\rfloor})\) even when the other source moments vary. Thresholding the average at the midpoint of the two means gives fixed error with \(O_r(d^{2\lceil r/2\rceil}/a_S^2)\) configurations by Chebyshev's inequality. On the switch, multiplying the \(r\) independently noisy sign readouts gives mean shift \(v^r a_S\), so \(O(1/(v^{2r}a_S^2))\) configurations suffice at fixed confidence. When \(p_0,p_1,m\) are fixed, all terms in \(R\) have degree at least \(r\), proving the claimed matching scaling. The previously isolated single-parity model is the one-term instance. [Ordinary readout and reference assumptions](parity-information.md)

## Square plaquettes at finite coupling

Put a sign on each **link** of a finite open square-lattice patch. Include the energy term \(K\chi_{\partial f}\) for each square face \(f\), with \(K\) a dimensionless coupling in the exponential defining the probabilities. Relative to the fair link law, the normalized Gibbs law is

\[
 \frac{p_K(z)}{u(z)}=\prod_f(1+\lambda\chi_{\partial f}(z))
   =\sum_{T\subseteq\mathrm{faces}}\lambda^{|T|}\chi_{\partial T}(z),\qquad \lambda=\tanh K.
\]

The boundary \(\partial T\) is the set of links used by an odd number of selected faces. Any nonempty finite selection of square faces has an exterior boundary. Its boundary has even degree at every vertex and contains a cycle of at least four links. Distinct face selections have distinct boundaries, since their symmetric difference cannot have empty boundary. These facts prove normalization, independence of the fair face parities, and \(\mathbb E_{p_K}\chi_{\partial f}=\lambda\) for a single face. At any fixed finite nonzero \(K\), the null-to-source difference first occurs at order four. Testing the source against fair links therefore costs **\(\Theta(d^4)\) ordinary configurations** on every fixed patch containing a square. Both the switched and the ordinary upper bounds use just four packets from one face. Elementary link records available outside the paired gates would change the observation model.

The constants in the general lower bound can deteriorate with patch size. For \(F\) faces, the simple floor is \((1-|\lambda|)^F\), and the number of distinct Fourier terms can grow as \(2^F-1\). An experiment that increases the illuminated area together with \(d\) needs another volume-dependent analysis.

For two adjacent faces of seven distinct link spins, the three nonconstant coefficients are \(\lambda,\lambda,\lambda^2\) on supports of sizes \(4,4,6\). At \(d=16,\lambda=1/4,v=0.9\), a sharper direct parity mixture at this endpoint certifies at least **5,871 ordinary configurations**. Its label has masses \(4/9,4/9,1/9\) under both hypotheses and the labeled parity contrast changes from zero to \(9/16\). Averaging the parity Fisher bounds and integrating gives \(N\ge\lceil\arcsin(1/3)^2/[(8A_4/9+A_6/9)\arcsin(9/16)^2]\rceil\). The switch uses **17 configurations**. Within each one count the number of positive switched face products, using the same observation of the shared link in both products. Their mean is \(m=\lambda v^4\) each and their joint moment is \(b=\lambda^2v^6\). The count probabilities at 0, 1, 2 are \((1-2m+b)/4,(1-b)/2,(1+2m+b)/4\). A total of at least 19 positives selects the signal. Its success probabilities are 0.6962043 under the null and 0.6748586 under the alternative. Each configuration has seven distinct link spins, exactly one of which belongs to both plaquettes. Configurations refresh independently. [Numerical reproduction](check_finite_interactions.py)

## Why the decision being made matters in a chain

In an open chain with a length-\(s\) product interaction on each consecutive window, the same expansion applies. Distinct window selections give distinct supports because the leftmost selected window contributes a unique leftmost site. Two adjacent windows share \(s-1\) spins and their product is the pair of endpoint spins, with expectation \(\lambda^2\). For \(s=4\) and at least two windows, the first difference between \(p_K\) and the fair product law therefore has size two. All nonconstant characters have even size. An ordinary receiver can test a fixed nonzero coupling against zero in \(\Theta(d^2)\) configurations.

Comparing \(+K\) and \(-K\) removes all terms with an even number of selected windows. Each length-\(s\) window has exactly one site in each residue class modulo \(s\). The product of an odd number of windows retains an odd number of sites in every class, so its support has size at least \(s\). The expectation of any one window changes from \(-\lambda\) to \(+\lambda\). Recovering the sign of this fixed finite coupling costs \(\Theta(d^{2\lceil s/2\rceil})\) ordinary configurations on a fixed chain, including \(\Theta(d^4)\) for four-site interactions. This distinguishes a lower-order observable that detects the presence of coupling from an observable sensitive to its sign.
