# Detecting a random-phase oscillation with two Wilson-loop exposures

A single exposure is blind to the frequency in this model. The product of the two readings in a doublet reveals it. At a 40 ms separation, **1,397 ideal switched doublets distinguish 12.5 Hz from 25 Hz with less than 5% error under either frequency**. Any ordinary 16-mode receiver that commits to a site order in each exposure needs **at least 165,715 doublets**, even with coherent choices of timing and polarity, quantum memory, and interleaving between different doublets.

## Signal, controls and costs

At the two times the mean normalized loop traces are

\[
w_1=-\sin(a\cos\phi),\qquad w_2=-\sin(a\cos(\phi+\delta)),\qquad \delta=\omega\tau.
\]

The phase \(\phi\) is uniform, stays fixed as the initial phase within a doublet, and is redrawn independently between doublets. For example, in even dimension use a retarder with equal multiplicities of eigenphases \(\pm[\pi/2+a\cos(\omega t+\phi)]\). Independently randomize its eigenbasis in each exposure. The [four-link model](../../03-models/noncentral-wilson-sensing.md) supplies independent Haar \(U(d)\) mode masks in each constituent exposure. Each path may have one contact at each of its two sites. The ordinary receiver may put its two visits in the same time bin, use inverse matrices, change targets or keep ancillas. It commits to the site's visit order classically before its first contact in that constituent. The switched receiver may coherently reverse the site order. Stored common mixer settings, a separately observed launch phase, or access to both complete optical paths changes the experiment.

The route bits \(S_i=\pm1\) of the switched receiver have conditional means \(w_i\). Fresh masks and probes make the bits independent conditional on \(\phi\). Their joint law after averaging is

\[
\Pr(S_1=s_1,S_2=s_2)=\tfrac14(1+C s_1s_2),\qquad
C=\tfrac12\left[J_0\!\left(2a\sin\tfrac\delta2\right)
                  -J_0\!\left(2a\cos\tfrac\delta2\right)\right].
\]

The expression follows from the product of two sines and the circular average \(J_0(x)=\mathbb E_\phi\cos(x\cos\phi)\). For small calibrated amplitude, \(C=(a^2/2)\cos\delta+O(a^4)\). The measured statistic is the sign product, with Fisher information \(1/(1-C^2)\) about \(C\). For frequency estimation multiply this information by \((\partial_\omega C)^2\). A single lag has frequency aliases. The example below is a decision between two specified frequencies.

This classical sign-pair law also fully specifies what the ordinary receiver can learn. Once the matrices are averaged, each surviving interference coefficient is affine in the individual real trace \(w_i\). Independent eigenbases conditional on the phase allow each constituent to be replaced by a scalar sign with mean \(w_i\), including around arbitrary receiver memory. Thus every ordinary experiment has the same statistics if the two hidden retarders are replaced by scalar signs with the displayed joint law. Marginal trace means and independent propagation masks alone would leave open a further correlation between the two retarder eigenbases. [One-exposure reduction](fixed-order-holonomy.md)

| Ideal experiment | Maximum one-doublet total variation between \(C_0,C_1\) | Maximum Fisher information per doublet about \(C\), \(|C|<1\) |
|---|---:|---:|
| Switched loop | \(\lvert C_1-C_0\rvert/2\) | \(1/(1-C^2)\) |
| Fixed spatial order | \(\lvert C_1-C_0\rvert/(2d^2)\) | \(1/[d^2(1-C^2)]\) |

Both rows are attainable. In the first row observing the latent sign product is an upper bound, reached by the specified switch readout. The second Fisher-information bound remains valid per doublet for an ordinary receiver that interleaves any number of independent doublets.

## A conventional receiver that attains both ordinary limits

In one constituent the early links are \(X,Y\), and the late links are \(ZY^\dagger,ZH X^\dagger\). Use positive \(A\) then inverse \(B\). A late pair of visits, denoted LL, directly implements \(XH^\dagger Y^\dagger\). In an early pair, EE, first use \(X\) on half of a normalized Bell pair. Apply \(Y^\dagger\) to the data and Bell-project its output with the other half of the stored pair. On return to that Bell state the data emerge from the stored \(X\) with amplitude \(d^{-1}XY^\dagger\). This is ordinary gate teleportation with one accepted Bell outcome.

Prepare two timing alternatives of equal amplitude. The first chooses EE in constituent one and LL in constituent two. The second chooses LL then EE. On an LL arm leave the Bell flag in its success state and align output registers by a known controlled swap. A single route-independent success measurement at the end can be used, or the two success flags can be measured and only their joint success kept. **Each history needs exactly one teleportation.** The joint success probability is \(d^{-2}\). Conditional on success the timing bit has fringe \(C\). For scalar signs both paths have the identical target transformation up to the product of the signs. For independent, maximally mixed targets and noncentral matrices the cross term contains \((\operatorname{Tr}H_1/d)(\operatorname{Tr}H_2/d)^*\), with the same real mean. No additional visit or inverse of the retarder is used. Two independently filtered Bell returns would require probability \(d^{-4}\).

## Why interleaving does not improve the ordinary limits

The [interleaved-exposure derivation](interleaved-holonomy.md) represents scalar phases \(z_i\) by an isometry \(V(\mathbf z)=\sum_b \mathbf z^b C_b\), affine in each phase. The bits \(b_i\) select the one averaged history that carries \(z_i\) after a change of basis in the inaccessible mask environment. In each constituent only the EE/LL pair of opposite port polarities can interfere. Conditional on \(W=XY^\dagger\), the two histories in a retained charge sector have independent nuisance masks \(Y,Q=ZY^\dagger\). Their cross term uses only their means over these masks. Outside the sector where both means can interfere, a single history remains and any scalar phase on it can be removed. One may retain sector labels when purifying the experiment.

**The cost of the smaller mean.** Use input and output indices \(i,u\) for the first visit and \(k,v\) for the second. For the EE positive-then-inverse history the mean coefficient is

\[
 \int (WY)_{ui}(Y^\dagger)_{vk}\,dY=W_{uk}\delta_{iv}/d .
\]

Squaring its Choi vector and averaging over \(W\) gives \(d^{-3}|I\rangle\!\rangle\langle\!\langle I|_{i,v}\otimes I_{u,k}\), with \(|I\rangle\!\rangle\) unnormalized. The LL inverse-then-positive history gives the same expression by averaging \(Q\). In both cases, multiplication by \(d^2\) gives the Choi operator of a physical two-contact process that stores its first input and returns a maximally mixed carrier. At the second contact it discards the input and returns the original carrier. For the partner history, the Choi operator of its mean is dominated by the full physical process by positivity of its covariance. Write \(b_i=1\) for the smaller mean and \(b_i=0\) for its partner.

Consider only the interfering sectors in both constituents of a given doublet. For a normalized receiver input, let \(p_{00},p_{01},p_{10},p_{11}\) be the squared norms of its four coefficient amplitudes, summed over the retained charge sectors. When other doublets are present, average over their physical signs and masks. The preceding substitutions give

\[
 p_{00}+d^2(p_{01}+p_{10})+d^4p_{11}\le1. \tag{1}
\]

To see why a single normalization suffices, monitor the first time and polarity choice for each constituent. These determine which of the two interfering histories would be used. When that choice selects a smaller mean, supply the physical store-and-return process. Otherwise supply the ordinary Haar process. Reject choices that do not complete the indicated history. The resulting classical history probabilities sum to at most one. In each history they dominate the corresponding squared projected norm times \(d^{2|b|}\), because the substitutions are positive process inequalities on the independent constituent slots. This construction is causal even when contacts of other constituents intervene. A classical first-site commitment can be included in the record. The site-relabeling argument in the interleaved proof handles either first site.

The change of state for two values of \(C\) couples only \(00\) to \(11\) and \(01\) to \(10\). For each pair, the trace norm of its cross operator is bounded by the product of its amplitude norms, by Cauchy–Schwarz. Equation (1) and \(2\sqrt{xy}\le x+y\) give \(2(\sqrt{p_{00}p_{11}}+\sqrt{p_{01}p_{10}})\le d^{-2}\). This proves the one-doublet total variation after including the factor \(|C_1-C_0|/2\).

**Precision with quantum memory.** Write \(C=\cos\gamma\). Attach separate parity labels to the even pair of histories \(00,11\) and the odd pair \(01,10\). In the even pair assign normalized auxiliary vectors \((1,0)\) and \((\cos\gamma,\sin\gamma)\). In the odd pair assign \((\cos(\gamma/2),\pm\sin(\gamma/2))\). Their Gram matrix has physical overlaps equal to one for equal histories, \(C\) for complements and zero otherwise. In sectors where at least one constituent has no interfering pair, use parameter-independent orthogonal labels for any surviving distinct phase powers. This gives a purification of the physical output.

For \(N\) doublets each has its own such tags. Normalization at every independent scalar phase implies the Fourier coefficient identity \(\sum_{b-a=t} C_a^\dagger C_b=\delta_{t0}I\). For two different doublets, a crossed derivative of the purification can be nonzero in a phase expansion only when the two bits differ at both positions of each differentiated doublet. There the signed difference \(t\) uniquely selects the local ordered pair and therefore fixes the derivative inner product. At an undifferentiated doublet the coefficient is zero for a one-bit difference, \(C\) for a two-bit difference and one for equality. The Fourier identity therefore cancels the entire crossed derivative. This conclusion also holds with the sector labels since two-bit differences already require the interfering sectors in both constituents.

At one differentiated doublet the only off-diagonal derivative–derivative term comes from \(01,10\) and cancels by the same Fourier identity. The squared diagonal derivative norm is then \(p_{11}+(p_{01}+p_{10})/4\). Equation (1) bounds four times this quantity by \(d^{-2}\) for \(d\ge2\). Pure-state Fisher information is at most four times the squared derivative norm. Summing over doublets and changing from \(\gamma\) to \(C\) proves \(F_N(C)\le N/[d^2(1-C^2)]\). The proof permits a retained quantum memory, feedback and interleaved contacts, with an independent new pair of masks and a fresh launch phase for each doublet.

## A finite frequency decision

Set \(a=0.30\) radians, \(\tau=0.040\) s, and \(d=16\). At 12.5 Hz the sign product has mean \(-c\), and at 25 Hz it has mean \(+c\), with \(c=[1-J_0(0.60)]/2=0.04399756825\). Majority vote on 1,397 ideal switched doublets gives error 0.04992671 in both directions. The receiver uses 2,794 constituent exposures and 5,588 occupied site visits. The conventional heralded receiver needs 357,632 doublets on average to collect the same 1,397 bits.

For ordinary receivers the output Bures angle is at most \(\sqrt{N}|\arcsin C_1-\arcsin C_0|/(2d)\) by integration of the Fisher bound. Equal-prior success at least 95% requires angle at least \(\arcsin(0.9)\), giving **at least 165,715 ideal doublets**. A matched four-contact doublet offers 662,860 site-contact opportunities over that budget. The lower bound counts available exposures. A bypassed visit need not irradiate the material, so absorbed dose requires a separate loss and occupancy model. Local frequency Fisher information vanishes at these two extrema even though the two distant frequencies are distinguishable. A frequency scan would need other lags to resolve aliases. [Numerical checks](check_random_phase_loop.py)

### When one doublet finishes before the next begins

For two hypotheses set \(B=\cos[(\arccos C_0-\arccos C_1)/2]\). This is the overlap of the square roots of the two parity-bit distributions. Apply the same auxiliary tags at their two endpoint angles. Their cross operator, after tracing the environment, equals \(I-(1-\cos(\gamma_1-\gamma_0))P_{11}-(1-B)(P_{01}+P_{10})\), where \(P_h\) are the positive operators whose expectations are \(p_h\). The off-diagonal terms cancel by the Fourier identity because their coefficients depend only on the signed difference. Outside the fully interfering sectors the same purification is used at both endpoints. Since \(1-\cos(\gamma_1-\gamma_0)\le4(1-B)\), equation (1) puts this cross operator between \([1-(1-B)/d^2]I\) and \(I\).

The completed-exposure overlap recurrence therefore applies to whole doublets. For purifications with real overlap \(r_n\), it gives \(r_{n+1}\ge r_n-(1-B)(1+r_n)/(2d^2)\), with \(r_0=1\). In the 40 ms example the resulting necessary count is **175,201 complete doublets**. This finite improvement uses the requirement that the receiver complete each doublet before opening the next. [Overlap-recurrence derivation](fixed-order-holonomy.md)

## Appendix. An isolated correlation of order \(r\)

Consider \(r\ge1\) exposures per block. Suppose the latent signs have distribution \(2^{-r}(1+C\prod_{i=1}^r s_i)\), so every nonempty proper subset has product mean zero, and the full product has mean \(C\). Independent eigenbasis randomization conditional on the signals permits the same reduction for noncentral rotations. Blocks are independent. Realistic spectra with lower-order correlations require checking this distribution before using the result. One way to engineer it is to multiply the signs by a fresh, uniformly drawn mask with product +1. This preserves the full product and randomizes every nonempty proper product. With the same access restrictions and \(u=d^{\lfloor r/2\rfloor}, v=d^{\lceil r/2\rceil}\), the exact ordinary values are

\[
 D_{\rm one}=\frac{|C_1-C_0|}{2d^r},\qquad
 F_{N,\rm max}(C)=\frac{4N}{(u+v)^2(1-C^2)} .
\]

The TV is for one block. The Fisher information permits arbitrary ordinary interleaving of the \(N\) blocks and is locally attainable at every \(|C|<1\). Measuring all \(r\) switched route bits and taking their product attains the full sign-law information \(1/(1-C^2)\) per block. For odd \(r\), a measurement maximizing the ordinary local information can depend on the design value of \(C\).

**Proof.** In sectors where all constituents have two interfering mean amplitudes, let \(h\in\{0,1\}^r\) be the smaller-mean indicators. Applying the store-and-return substitution at each selected first contact gives \(\sum_h d^{2|h|}p_h\le1\). Only complementary histories can carry \(C\). Cauchy–Schwarz and the arithmetic–geometric mean inequality yield \(2\sum_{\{h,\bar h\}}\sqrt{p_h p_{\bar h}}\le d^{-r}\). This proves the upper bound on one-block TV. Both members of each pair have a fixed phase power at every constituent. In a mask sector with one missing phase power that bit can be set to zero by an environmental gauge. A full complement cannot occur there, and constant orthogonal tags reproduce its parameter-independent Gram matrix.

For each unordered complement pair, set \(u_h=d^{|h|}\), \(v_h=d^{r-|h|}\), and \(t_h=u_h/(u_h+v_h)\). Within its own orthogonal label subspace, choose the two real unit vectors at angles \(-t_h\gamma\) and \((1-t_h)\gamma\). Their overlap is \(C=\cos\gamma\). Distinct-block derivative cross terms and same-block off-diagonal derivative terms again require a difference at every constituent of each differentiated block. Its signed Fourier vector then identifies the ordered complement pair uniquely, so normalization cancels those terms. The remaining pair contribution to the squared derivative norm is

\[
 t_h^2p_h+(1-t_h)^2p_{\bar h}
 =\frac{u_h^2 p_h+v_h^2 p_{\bar h}}{(u_h+v_h)^2}.
\]

The smallest denominator occurs at the two most balanced Hamming weights. Summing the probability budget and changing variables from \(\gamma\) to \(C\) gives the stated Fisher upper bound. In particular, interleaved three-exposure blocks obey \(F_N\le4N/[(d+d^2)^2(1-C^2)]\). Integrating half the square root bounds the Bures angle by \(\sqrt N|\arcsin C_1-\arcsin C_0|/(u+v)\) at any order.

**Attainment.** Choose complementary timing histories with \(\lfloor r/2\rfloor\) and \(\lceil r/2\rceil\) teleported visits, and use distinct data modes in each constituent. Successful logical amplitudes are scaled by \(1/u\) and \(1/v\), respectively. Equal input probabilities give the required one-block TV with an \(X\) readout. To attain the Fisher bound, give the two input histories probabilities \(\lambda=u/(u+v)\) and \(1-\lambda\). Write \(x=\lambda/u^2\), \(y=(1-\lambda)/v^2\). The unnormalized success-state matrix has diagonals \(x,y\) and off-diagonals \(C\sqrt{xy}\). Its success probability \(x+y\) is independent of \(C\), and its success-weighted qubit Fisher information is \(4xy/[(x+y)(1-C^2)]\), which equals the bound. A failure on any one teleported arm reveals the history and can be discarded. Each full block offers \(2r\) site visits. These conclusions require the same hidden links for the two histories within each constituent, fresh independent masks between constituents, no shared unmodeled eigenframe, and a fixed classical first-site choice before each constituent's first interaction.
