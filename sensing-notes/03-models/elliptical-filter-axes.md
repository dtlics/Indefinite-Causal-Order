# Relative alignment of two elliptical diattenuators

A photon can report a small relative rotation of two absorbing polarization axes even when the brighter eigenpolarization of each object changes independently between specimens. **Each film admits one forward encounter with at most one incident photon.** For a pair of partial polarizers with eigen-amplitudes \(0.95,0.05\), a switch with 98% order visibility yields **at least 35.7% more Fisher information per specimen pair and 12.4% more per mean absorbed photon** than an ideal ordinary experiment with arbitrary quantum memory, ancillas, and coherent optical bypass. At perfect visibility the certified improvements are **62.8% and 34.7%**. The receiver counts every launched trial at \(t=\sin^2\theta=1/8\), where \(\theta\) is the relative Poincaré-sphere angle. If the same opening admits two photons per film, a forward receiver exceeds this switched readout even at matched mean absorption. [Four-photon counting test](../supporting/optical-dose/multiphoton-filter-axes.md)

A separate finite decision prices **mean absorbed photons**. With ideal polarizers, a \(30^\circ\) Poincaré-sphere misalignment can be declared with 90.12% probability and zero false declarations using 43.26 mean absorbed photons at the alternative. Every ordinary experiment measuring each fresh pair before the next needs at least 64.08 mean absorbed photons at the same operating point. The ordinary experiment can use arbitrary quantum processing within each pair.

## Optical model and receiver

The no-loss Jones operator of object \(i\) is \(T_i=aI+b s_i\,n_i\cdot\sigma\), where \(0<b\leq\min(a,1-a)\). The amplitudes \(a\pm b\) and their loss model are calibrated. A specimen pair has a common random Haar rotation of two fixed Poincaré axes with dot product \(\cos\theta\). Each object independently chooses a fair, hidden brighter-side label \(s_i=\pm1\). Both arms see the same specimen and labels. New pairs draw new frames and labels. The task senses the relative **unoriented** polarization axes. Orthogonal Poincaré axes correspond to mutually unbiased eigenbases. A pair of orthogonal Jones eigenstates occupies opposite ends of a single axis.

An elliptical diattenuator can in principle be synthesized by conjugating a linear diattenuator with a calibrated polarization rotation. For counterpropagating routing the forward and reverse Jones actions must be characterized separately. Arbitrary waveplate assemblies have direction-dependent action. The result below assumes identical calibrated positive Jones operators on the two routes, including the no-loss phase. The full-sphere distribution and hidden swaps are physical assumptions. A specimen with a fixed unknown frame over many pairs or with axes confined to a real plane gives a different experiment. [Polarization rotations with waveplates](https://arxiv.org/abs/1110.3127) · [Experimental study of directionality in optical switches](https://doi.org/10.1103/PhysRevLett.131.060803) · [Related planar-filter comparator](../supporting/optical-dose/film-axes.md)

Prepare one signal photon maximally entangled in polarization with a retained reference. Send the signal through both objects in a balanced superposition of orders. On survival, read out the order in the \(X\) basis and distinguish the original Bell state from its orthogonal complement. Write \(u=a^2+b^2\) for the mean survival of one encounter. The commutator of the two Jones operators gives the dark-port amplitude \(i b^2 s_A s_B(n_B\times n_A)\cdot\sigma\), up to a sign convention. The three nonzero surviving bins and the loss bin have probabilities

| Outcome | Probability |
|---|---:|
| Original Bell state, summing both order ports | \(a^4+b^4(1-t)\) |
| Orthogonal Bell sector, bright order port | \(2a^2b^2\) |
| Orthogonal Bell sector, dark order port | \(b^4t\) |
| Absorption | \(1-u^2\) |

The bins sum to one per launched signal. The scheme requires coherent order routing of the surviving signal and counts every launched trial. Its classical Fisher information in \(t\) is

\[
 F_{\rm sw}=\frac{b^4}{t}+\frac{b^8}{a^4+b^4(1-t)} .
\]

For a calibrated, parameter-independent visibility \(V\), define \(h=(1+V)/2,\ \ell=(1-V)/2,\ x=b^4t,\ y=2a^2b^2\). The vector bins become \(p_-=hx+\ell y,\ p_+=\ell x+hy\). The scalar bin \(p_s\) is summed over both ports as above. Then
\[
 F_{\rm sw}(V)=b^8\left(\frac{1}{p_s}+\frac{h^2}{p_-}+\frac{\ell^2}{p_+}\right).
\]
This models order dephasing. Uncalibrated drift, detector backgrounds, and additional sample-dependent retardance require their own observation model.

## Comparison with arbitrary ordinary experiments

Give the ordinary experiment one call to each object, in either chronological order. Each object's port supports vacuum and a single polarization qubit. The experiment may coherently bypass either object, retain arbitrary reference systems, replace an absorbed photon before the second object, and adapt its processing. The inaccessible optical loss environments are independent. Each reduced object sends an absorbed photon to vacuum. The environment distinguishes absorption from survival. The vacuum amplitude has the same phase reference as the no-loss transmission. The average qutrit channel conditional on the axis has Kraus operators
\[
 H=|v\rangle\langle v|+aI_{\rm sig},\quad bU_n=b(0\oplus n\cdot\sigma),
 \quad \sqrt{1-u}|v\rangle\langle j|,\quad j=0,1 ,
\]
where \(U_n\) vanishes on vacuum, independently of the basis ordering. These Kraus operators follow by averaging the hidden sign in the survival operator and in the loss effect \(I-T_i^2\).

Write
\[
 w=\min\{1,4a/(1+a)\},\qquad
 \Gamma=\max\{9/16,\,1/(1+a)^2\}.
\]
For \(N\) fresh pairs processed consecutively, any ordinary strategy, including retained quantum memory and a final collective measurement, satisfies
\[
 \frac{F^{(N)}_{\rm ord}}{N}\ \leq\
 b^4\left[\frac{\Gamma}{t}+\frac{1}{1-t}
                  +\frac{w^2 b^2}{16a^2}\right] . \tag{1}
\]
The chronology completes each pair before querying the next. Both visit orders obey the same bound by exchange symmetry.

| Amplitudes \(a,b\) | \(t\) | \(F_{\rm sw}(1)\) | Ordinary upper per pair | Certified ideal ratio | Certified ratio with reduced visibility |
|---|---:|---:|---:|---:|---:|
| \(1/2,9/20\) | \(1/8\) | 0.345142 | 0.2119747 | 1.62822 | 1.35790 at \(V=0.98\) |
| \(1/2,1/2\) | \(1/4\) | \(2/7\) | 0.1928375 | 1.48163 | 1.23417 at \(V=0.95\) |
| \(1/4,1/5\) | \(1/8\) | 0.0132824 | 0.0100616 | 1.32012 | 1.05348 at \(V=0.98\) |

The first two rows use the sharper finite-angle certificate below with gauge choices \(w=19/16,16/11\); the third uses (1). The first row has single-encounter survival \(u=0.4525\), pair survival \(0.20475625\), and mean sample traversals \(1+u\) per launched signal photon. All rows use Fisher information per fresh pair. Changing the parameter to the angle multiplies both informations by \(4t(1-t)\). Two achievable ordinary flags, constructed below, also give the **exact leading ratio** for this switch receiver, for every \(N\):
\[
 \lim_{t\downarrow0}\frac{F_{\rm sw}}{F^{(N)}_{\rm ord}/N}
       =\frac1{\Gamma}=\min\{16/9,(1+a)^2\}.
\]
The endpoint is a one-sided alignment limit. The finite positive-angle rows are regular examples.

## Fisher information per absorbed photon

The ordinary experiment can protect the sample by bypassing either object or foregoing a replacement photon after absorption. Denote the signal occupation at each port by \(p_A,p_B\), including superpositions with bypass. Each encounter absorbs the signal with conditional probability \(1-u\), averaged over its independent sign, even when the incoming polarization is correlated with the frame via the first encounter. Thus the ordinary mean damage per pair is exactly \(D_{\rm ord}=(1-u)(p_A+p_B)\). For the switch it is \(D_{\rm sw}=(1-u)(1+u)\). Reference photons kept outside the objects incur zero sample damage.

For the first row at \(V=0.98\), \(F_{\rm sw}/D_{\rm sw}=0.36195415\) and every ordinary experiment has \(F_{\rm ord}/D_{\rm ord}\leq0.32196943\). The guaranteed ratio is **1.12418** with reduced visibility and **1.34797** at perfect visibility. At the second row's \(V=0.95\), the corresponding guaranteed ratio is **1.02847**. These bounds also compare information per mean occupied traversal because both damages have the same conversion factor \(1-u\). They apply to consecutive independent pairs with coherent memory. Ratios refer to positive total expected dose.

## A finite detection task with sample damage

For one fresh pair, require zero chance of declaring misalignment when \(t=0\). The switch dark flag succeeds with probability \(b^4t\). The exact greatest success probability for ordinary processing is \(\Gamma b^4t\). More generally, if the first object actually sees a photon with probability \(p_A\), every ordinary zero-null flag obeys
\[
 p_{\rm ord}\leq \Gamma b^4t\,p_A,\qquad D_{\rm ord}\geq(1-u)p_A .
 \tag{2}
\]
Here \(D\) counts mean signal photons absorbed by either specimen. Reference optics and source costs are outside this damage metric. The first bound includes coherent superpositions of incidence and bypass. The second uses the fresh first sign. Pricing the second exposure as well gives the tighter bound \(p_{\rm ord}\leq b^4t\Gamma_D D_{\rm ord}/(1-u)\), where
\[
 \Gamma_D=\max\left\{\frac{(1+w/2)^2}{4(1+b^2)},
 \frac{(1-w/4)^2}{1+b^2},\frac{w^2}{16a^2}\right\}.
\]
This follows by comparing the three last-output sectors of \(RR^\dagger\) in the certificate below with the summed exposure operator. Choose \(w=\min\{1,4a/(1+a)\}\) here. The switch expects \(D_{\rm sw}=1-u^2\) absorbed photons. Its conclusive probability per absorbed photon therefore exceeds the ordinary optimum by a factor of **at least \(1/[(1+u)\Gamma_D]\)** whenever this exceeds one. For ideal polarizers the lower bound is \(40/27=1.48148\). For the partial filters in the first row it is \(7696/5229=1.47179\).

For a finite stopping rule, take \(a=b=1/2\) and \(t=1/4\). Send a fresh pair until the first dark click or 147 attempts. The dark probability per attempt is \(1/64\). The power is \(P=1-(63/64)^{147}=0.9012346530\), and the false-alarm probability is zero. Fresh trials give expected absorbed photons \(48P=43.25926334\) at the alternative and \(147(3/4)=110.25\) at the null.

An ordinary experiment can choose the next within-pair tester from its previous classical record. Any declaration made at a finite stopping time must encounter a first outcome singular to the conditional null law, up to null sets. Before that occurrence, the two-exposure bound gives the probability of such an outcome at most \((9/640)\) times the conditional mean damage at the alternative. Summing over these histories gives \(P_{\rm ord}\leq(9/640)\mathbb E_{1}D_{\rm ord}\). Matching the switch power therefore requires at least **64.08779754** absorbed photons at the alternative, including the option to stop early. This finite decision bound assumes a measured classical record between pairs and ideal zero-background detection. Equation (1) allows inter-pair quantum memory.

The equal-prior one-shot decision with symmetric error has a different outcome. The only angle-dependent mixture term has weight \(b^4\) and consists of the pure two-half-turn branch. Its unit-weight probability difference is at most one. Sending half a Bell pair through both ordinary objects and testing for Bell return changes the probability by \(b^4|t_1-t_0|\), saturating that bound. The switch dark flag attains the same total variation. For \(0\) versus \(1\) the optimal one-shot success probability in either class is \((1+b^4)/2\).

## Certificate and attainability

Use the unnormalized Choi convention, applying the spin intertwiner on each signal input. A signal identity Choi vector becomes \(s=|01\rangle-|10\rangle\). The three Pauli Choi vectors span the normalized triplet projector \(D\), and \(h=a s+|vv\rangle\) is the survival scalar. The sign-averaged, frame-twirled two-slot Choi operator \(J_t\) depends affinely on \(t\) only in \(W=D_A\otimes D_B\). Write \(P_0,P,P_2\) for its spin \(0,1,2\) projectors in \(W\), and \(k=2b^4/3\). The eigenvalues of \(J_t\) there are
\[
  2k(1-t),\qquad kt,\qquad k(4-t)/5 .
\]
Indeed the unit tensor \(n\otimes m\) has squared scalar, antisymmetric, and symmetric-traceless norms \((1-t)/3,\ t/2,\ (4-t)/6\). Haar averaging divides each by the irrep dimension. The product Pauli Choi vector contributes squared norm \(4\). All other supported sectors have positive, parameter-independent weights for the parameters considered.

For the four virtual signal spins, set \(T_*=[3C_{3/2}/16+3C_{1/2}/8+C_s/4]\otimes I\), where \(C_{3/2}\) is the symmetric three-spin projector, \(C_{1/2}=D_A\otimes I-C_{3/2}\), and \(C_s=I-C_{3/2}-C_{1/2}\). Tracing the third spin of the three-spin factor gives \(I/2\), so \(T_*\) is a normalized ordinary tester. Put \(U_0=(9T_*^{-1}/32-I)P\). Then \(PU_0=0,\ U_0^\dagger U_0=P/8\), and the range of \(U_0\) is first-triplet, second-singlet. Define \(R=P+U\) by keeping \(P\) and replacing the second-slot singlet \(s/\sqrt2\) in \(w U_0\) by \(h/(a\sqrt2)\). All qutrit operators use zero extension outside their indicated supports.

The partial trace of \(RR^\dagger\) over the last output takes three eigenvalues on the input to the second object combined with the first object's triplet. In the three-spin signal sectors \(C_{3/2},C_{1/2}\) these are \((1+w/2)^2/4,\ (1-w/4)^2\); on second-input vacuum it is \(w^2/(16a^2)\). Their maximum is \(\Gamma\). Thus \(\mathrm{Tr}_{B_o} RR^\dagger\leq\Gamma D_A\otimes I_{B_i}\) and \(\mathrm{Tr}_{A_o}D_A=3P_{\rm sig}/2\). Furthermore \(\mathrm{Tr}_{B_o}(U-U^\dagger)=0\). The checker constructs all projectors from finite permutation sums and verifies these identities in the full 81-dimensional Choi space.

For (1), use the purification tangent \(Q=[J'_t+k(U-U^\dagger)]/2\). It obeys \(Q+Q^\dagger=J'_t,\ \mathrm{Tr}_{B_o}Q=0\), and has right support in \(J_t\). The Fisher performance operator \(4QJ_t^+Q^\dagger\), where \(+\) denotes the support pseudoinverse, equals
\[
 \frac{k}{t}RR^\dagger+
 \frac{2k}{1-t}P_0+\frac{k}{5(4-t)}P_2+
 \frac{w^2 b^6}{24a^2}P .
\]
This follows by multiplying the three angle-dependent eigenspaces and the first-triplet, second-\(h\) eigenspace, whose Choi weight is \((2b^2/3)(1+2a^2)\). The last-output partial traces of \(P_0,P,P_2\) are \(C_{1/2}/2,\ C_{3/2}/4+C_{1/2},\ 5C_{3/2}/4\), respectively. Applying the two causal partial-trace bounds gives (1). Explicitly, a local Choi purification \(C C^\dagger=J_t\) admits the tangent \(\dot C=Q(C^+)^\dagger\); the derivative-observation norm has cost \(4\dot C\dot C^\dagger\). For a product of \(N\) independent pairs the differentiated purification is a sum over placements of \(\dot C\). In a mixed-placement inner product the later placement contributes \(Q\) or \(Q^\dagger\). The ordinary tester is the identity on that last output after subsequent normalized pairs have been contracted. The zero last-output trace therefore cancels every cross term, even with coherent memory. Each diagonal term is bounded by (1) for arbitrary incoming memory.

For the finite-angle bounds choose any real \(w\) in the same purification gauge. Write \(c_0=2k/(1-t), c_2=k/[5(4-t)], c_1=w^2 b^6/(24a^2)\). The last-output cost eigenvalues on the two signal sectors and the second-input vacuum sector are
\[
 z_h=\frac{k}{4t}(1+w/2)^2+5c_2/4+c_1/4,\quad
 z_l=\frac{k}{t}(1-w/4)^2+c_0/2+c_1,\quad
 z_v=\frac{k w^2}{16ta^2}.
\]
Therefore \(F_{\rm ord}\leq(3/2)\max(z_h,z_l,z_v)\) per pair. To price damage, write the deterministic tester as \(S\otimes I_{B_o}\), with \(\mathrm{Tr}_{B_i}S=\rho_{A_i}\otimes I_{A_o}\). Then \(p_A=(2/3)\mathrm{Tr}[S(D_A\otimes I_{B_i})]\) and \(p_B=\mathrm{Tr}[S(J_A\otimes P_{\rm sig,B_i})]\). The first object's averaged Choi operator contains the positive summand \((2b^2/3)D_A\). Hence the summed occupations dominate the tester contraction of \((2/3)D_A\otimes[(1+b^2)P_{\rm sig}+P_v]\). Comparing the three cost sectors gives
\[
 \frac{F_{\rm ord}}{D_{\rm ord}}\leq
 \frac{3}{2(1-u)}
 \max\!\left\{\frac{z_h}{1+b^2},\,\frac{z_l}{1+b^2},\,z_v\right\}.
\]
For repeated pairs, each diagonal cost in the purification argument uses its actual occupations at the true parameter. Summing also sums those pairs' mean damages. The checker verifies the exposure operator and both finite-angle choices by exact rational arithmetic.

For (2), a null-dark tester effect \(E\) annihilates the support of \(J_0\), including the range of \(U\), \(P_0\), and \(P_2\). Affinity gives \(\mathrm{Tr}(EJ_t)=kt\,\mathrm{Tr}(EP)=kt\,\mathrm{Tr}(ERR^\dagger)\). Bounding \(E\) by its normalized causal tester and applying the two partial traces above gives \(\mathrm{Tr}(ERR^\dagger)\leq(3\Gamma/2)p_A\).

Two attainable ordinary strategies give the matching lower bound on fixed-call detection and leading Fisher information.

1. On the full signal sector use the conclusive effect \(9P/32\) in the normalized tester \(T_*\). It is feasible since \(PT_*^{-1}P=(32/9)P\). Route any absorption to an inconclusive result. This gives conclusive probability \(9b^4t/16\).
2. Send half a Bell pair through the first filter. On survival, project onto the three-dimensional orthogonal Bell sector without resolving its components. This heralds \(s_A n_A\cdot\sigma\) on that half with probability \(b^2\). For the second filter use a coherent bypass interferometer with incident-arm weight \(1/(1+a)\), and read the output port of amplitude \((T_B-aI)/(1+a)\). The reference arm has weight \(a/(1+a)\), with a relative minus at this output. A surviving orthogonal Bell result then has unconditional probability \(b^4t/(1+a)^2\).

Repeating the better flag independently yields \(F^{(N)}_{\rm ord}/N\geq\Gamma b^4/[t(1-\Gamma b^4t)]\). Combining with (1) proves the leading equality. The finite-angle ordinary values in the table remain upper bounds.

The [standalone exact rational checker](check_elliptical_filter_axes.py) builds the qutrit Choi process and its support pseudoinverse, verifies the purification identity and the causal dual, evaluates finite visibility, and reproduces the stopped decision using Python's standard library.
