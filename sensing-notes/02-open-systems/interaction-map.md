# Estimating interactions on a spin lattice

Consider two neighboring squares sharing one edge. A sign lives on each of the seven edges. A coupling favors a positive product around each square. With one held sample of the lattice, each sign can be interrogated through a pair of gates in a common unknown basis. At 16 modes and 90% readout visibility, **17 switched lattice configurations suffice to detect the coupling**. Every ordinary receiver needs **at least 5,871 configurations** for two-thirds success. This is a finite comparison for overlapping interactions in a Gibbs ensemble. Both receivers receive the same two forward gates on each exposed edge.

There is also a local estimation result for an entire lattice of any size. At zero coupling, the switch reads the map of small interaction strengths with a diagonal Fisher-information matrix. The ordinary bound allows quantum memory, interleaved edge visits and feedback. The dependence on the gate dimension is tight for any interaction network of fixed maximum overlap. The gain concerns **how the spins are accessible**. If the device supplies calibrated readings of its edge spins or a direct flux measurement, ordinary sensing can recover the same observables without switching.

## An exact finite comparison on two plaquettes

Let $P,Q$ denote the two squares' sets of four links, $z_i=\pm1$, and $\chi_P=\prod_{i\in P}z_i$. The equilibrium distribution is proportional to $\exp[K(\chi_P+\chi_Q)]$. Because the two distinct plaquette products are independent under uniform link signs, the normalized density relative to the uniform distribution is exactly

$$
(1+\lambda\chi_P)(1+\lambda\chi_Q)
=1+\lambda\chi_P+\lambda\chi_Q+\lambda^2\chi_{P\triangle Q},\qquad \lambda=\tanh K .
$$

The last term is the product on the outer six-link boundary. Independent configurations are provided at each restart, and the seven link signs within a configuration are held fixed. The probe for each sign $z_i$ consists of two forward gates satisfying $A_iB_i=i z_i B_iA_i$. A fresh private random basis scrambles each pair as specified in the [single-pair model](../03-models/receiver-models.md). An ordered receiver may choose first ports classically, retain unlimited private memory, interleave exposures and choose a final joint measurement.

At independent per-link switch visibility $v$, the observed plaquette signs have mean $m=\lambda v^4$ each. Their observed product has mean $b=\lambda^2v^6$, since the common link cancels even if its measurement was wrong. In one configuration the count of positive plaquettes takes values $0,1,2$ with probabilities $(1-2m+b)/4$, $(1-b)/2$ and $(1+2m+b)/4$. To test $\lambda=0$ against $1/4$, record 17 configurations and declare an interaction when at least 19 of the 34 plaquette results are positive. At $v=0.90$, the exact correct-decision probabilities are **69.6204%** under zero coupling and **67.4859%** under finite coupling. This count uses the same reading of the shared edge in both products.

For an ordinary lower bound, expand the density above as a mixture. Let $L=2\lambda+\lambda^2=9/16$. Choose $P,Q,P\triangle Q$ with probabilities $4/9,4/9,1/9$. Give that label to the ordinary receiver for free, even before the first contact. Conditional on the label, only its named parity is biased by $u=L$ under the alternative or by $u=0$ under the null. All unused links are independent fair signs. Tracing out the extra label recovers exactly the two hypotheses. Along the auxiliary path $0\le u\le L$, the ordinary Fisher information per configuration is bounded using $4\bar A/(1-u^2)$, with $\bar A=(8A_4+A_6)/9$. Here $A_j$ is the degree-$j$ ordinary coefficient of the [parity information bound](../04-comparators/parity-information.md). Given the labels, that proof adds the information budgets of independent configurations. Averaging their independent label records gives the stated weighted constant, including for interleaved strategies.

For success $2/3$, the final states must have trace distance at least $1/3$. At $d=16$, integrating the square root of the information bound gives

$$
N\ \ge\ \left\lceil\frac{\arcsin^2(1/3)}{\bar A\,\arcsin^2(9/16)}\right\rceil
=5{,}871 .
$$

The extra label is drawn independently by the source for each supplied configuration and has the same distribution under either hypothesis. A receiver that can inspect and discard arbitrarily many free labels before it is charged could select the better component. Using the larger coefficient $A_4$ alone still gives a lower bound of 5,229 configurations for that stronger comparison. The switch uses 119 link pairs. With complete seven-link scans the ordinary 5,871-configuration bound corresponds to 41,097 link pairs. If selective access to individual links is charged instead, that bound guarantees at least 5,871 visited pairs because each touched configuration costs at least one and the actual receiver receives no advance labels. Elapsed laboratory time and the cost of generating common private frames are separate quantities.

**A tighter bound from the full ordinary measurement model.** The weak-qubit simulation now gives a larger lower bound for this same 16-mode experiment. Along the linear interpolation between the null and alternative, the minimum alternative-to-null density ratio is $(1-\lambda)^2=9/16$. The only changed moments are two four-link parities of size $1/4$ and a six-link parity of size $1/16$. If $I_s$ is the degree-$s$ information of the simulated weak qubits at the uniform law, their tangent directions are orthogonal. The finite-law Bures bound therefore requires

$$
N\ge\left\lceil\frac{(1+3/4)^2\arcsin^2(1/3)}
{I_4/8+I_6/256}\right\rceil=\mathbf{23{,}311}.
$$

Here $I_4=0.0001213282512$ and $I_6=0.0000018104907$. The switched budget is still 17. The 5,871 result above has the independently checkable parity-mixture proof and applies with its extra classical disclosure. The 23,311 bound is for the original apparatus, in which that extra disclosure is absent. [Exact weak-qubit simulation and information metric](../04-comparators/weak-program-simulation.md)

## A passive optical realization of the finite comparison

There is a passive realization of the same comparison that replaces the random basis by a uniformly chosen hidden side rail. Each link controls the product of two binary entry phases on two rail-exchange devices. One switched photon reads that product. Admit up to **two distinguishable photons simultaneously through each cell** for either receiver. An ordinary receiver can use one photon as a route pilot while the other illuminates the side rails. Even granting the route and the second phase after the first encounter, the probability weight initially sensitive to the hidden entry phase is at most $2/d$. The complementary-purification proof therefore gives the same $A_j$ expression with $\Gamma_d=2/d$. This bound counts the pilot, permits arbitrary private memory and requires only forward single-visit access. [Passive two-photon comparison](../03-models/multiphoton-router-correlations.md)

For clarity, the passive proof supplies a purified overlap of at least $1-Nb_j(\Gamma)[1-\cos(\arcsin u-\arcsin u')]$ for nearby parity contrasts. Its infinitesimal limit gives $F_u\le4Nb_j(\Gamma)/(1-u^2)$. Dropping factors $(1-\Gamma)$ from the binomial tail gives $b_j(\Gamma)\le A_j(\Gamma)$, so the same mixture bound applies.

The 17-configuration switch test is unchanged. For 32, 64 and 128 hidden side rails, respectively, the corresponding ordinary lower bounds are **28, 118 and 484 complete configurations**. In particular the comparison at 64 rails permits the ordinary receiver twice as many photons as the switch actually needs. Independent route refresh at each link and an absent direct flux readout remain substantive assumptions. A bidirectional cell whose transpose can be used coherently in ordinary chronological order can remove this advantage. [Optical access and its exact reverse-path control](../03-models/passive-router.md)

## How much readout loss can the finite test tolerate?

Suppose the outcome on each observed link is independently erased with a visible flag. Let $\eta$ be its survival probability, and keep $v=0.90$ for a surviving measurement. Charge all configurations. Give each plaquette a score of $+1$ or $-1$ if all four of its links were read and a score of zero otherwise. Declare a nonzero interaction when the sum of the scores across both plaquettes and all configurations is at least three.

| Per-link survival | Configurations sufficient | Correct under zero interaction | Correct under finite interaction |
|---:|---:|---:|---:|
| 90% | 23 | 67.523% | 67.395% |
| 80% | 36 | 67.766% | 66.708% |
| 70% | 62 | 67.721% | 66.870% |
| 60% | 115 | 67.729% | 66.861% |

Both plaquettes survive together with probability $\eta^7$, only one survives with probability $2(\eta^4-\eta^7)$, and otherwise the observation scores zero. Given two surviving plaquettes use the joint law above. Given one, its mean is $m=\lambda v^4$. Convolving this five-valued single-configuration score gives the table, which uses every attempted trial. At **70% survival**, 62 switched configurations suffice against a lower bound of 118 for the *lossless* ordinary receiver at 64 side modes. Loss that identifies the order or the underlying link sign requires its own model. Independent erasure also changes the local information contributed by one plaquette from $v^8$ to $\eta^4 v^8$: the location of a lost readout is known.

## Local precision across the lattice

On any finite set of sites or links let $\mathcal E$ be a list of distinct nonempty interaction supports. For weights $w_e$, the Gibbs law is proportional to $\exp(K\sum_{e\in\mathcal E} w_e\chi_e)$. At $K=0$ all microscopic signs are independent and fair. Its score, the derivative of the log likelihood, is exactly $\sum_e w_e\chi_e$. Each observed switch bit $Y_i$ is the true sign with independent visibility $v_i$. For a given readout, its score is the conditional mean of the microscopic score. Independence at zero coupling gives

$$
\partial_K\log p_K(Y)\big|_0=\sum_e w_e \left(\prod_{i\in e}v_i\right)\chi_e(Y),
\qquad
F_{\rm sw}(0)=\sum_e w_e^2\prod_{i\in e}v_i^2.
$$

Distinct parity functions are orthogonal at the uniform law even when they share links. With each edge coupling considered an independent parameter, all off-diagonal information entries are zero. The same readout measures every interaction. For example, near zero field the per-configuration estimator $\chi_e(Y)/\prod_{i\in e}v_i$ has locally unit slope for its own coupling, zero slope for other distinct couplings and the inverse information variance.

Partition the interactions into $C$ classes whose supports within each class are disjoint. Fix *any* ordinary receiver and final measurement. At $K=0$ its probability derivative is the sum of the derivatives obtained by turning on one class at a time. Each class-only experiment has exactly the same base output distribution and factorizes physically into independent biased parity specimens at contrasts $\tanh(Kw_e)$. Its Fisher information obeys $F_c\le4\sum_{e\in c} w_e^2 A_{|e|}$. This permits arbitrary interleaving of all ports, including the other fair sites. Applying Cauchy–Schwarz to the derivatives at each possible output,

$$
F_{\rm ord}(0)\ \le\ \left(\sum_c\sqrt{F_c}\right)^2
\ \le\ 4C\sum_e w_e^2 A_{|e|}.
$$

This single-parameter inequality holds for every vector $w$, hence it also bounds the information matrix for learning the couplings jointly. The dimension power is attainable: randomly select one class, retain the class label, and apply the explicit ordinary parity measurement on its disjoint supports. At zero coupling those records are independent. Their marginal score directions for different selected supports are orthogonal and contribute at least their sum to the Fisher information. Unselected interactions cannot change the derivative of a selected support's *full parity* readout, since its likelihood depends microscopically only on that parity. Averaging the choices loses a factor at most $C$. For fixed interaction degree $r$ and bounded overlap, the optimal ordinary information therefore scales as $d^{-2\lceil r/2\rceil}\sum_e w_e^2$.

For a chain of consecutive four-spin terms, four classes suffice. For a square tiling with spins on links, two checkerboard classes suffice with open boundaries or even periodic lengths. At $d=16$, $v=0.90$, $A_4=0.00006189031$. **On the square lattice the information ratio at zero coupling is at least 869.4.** On the overlapping four-spin chain it is at least 434.7. These are local precision ratios for the specified readout and ideal ordinary upper bound. The 17-versus-5,871 result above is a separate finite-confidence comparison at nonzero coupling. [Equilibrium chain and its power spectrum](multispin-chain.md)

The same weak-qubit simulator improves the local square-lattice and chain ratios to **at least 3,547.95** at $d=16$, $v=0.90$. Its ordinary upper bound is $I_4\sum_e w_e^2$ even when all four-spin supports overlap. This refinement and the finite confidence bound apply to the scrambled Weyl model. The passive optical comparisons above have their own two-photon proof.

## What laboratory evidence would establish

The product around a square is the elementary magnetic flux observable in a $\mathbb Z_2$ lattice gauge model. A recent hybrid qubit–oscillator experiment measured Aharonov–Bohm interference in a $\mathbb Z_2$ loop, and a superconducting-processor preprint studied a two-dimensional model with an explicit plaquette interaction. These motivate a flux-sensitive measurement. The calculation here is for a **diagonal, classical thermal link field** observed through specified pairs of hidden gates. Neither experiment supplies evidence that its physical readout has this restriction. The central experimental issue is whether a weakly accessible sample can control two coherent scattering operations without revealing a direct link or loop readout to the ordinary receiver. [Wegner on Ising lattice gauge models](https://arxiv.org/abs/1411.5815) · [Hybrid loop experiment](https://doi.org/10.1038/s41567-026-03400-6) · [Two-dimensional plaquette simulation](https://arxiv.org/abs/2611.14484)

The check enumerates all 128 link configurations and 128 readouts with rational arithmetic, verifies the local score for unequal signed couplings, and convolves the exact distribution of all 34 observed plaquettes. [Reproducible check](check_interaction_map.py)
