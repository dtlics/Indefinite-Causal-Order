# A fourth-order noise signal with a matching ordinary receiver

Two noise sources can have exactly the same mean, power spectrum and every three-time marginal, yet differ in whether four microscopic kicks tend to have positive product. In a model where each kick reaches the observer through two scrambled gates, seven four-bin blocks at 90% switch visibility suffice to tell the sources apart. An ideal adaptive ordinary receiver needs at least **15,838 four-bin blocks** for two-thirds success at dimension 16. Both sides receive the same two forward gate visits per bin. This comparison is a prediction for engineered access to a noise source.

The power of dimension in that four-time lower bound is attainable. More generally, for every fixed order $r$, the best definite-order receiver takes $\Theta_r(d^{2\lceil r/2\rceil}/\lambda^2)$ independent blocks to distinguish contrast $\lambda$ from zero. At fixed positive visibility, the switch takes $\Theta_{r,v}(1/\lambda^2)$ and can measure its control immediately after each encounter. The ordinary construction below needs coherent memory for the $r$ outputs within a block.

## What physically distinguishes the sources?

Draw independent blocks of $r$ signs with law

$$
p_\lambda(z_1,\ldots,z_r)=2^{-r}(1+\lambda z_1\cdots z_r),\qquad -1\leq\lambda\leq1 .
$$

Summing over any missing sign kills the second term. All proper subsets are therefore independent unbiased signs, while the full product has mean $\lambda$. At $r=4$ this moment also equals the connected fourth cumulant for the four distinct slots. The block origin and repeat schedule are known. This example tests one specified four-time correlation. Mapping an unknown trispectrum over many lags is a further acquisition task.

Each slot supplies one forward use of each of two $d$-dimensional unitaries with $AB=i z BA$. A common, private Haar-random basis rotates the two gates, independently in each slot. For example, for $d$ divisible by four, use the clock $Z$ and the two shifts $X^{\pm d/4}$, then conjugate both by the same random unitary. Within a switch the two orders act identically on the sensing target up to the sign-dependent phase. A calibrated binary control readout returns $Y$ with $\mathbb E[Y|z]=v z$. With independent readout errors, $\mathbb E[\prod_iY_i]=\lambda v^r$.

For $r=4$, $v=0.90$, test $\lambda=0$ versus $\lambda=1$. Record seven blocks and declare a correlated source when at least five block products are positive. Under independent noise the correct-decision probability is **77.34375%**. Under the correlated source it is **89.66527%**. This is 28 switched pairs, with no requirement to store a qubit between times. Increasing $r$ at fixed imperfect visibility costs signal contrast as $v^r$.

## What an adaptive ordinary receiver can extract

Write $W_+$ and $W_-$ for the two averaged single-slot processes, $\bar W=(W_++W_-)/2$ and $H=(W_+-W_-)/2$. The complete block process is

$$
\bar W^{\otimes r}+\lambda H^{\otimes r}.
$$

For a single slot, $q=\|H\|_{\rm strat}$ is the maximum output trace distance between the two signs over all definite-order testers. It includes ancillary systems, an arbitrary operation between contacts and a final measurement. Either chronological order obeys the conjugate-phase bound

$$
q\le q_d=\min\!\left(1,\frac{4d(d+1)+d^2\sqrt{d^2-1}}{(d^2-1)(d^2-4)}\right)=O(1/d).
$$

The single-slot bound comes from the two possible conjugate phases of the scrambled gates and the fourth Haar moment. An explicit ordinary circuit gives $q\ge 1/d$. [One-slot derivation](../supporting/phase-precision/twirl.tex)

To carry the bound through an interleaved experiment, consider the chosen first port of a slot. The strategy-norm dual gives a normalized two-step strategy $R$ with $-q_dR\preceq H\preceq q_dR$. Thus $(R+H/q_d)/2$ and $(R-H/q_d)/2$ are the two outcomes of a physical instrument. Their sum is $R$ and their signed difference is $H/q_d$. Choose the instrument when the receiver first opens each marked slot, in the order it actually selected. Carry its flag privately until the end. This construction applies when the receiver chooses first ports classically, including a choice controlled by its previous measurement results. [Gutoski, Theorem 3](https://arxiv.org/pdf/1008.4636)

Replace all $r$ marked slots by these instruments and weight the output by the product of their flags. The resulting signed operator has trace norm at most one, since the positive, unweighted outcome states have total trace one. Linearity gives the factor $q_d^r$ for $H^{\otimes r}$. The receiver may interleave unfinished slots and keep quantum memory. In a hybrid changing one whole block at a time, other blocks have genuine physical distributions and can be run as sampled. After $N$ complete blocks the output trace distance is at most

$$
\min(1,\ N|\lambda_1-\lambda_0|q_d^r/2).
$$

At $d=16$, $q_d=0.080547653$. Two-thirds equal-prior success requires trace distance at least $1/3$, hence at least **15,838 blocks**, or **63,352 chronological gate pairs** when all four time bins elapse for each block. If a receiver can skip arbitrarily between blocks and is charged only for individual pairs it elects to probe, the same argument certifies at least 15,838 paid pairs, counting at least one per touched block. The randomizing apparatus, multiple modes, synchronized source and cycle time carry their own hardware costs.

## A chronological receiver attaining the dimension scaling

A fixed-order gate-teleportation circuit turns a slot of sign $z$ into one qubit. On failure reset it to its ground state and count the attempted slot. With equal initial branch weights its state is

$$
\rho_z=D+zcX,\qquad D=\mathrm{diag}(1-\tau,\tau),\quad
\tau=\frac1{2d^2},\quad c=\frac1{2d}.
$$

The sign-independent part comes from the Bell projection and reset. The off-diagonal sign comes from interference between an ordinary $BA$ branch and a stored $A$ gate that acts after $B$ when the Bell projection succeeds. The normalization and one-use circuit hold for each common basis. [Fixed-order circuit](../supporting/learning/ordinary-power.tex)

Averaging the $r$ output qubits gives $D^{\otimes r}+\lambda c^r X^{\otimes r}$. For even $r$ project onto the strings with exactly $r/2$ excited qubits. They occur with probability

$$
p_e={r\choose r/2}[\tau(1-\tau)]^{r/2}.
$$

Bitwise complementation preserves this sector. Measure $X^{\otimes r}$ there, equivalently interfering each string with its complement. All sector diagonals are equal. The conditional mean is

$$
\lambda\left[\frac{c}{\sqrt{\tau(1-\tau)}}\right]^r
\longrightarrow \lambda 2^{-r/2}.
$$

At fixed even $r$ and signal contrast, a constant number of accepted events suffices for constant confidence. Counting unsuccessful events gives $O_r(d^r)$ blocks. At $d=16,r=4$ just **0.00228%** of blocks enter this sector. Their conditional contrast for $\lambda=1$ is about 0.251. The protocol matches the *power of dimension*. It does not approach the finite lower bound with the same constant.

For odd $r$, retain both central excitation sectors and interfere complementary strings. They occur with probability of order $d^{-(r-1)}$ and their conditional contrast is of order $|\lambda|/d$. This gives $O_r(d^{r+1}/\lambda^2)$ blocks. For even $r$, the corresponding cost is $O_r(d^r/\lambda^2)$. Finite shot caps follow by binomial concentration for the acceptance count and a bounded-variable test for the accepted results.

A stronger lower bound accounts for both the odd order and weak contrast. Choose single-slot purifications of the two signs so that the squared norm of their half-difference is a rare outcome with ordinary probability bounded by $\Gamma_d=O(d^{-2})$. The needed gauge also has vanishing output partial traces for the cross term. Pair each tensor-product purification with its bitwise complement. In each pair the component bearing the derivative of $\lambda$ has at least $\lceil r/2\rceil$ rare factors. Positivity and the single-slot bound control its probability even when the visits are interleaved. The vanishing traces eliminate cross terms between distinct differentiated blocks. Integration of the resulting Fisher-information bound gives $N=\Omega_r(d^{2\lceil r/2\rceil}/\arcsin^2|\lambda|)$ for constant decision error. Since $|\lambda|\le\arcsin|\lambda|\le\pi|\lambda|/2$, this proves the matching order against all ordinary receivers. The source signs themselves provide at most one Bernoulli parity sample per block, yielding the matching weak-contrast power for the switched receiver as well. [Full information bound, gauges and finite constants](../04-comparators/parity-information.md)

## Relation to laboratory noise spectroscopy

Higher-order field correlations are experimentally meaningful. Optical spin-noise measurements have resolved a fourth cumulant in an atomic system, and a superconducting qubit experiment reconstructed a bispectrum of engineered dephasing noise. Conventional control can also interrogate the trispectrum of a random telegraph fluctuator in an established theoretical model. For any apparatus that already exposes each sign directly at sufficient sensitivity, the ordinary receiver can multiply those readings just as the switch does. The separation derived here requires the hidden two-gate transduction mechanism, a private common basis within each pair, and new independent frames between slots. An open experimental question is which spin or optical device naturally supplies this access. [Atomic spin experiment](https://arxiv.org/abs/1512.08817) · [Superconducting qubit experiment](https://www.nature.com/articles/s41467-019-11699-4) · [Random telegraph trispectrum](https://doi.org/10.1103/PhysRevB.100.161302)

The accompanying standard-library script enumerates hidden signs and output matrix elements through order six, checks the balanced-sector measurement and reproduces both finite decision probabilities. [Numerical check](check_parity_receiver.py)
