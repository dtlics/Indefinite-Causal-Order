# Finding one mismatched pump line with a global quantum switch

An ideal switch between two 64-line parametric amplifiers can identify a single mismatched spectral line, or report that all lines match, with **at least 95% success in 35 packets**. Each packet returns one order bit and 64 idler counts. A negative order bit alone detects the presence of a mismatch within **six** ideal packets at the same confidence. A chronological receiver with the same compulsory first interaction needs **at least 831 packets**, even if given the candidate line and direction of its phase offset beforehand. These are model predictions for a thermally seeded, phase-stable instrument. One broadband packet visits all 64 lines twice.

## Instrument and single-packet measurement

The first array contains $M$ two-mode squeezers of power gain $G=\cosh^2 r>1$ with pump phases $\Phi_j$. The second array has phases $\Phi_j+\delta_j$. The offsets $\Phi_j$ are independently uniform across lines and fresh packets, and held fixed across the two orders within each packet. All $\delta_j=\pi$ under the null. Otherwise one fixed line $h$ has $\delta_h=\pi\pm\epsilon$. Each signal enters in vacuum and each idler independently in a private thermal state of mean $n$. A single control orders the two entire arrays. Both receivers use these initial modes and have no separate pump-phase record or coherent bypass of the first array. The pump phases, storage and return modes must implement the same two operations in both histories. Two-mode microwave pair generation has experimental precedent; the coherently routed broadband apparatus here is proposed. [Microwave pair-source experiment](https://arxiv.org/abs/1204.0732) · [Single-line derivation and access assumptions](../../03-models/pump-phase-chirality.md)

Write $z=4G(G-1)\sin^2(\epsilon/2)$ and $\psi=|\arg[G-(G-1)e^{i\epsilon}]|$. On unmarked lines the second squeezer exactly inverts the first in either order. On the marked line the two orders have the same pair-generation probabilities. Conditional on the outgoing idler occupation $m_h$, their relative phase is $\pm2\psi(m_h+1)$. Indeed the coefficient for $k$ signal photons from $|0,n_0\rangle$ contains $(u^*)^{-(n_0+k+1)}$ in one order and $u^{-(n_0+k+1)}$ in the other, where $u=G-(G-1)e^{\pm i\epsilon}$ and $n_0+k=m_h$. Averaging over the thermal input gives a geometric law of mean $\mu=n+(n+1)z$ for $m_h$. The other idlers retain independent geometric laws of mean $n$.

The switch's $X$ outcome, recorded as $\pm1$, has conditional mean $f_h(m)=\cos[2\psi(m_h+1)]$. Under the null $X=+1$ deterministically. Both signs of the mismatch give the same likelihood, so this readout identifies its presence and location. A separate order-$Y$ read on fresh packets can distinguish its sign once the line is known. To locate the line, compare the recorded bit to the prediction from each idler in the same packet. The marked idler count predicts that bit across repetitions. All other idlers are independent of it.

## Finite efficiency and confidence

Let $\xi$ be the independent per-photon idler detection probability, $v$ the global order visibility, and $\eta$ the independent probability that the entire packet is read. An unread packet returns one erasure flag and counts against the budget. For a line with pre-detection mean $\mu$, the recorded count $\ell$ is geometric with mean $\xi\mu$. Given $\ell$, the missed count $j=m-\ell$ has mass $\binom{j+\ell}{j}(1-b)^{\ell+1}b^j$, where $b=(1-\xi)\mu/(1+\mu)$. Thus the measured binary mean for the marked line is $vf(\ell)$, with

$$
f(\ell)=\operatorname{Re}\!\left\{\left[\frac{e^{2i\psi}(1-b)}{1-be^{2i\psi}}\right]^{\ell+1}\right\}.
$$

Here the real part is taken **after** raising the complex number to the indicated power. Under the null the mean is $v$. The verifier uses maximum likelihood on the full record, including the small change in the marked count distribution. For $s=\pm1$, put $q_s(\ell)=[1+s v f(\ell)]/2$, $q_s^0=(1+s v)/2$, and let $P_0,P_1$ be the geometric laws of means $\xi n,\xi\mu$. Define $A_s=\sum_\ell\sqrt{P_0(\ell)P_1(\ell)q_s(\ell)}$. The single-packet probability affinities for null versus a marked line and for two different marked lines are respectively

$$
C_0=1-\eta+\eta\sum_s\sqrt{q_s^0} A_s,
\qquad C_1=1-\eta+\eta\sum_s A_s^2.
$$

The second expression follows by exchanging which of two independent idlers predicts the same order bit. For each competing label, the probability its likelihood exceeds or ties the true label's likelihood is at most its $T$-packet affinity. A union bound gives worst-case error at most $\max\{M C_0^T,\ C_0^T+(M-1)C_1^T\}$. For $n=1000$, $G=2$, $\epsilon=0.001$ radians and $M=64$, the sufficient budgets are

| Idler efficiency $\xi$ | Global visibility $v$ | Packet readout $\eta$ | Packets | Worst-case error bound |
|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 35 | 0.04261 |
| 0.80 | 0.95 | 0.90 | 49 | 0.04894 |
| 0.01 | 0.90 | 0.80 | 102 | 0.04774 |

For presence alone, the ideal classical rule “report a mismatch upon the first negative $X$” has zero false alarms. The negative probability on a marked packet is 0.4002801 in the example. Six packets give miss probability 0.04653 for every possible location and either sign. With imperfect contrast the null also produces negative outcomes, so the likelihood must include that background.

For fixed $G$ and $n\epsilon\to\kappa>0$, $2n\psi\to 2(G-1)\kappa$. Even if $\xi n\to L>0$ stays finite, the complex base inside $f$ tends to $(1+L)/[1+L-2i(G-1)\kappa]$. Its real powers vary with the observed count, which has limiting mean $L$. With fixed positive $v,\eta$, the affinities therefore stay below one and $O(\log M)$ packets suffice. If instead $\xi n\to0$, two candidate marked locations give identical probabilities on records where both candidate idler counts are zero. Their single-packet trace distance for this classical readout is at most $\eta\xi(n+\mu)$, and locating the mark may then take many more packets.

## Chronological comparison and physical cost

Already consider null versus one known line with a known sign of mismatch. Disclose the complete second-array pump phases and the incoming idler occupations immediately after the first compulsory visit. These records have the same law under both hypotheses, for either chronological order. All unmarked lines can be supplied by the simulator. Conditional on the active input idler number $n_0$, the two possible first-array pure outputs there have overlap magnitude $(1+z)^{-(n_0+1)/2}$. The receiver can now simulate the entire second array and any intervening measurement or control. For each disclosed record either initial order gives a pair of pure states with the same overlap magnitude, so the same binary-state experiment suffices even when the order is selected classically using earlier packets. The one-packet root fidelity is

$$
F=[1+(n+1)(\sqrt{1+z}-1)]^{-1}.
$$

For $n\epsilon\to\kappa$ this implies an $\Omega(n)$ chronological packet lower bound. For the finite example one can retain the disclosed counts in the calculation. With $T$ packets the conditional squared overlap is $Q=(1+z)^{-(T+\sum_{i=1}^T n_i)}$. The equal-prior error even in the strengthened experiment is $\mathbb E[(1-\sqrt{1-Q})/2]$. Evaluating the geometric moments gives error 0.05004896 at 830 packets, hence the **831-packet minimum** for the original receiver. This lower bound permits arbitrary quantum memory and perfect output detection. It requires the private, independent pump phases and the stipulated input before the first interaction.

An ordinary receiver also has a matching scaling for the full array. Send the prescribed inputs through both arrays in fixed order and count signal photons on each line. The null always returns vacuum. A marked line has a geometric signal count of mean $(n+1)z$, and a nonzero count identifies it without error. Report null at the deadline if every count was zero. **1,498 packets** suffice for at most 5% worst-case error in the example using ideal signal counters. This direct method costs $O(n)$ packets independently of $M$. For sufficiently large arrays it can be preferable to learning a location through the one global order bit. [Standard-library verification of the forward bound, signal counts and switched likelihood](check_broadband_pump_search.py)

## How many packets can location require?

Even ideal readout of every native switch output cannot improve the location scaling beyond $\Theta(\min\{\log M,n\})$ when $n\epsilon\to\kappa>0$ at fixed gain and confidence. For the lower bound, choose a marked line $H$ uniformly, reveal the mismatch sign, and permit arbitrary entangled order inputs and processing **between** the native switches. Averaging each independent pump origin makes the output modes diagonal in their photon counts $Y$: different outgoing signal occupations acquire different pump phases, and different incoming idler occupations were already incoherent. Given the counts, the order bit undergoes a diagonal phase operation. The count distribution is independent of the incoming order qubit.

Every signal output is vacuum with probability $g=1/[1+(n+1)z]$. On this event the joint probability of idler tag $m$ and vacuum is $P_{\rm null}(m)(1+z)^{-(m_H+1)}$, at most $P_{\rm null}(m)/(1+z)$. Let $\Delta_Z$ dephase the order qubit in its route basis and write $\operatorname{Ad}_U(\rho)=U\rho U^\dagger$. For any count-conditioned diagonal phase $U$, $2\Delta_Z-\operatorname{Ad}_U=\operatorname{Ad}_{ZU}$ is completely positive. Thus the entire trace-decreasing vacuum-signal operation is bounded in completely positive order by $2/(1+z)$ times a common channel that emits null tags and dephases the order qubit. This argument includes any untouched quantum memory.

After $T$ packets the all-vacuum event has probability $g^T$. Its correctly identified mass, averaged over marked locations, is at most $[2/(1+z)]^T/M$: the same normalized label-independent output bounds each candidate's substate, and the outcome operators for the candidate labels sum to at most the identity. Hence the location error satisfies

$$e_T\ \ge\ \max\!\left\{0,\ g^T-\frac{[2/(1+z)]^T}{M}\right\}.$$

In the 64-line example the bound gives $e_5\ge0.49005$, so even ideal collective processing requires at least **six packets** to locate the mark with 95% confidence. For $n\epsilon\to\kappa>0$, $g=1-\Theta(1/n)$. Taking $T$ smaller than a sufficiently small constant times $\min\{\log M,n\}$ forces the error to exceed 5%. The logarithmic upper bound uses the idlers and order bit, and the $O(n)$ alternative uses signal counts alone. This converse covers the specified global switch with fixed native inputs. Extra operations inside the product arrays would modify its output channel.

## Array resources

One broadband packet uses $2M$ local squeezer contacts, $M$ pairs of modes, and $Mn$ mean input idler photons. The first array creates another $M(G-1)(n+1)$ pairs on average before the second array. At the operating point in the table, 64 idlers carry 64,000 mean input photons on every attempt. The decoder needs parallel, calibrated, number-resolving measurements at the chosen efficiency. If each of $M$ lines independently leaves an unobserved order record of overlap $v_{\rm line}$, the global visibility is $v_{\rm line}^{M}$. The contrast-based location cost can then grow as $O(\log M/v_{\rm line}^{2M})$. Keeping the contrast bounded below requires $1-v_{\rm line}=O(1/M)$ for comparable lines. The packet counts use the full array illumination, detector bandwidth and coherent routing on every attempt.

The physical modes here are independently populated and separately detected. A coherently addressed pump acting on shared output modes offers another experiment: an ordinary intermediate signal count can write a usable relative phase directly onto an unknown quantum input. The broadband location readout supplies a classical index. [Forward oracle on coherent address data](../../05-oracles/relative-pump-oracle.md)
