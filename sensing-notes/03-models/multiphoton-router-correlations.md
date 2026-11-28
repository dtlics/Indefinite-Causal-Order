# Measuring a four-time correlation with a nine-mode optical router

Two sources can have identical one-, two- and three-time statistics while producing opposite four-time parities. In a forward-only router with eight hidden side modes and one hub, **one switched four-time block succeeds with probability 82.805%** at independent 90% visibility per time. Any fixed-order receiver needs **at least two blocks** for 80% success, even with two distinguishable photons simultaneously available at each cell. At 16 and 32 side modes the lower bounds rise to four and eleven blocks. These are predictions for a specified optical interface. A natural specimen producing the shared hidden route remains an experimental question. [Physical candidates and commissioning](transient-atom-router.md)

## What the source supplies

In each known block of $r$ times, draw signs with probability $2^{-r}(1+\lambda\prod_i z_i)$. Each proper subset consists of independent fair signs. At time $i$ there are two named cells, each available once in its forward direction. A new uniform $j\in\{1,\ldots,d\}$ is shared within this pair and independent between times. The two cells swap mode $0$ and $j$. They multiply light entering on $j$ by signs $x,y\in\{-1,+1\}$, where $xy=z_i$ and either sign alone is a fresh fair mask. All other modes pass through. Both possible orders must see the same specimen. If $j$ or a relevant field sign is visible before first contact, the model changes. [Single-pair model](passive-router.md)

The common resource cap is **at most two single photons simultaneously through each cell**. It permits arbitrary entanglement of those photons with memory, arbitrary joint readout, both named first-port choices, and classical adaptive schedules. The cell applies the same linear mode transformation to both photons; a second photon arriving after a first is measured within the same nominal exposure would be an extra visit. A switch needs only one hub photon. Each order returns it to the hub with the phase of the second cell, yielding $z_i$ on the control. Independent readout errors with signed visibility $v$ give a block product of mean $\lambda v^r$. At $\lambda=\pm1$ a single majority-class decision from the product succeeds with $(1+v^r)/2$ under either class. The parity measures a specified temporal correlation or cumulant at known lags. Conventional experiments have measured higher-order spin-noise correlations directly when the source exposes a simpler readout. [Atomic spin-noise experiment](https://arxiv.org/abs/1512.08817)

## What two ordinary photons can recover

On the first cell, send a hub locator photon and a distinguishable photon in a uniform superposition of the side modes **simultaneously**. The locator exits on $j$. The other output is

$$
\frac{x|0\rangle+\sum_{k\ne j}|k\rangle}{\sqrt d}.
$$

Store that photon. With $j$ now measured, a known unitary encodes the normalized spectator sum as logical zero and the hub as logical one. Query the second cell with $(|0\rangle+|j\rangle)/\sqrt2$. Its two possible outputs $(|j\rangle+y|0\rangle)/\sqrt2$ are orthogonal, so read $y$ exactly. Apply the known sign $y$ to logical one of the stored photon. It now holds

$$
|\psi_z\rangle=\sqrt{1-t}|0_L\rangle+z\sqrt t|1_L\rangle,\qquad t=1/d.
$$

For each fixed source-sign string, the resulting program factors from all the $j,y$ records: their joint law is independent of that string, and every conditional corrected program is the same. The receiver can discard the records without dephasing the sensing output. This scheme needs storage and a site-dependent second input before the specimen expires. It uses no second look at the first cell.

There is an exact receiver for the block parity. On all $r$ programs together, measure which unordered pair of complementary bit strings $\{b,\bar b\}$ occurred, without resolving its two members. For $p_b=t^{|b|}(1-t)^{r-|b|}$ the surviving amplitudes are proportional to $\sqrt{p_b}$ and $(\prod_i z_i)\sqrt{p_{\bar b}}$, up to a common sign. Attenuate the larger amplitude to match the smaller, recording failure as an outcome. On success a measurement in the sum/difference basis gives the true parity. Define

$$
b_r(p)=\Pr[\operatorname{Bin}(r,p)>r/2]
 +\tfrac12{\bf1}_{r\ {\rm even}}\Pr[\operatorname{Bin}(r,p)=r/2].
$$

Adding $2\min(p_b,p_{\bar b})$ over the pairs gives the success probability $2b_r(1/d)$ per launched block. Its flag is independent of the source parity. For odd $r$ the central strings have different excitation counts and require attenuation; treating them as already balanced gives the wrong dimension power. The measured Fisher information for $|\lambda|<1$ is exactly $2b_r(1/d)/(1-\lambda^2)$. Thus comparing zero with a small nonzero $\lambda$ at fixed error takes $O_r(d^{\lceil r/2\rceil}/\lambda^2)$ ordinary blocks, counting every failed herald.

## Why arbitrary coherent memory cannot improve the power of dimension

Strengthen the ordinary receiver by revealing $j$ and the sign of the other named cell **after the first inputs have entered**. The other cell is then known and can be simulated. Correct the first cell's exchange and known sign using those flags. What remains is $Q_j+zH_j$, where $H_j$ projects onto an **odd** number of photons in side mode $j$ and $Q_j=I-H_j$. Two photons in the same side acquire the squared sign and carry no odd event. Whichever named cell is entered first, the other sign is an independent fair mask at that point.

Let $C$ and $E$ be the even and odd maps, respectively, with amplitudes $Q_j/\sqrt d,H_j/\sqrt d$ and public and private copies of the same $j$. They obey

$$
C^\dagger E=0,\qquad C^\dagger C+E^\dagger E=I,\qquad
R=E^\dagger E=d^{-1}\sum_jH_j\preceq \Gamma I,\qquad
\Gamma=\min(2/d,1).
$$

The last bound holds on any entangled input because $\sum_jH_j\le\sum_j n_j\le2I$. Each genuinely fresh first contact obeys this bound even conditional on earlier choices.

For a direct information bound, keep a private register of the even/odd choices at the first $r-1$ contacts in the block. This purifies the independent fair signs: averaging a sign leaves $C\rho C^\dagger+E\rho E^\dagger$. On the final contact denote by $s$ the full word of even/odd choices. Keep the private label $\{s,\bar s\}$, and attach the state $|0\rangle$ to the lighter word and $|u_\lambda\rangle=\lambda|0\rangle+\sqrt{1-\lambda^2}|1\rangle$ to the heavier. At equal weight designate the word ending in one as heavier. This last map is an isometry. Within a complementary pair, the two last choices are $C,E$ and $C^\dagger E=0$. Tracing the private registers preserves each diagonal and multiplies exactly the complementary cross terms by $\lambda$. Those are precisely the surviving moments of the specified sign law.

For parameters $\lambda,\mu$ the two final isometries have cross product $I-(1-a)K$, with $a=\lambda\mu+\sqrt{(1-\lambda^2)(1-\mu^2)}$ and $K$ the effect of the designated heavier word. Its probability is at most $b_r(\Gamma)$ for $\Gamma\le1/2$. Before the final contact the private history bits are stored without further action. Their next odd event has conditional probability at most $\Gamma$. A coupling with independent uniform random numbers therefore bounds the probability of any increasing event by its probability for independent Bernoulli($\Gamma$) bits. The heavier-word event, including its tie rule, is increasing.

Calls in different blocks may interleave. At a given block's completion the absolute change in the two global purifications' overlap is at most $(1-a)\sqrt{\langle K\rangle_\lambda\langle K\rangle_\mu}$ by Cauchy–Schwarz. Prior to completion, other operations cannot act on its private history. For an adaptive classical schedule, sum over its disjoint completion times and apply Cauchy–Schwarz to their probabilities. Charge all $N$ fresh blocks opened, including abandoned trials; one cannot condition the cost on completing a favorable history. The final overlap is at least $\max(0,1-N(1-a)b_r(\Gamma))$. Because $1-\sqrt{1-\lambda^2}$ lies between $\lambda^2/2$ and $\lambda^2$, the cost of distinguishing $0$ from $\lambda$ at fixed error is

$$
N_{\rm ordinary}=\Theta_r(d^{\lceil r/2\rceil}/\lambda^2),\qquad
N_{\rm switch}=\Theta_{r,v}(1/\lambda^2)
$$

for fixed $r$ and fixed positive visibility. For the switched lower bound even a perfect observer of the source obtains just one biased parity bit per block. These dimension exponents refer to the single shared hidden index at each time and the hard simultaneous photon cap. They do not assert a growing-order advantage at constant visibility without paying the factor $v^{2r}$ in readout information.

## Finite four-time comparison

A second, simple bound is stronger for the numbers in the opening paragraph. For $\Gamma=2/d\le1/2$, put $q=2\sqrt{\Gamma(1-\Gamma)}$, $a=\sqrt{\Gamma/(1-\Gamma)}$. A signed ordinary instrument with maps $(\sqrt a\,C\pm E/\sqrt a)/\sqrt{2q}$ has total effect $[a(I-R)+R/a]/q\le I$. Split its unused probability into fair positive and negative outcomes. The two subchannels' difference is the half-difference of the two ordinary sign channels divided by $q$. For an $r$-fold parity contrast, multiplying its $r$ outcome signs bounds the output trace distance between $\lambda=\pm1$ by $q^r$ per block. Replacing one block at a time gives $\min(1,Nq^r)$ for $N$ opened blocks even with interleaved memory. An 80% equal-prior binary decision requires trace distance at least 0.6.

| Side modes $d$ | Optical modes including hub | Switched blocks for 80%, $v=0.9$ | Ordinary blocks required, at least $\lceil0.6/q^4\rceil$ |
|---:|---:|---:|---:|
| 8 | 9 | 1 | 2 |
| 16 | 17 | 1 | 4 |
| 32 | 33 | 1 | 11 |

The source must offer both order schedules over the same frozen local signs and route, followed by independent fresh specimens. A bidirectional reciprocal implementation can close the gap completely: in the same chronological cell order, one arm traversing both cells forward returns the hub with phase $y$, the other traversing each backward returns it with phase $x$. That receiver reads every parity with one photon. A parallel bright pilot, previously known site or direct atomic sign record may also remove the restriction. Charge the extra locator, actual absorption, active routing latency, storage time, failures and any accessible calibration photons to the corresponding apparatus. [Reciprocal circuit and sample checks](transient-atom-router.md) · [Reproduction script](check_multiphoton_router_correlations.py)
