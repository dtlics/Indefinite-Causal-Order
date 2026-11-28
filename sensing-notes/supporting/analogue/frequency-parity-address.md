# Can one odd-loss event identify its frequency?

Consider $K$ independent signal–partner pairs. A source squeezes every pair identically and attenuates the signal arm in one unknown band $h$. A second contact applies joint photon-number parity to any coherently addressed subset of bands. The label stays fixed across fresh specimens. Let $\ell$ be the probability that an odd number of photons is lost in the marked band, and $q$ the probability of odd **initial joint parity** in one band.

For fixed target success, say $2/3$, the number of raw switched specimens with noiseless order readout is

$$
\boxed{\quad
N=\Theta\!\left(\frac{1}{\ell}\max\left\{1,\frac{\log K}{1+\log(1/q)}\right\}\right),\quad K\ge2 .
}
$$

At $q=0$ interpret the logarithmic fraction as zero. The bound allows arbitrary entangled addresses, quantum memory, heralding and collective measurements in a fixed raw budget. At fixed positive temperature, an unbounded number of candidate bands costs logarithmically many odd-loss events. A mixed bath with $q=K^{-\alpha}$, $\alpha>0$ fixed, already allows localization in $O((1+1/\alpha)/\ell)$ specimens. The cost counts one parallel multi-band specimen per attempt. Preparing all $K$ mode pairs and programming their parities is a separate physical resource.

## The channel supplied by the specimen

Write $z_j$ for the initial joint parity bit in band $j$, $b=0,1$ for the order, and $x\in\{0,1\}^K$ for the addressed subset. The two-mode squeezer creates and annihilates photons in pairs and therefore commutes with joint parity. The Kraus operator removing $k$ photons in the marked signal arm commutes or anticommutes with that parity according to $L=k\bmod2$. Conditional on $z,L$, the exposed channel is exactly the phase gate

$$
|x,b\rangle\longmapsto(-1)^{z\cdot x+b Lx_h}|x,b\rangle.
$$

The initial thermal density matrix splits into independent parity sectors. Within a sector, the final specimen and loss-environment state in either order agree up to this phase on each loss-number branch. Tracing those inaccessible systems gives a classical mixture of the gates above. One must keep the joint law of $z_h,L$. The other $z_j$ are independent of that pair. This extends the finite-spin mask calculation to a stochastic bosonic parity change. [Spin-memory oracle](../../05-oracles/spin-memory-oracle.md) · [Two-mode squeezed thermal parity](https://cpb.cpsjournals.org/article/2016/1849/cpb_25_10_104203.html)

For incoming independent thermal occupations $n_a,n_b$, set $g=\sinh^2 r$, $N_j=n_j+(1+n_a+n_b)g$, $D=(1+2n_a)(1+2n_b)$ and let $t$ be the signal loss fraction. Write $u=\mathbb E(-1)^{z_h}$, $v=\mathbb E(-1)^L$ and $w=\mathbb E(-1)^{z_h+L}$. Then

$$
u=D^{-1},\quad v=(1+2tN_a)^{-1},\quad
w=[(1-t)D+t(1+2N_b)]^{-1},
\qquad q=(1-u)/2,\quad \ell=(1-v)/2 .
$$

The initial parity follows from the two thermal generating functions. The lost port is thermal with mean $tN_a$. For the final parity, let $c=\langle a b\rangle$ immediately after squeezing. The determinant factor entering joint parity before attenuation is $(1+2N_a)(1+2N_b)-4|c|^2=D$ by symplectic invariance. Attenuation sends $N_a$ to $(1-t)N_a$ and $c$ to $\sqrt{1-t}\,c$, giving the stated $w$. The exact joint law is $[1+(-1)^i u+(-1)^j v+(-1)^{i+j}w]/4$ for $(z_h,L)=(i,j)$.

## What a dark port heralds

Prepare a uniform address $|+\rangle^{\otimes K}$ and order $|+\rangle$. Detecting order $|-\rangle$ has probability $\ell/2$. Conditional on this event the exposed address state factors exactly as

$$
|1\rangle\langle1|_h\otimes\rho_q^{\otimes(K-1)},\qquad
\rho_q=(1-q)|+\rangle\langle+|+q|-\rangle\langle-| .
$$

The dark projection enforces $L=1$ and $x_h=1$. Consequently the conditional distribution of $z_h$ drops out, even when odd loss strongly selects a thermal sector. Every click occurs on a fresh specimen. Two measurements of the address explain the temperature dependence.

- In the computational basis, the marked bit always gives one. A wrong candidate survives $d$ dark records independently with probability $2^{-d}$. Choosing uniformly among the surviving candidates succeeds with probability $[1-(1-2^{-d})^K]/(K2^{-d})$. This works at any $q$.
- In the $X$ basis, the marked site gives a fair coin, while all other sites give a minus sign with probability $q$. With $d$ dark records select the site with the most minus signs. For $q<1/4$, its error is at most $\exp[-d\,D_{\rm bin}(1/4\Vert1/2)]+(K-1)\exp[-d\,D_{\rm bin}(1/4\Vert q)]$, by applying the binomial tail bound on either side of count $d/4$. For $q\le1/256$, the second exponent coefficient exceeds $0.14\log(1/q)$. For $q>1/256$, the first measurement gives $O(\log K)$ clicks and $1+\log(1/q)$ stays bounded.

Together these give the stated upper bound. A fixed raw budget of a sufficiently large constant times $d/\ell$ produces the required number of dark events with any fixed confidence by a binomial tail bound. Waiting for exactly $d$ dark events costs $2d/\ell$ attempts **on average**. At $q=0$, a single dark event, followed by an $X$ readout, identifies $h$ without error whenever a minus sign occurs, with conditional probability $1/2$.

At $0<q\le1/2$ an optimal collective measurement on a single dark address has success at most $1/[2Kq(1-q)]$. Indeed $|1\rangle\langle1|\preceq[2q(1-q)]^{-1}\rho_q$. Compare all $K$ hypotheses with the common product $\rho_q^{\otimes K}$. The dark port certifies an odd loss in the addressed amplitude. The remaining address still carries thermal uncertainty about its location.

## Converse for arbitrary coherent-address protocols

Grant the receiver the bit $L$ on every attempt. This flag has the same distribution for every label and every input. Let $\Gamma$ be the channel that applies the independent initial address phase mask $Z^z$, with identity on the order. On the even branch the conditional mask distribution is at most $1/(1-\ell)$ times the initial one pointwise. Hence that conditional channel is dominated by $\Gamma/(1-\ell)$ in completely positive order.

On the odd branch split each conditional phase operator into order projectors $P_0 Z^z+P_1 Z^{z+e_h}$. For operators $A,B$, the sum of maps $2\operatorname{Ad}_A+2\operatorname{Ad}_B-\operatorname{Ad}_{A+B}=\operatorname{Ad}_{A-B}$ is completely positive, where $\operatorname{Ad}_A(\rho)=A\rho A^\dagger$. In either projected branch the mask differs from the background distribution at one site, with density ratio at most $1/q$. Thus the odd conditional channel is dominated by $(2/q)\Gamma_{\rm deph}$, where $\Gamma_{\rm deph}$ adds complete computational dephasing on the order.

If $\Phi\preceq C\Psi$ in this sense, then for every two input states and any memory, $D(\Phi\rho\Vert\Psi\sigma)\le D(\rho\Vert\sigma)+\log C$. This follows by the operator monotonicity of log applied to $\Psi\sigma\succeq\Phi\sigma/C$, then data processing. Compare any adaptive experiment to a common reference that draws the same independent flag and applies the corresponding reference channel. Relative entropy averaged over the flag increases by at most

$$
(1-\ell)\log[1/(1-\ell)]+\ell\log(2/q)
\ \le\ \ell[1+\log(2/q)]
$$

per query. The mutual information about a uniform $h$ is at most its average output relative entropy to this common reference. Fano's inequality then requires $N\ell[1+\log(2/q)]\ge (1-\delta)\log K-h_{\rm bin}(\delta)$ for error $\delta$. Finally the true unflagged channel differs from $\Gamma$ on a mixture of weight only $\ell$. Couple the same $z,L$ in both and omit the controlled phase in the reference. Telescoping gives $\Pr(\mathrm{correct})\le1/K+N\ell$ for the original experiment. This supplies the $1/\ell$ floor, including pure inputs and small $K$.

## A matched ordinary comparator and two operating points

With one mandatory source visit and one parity contact, an order that queries parity first can be simulated from $z$. The opposite order can be simulated from $z+Le_h$. A uniform address and a Fourier readout return the corresponding whole string. The two distributions are independent of $h$ whenever $u=w$. Equal incoming thermal occupations $n$ and $\cosh(2r)=1+2n$ realize this equality at any signal transmission. The parity statistics match even when the marked band loses energy.

| Operating point | Attainable localization |
|---|---|
| $K=64$, $n_a=n_b=1/2$, $\sinh^2r=1/2$, $t=1/2$ | $q=3/8$, $\ell=3/10$. Every ordinary parity-only one-contact experiment guesses with success $1/64$, including across fresh specimens. Computational readout of dark addresses reaches **95.03% in 78 raw specimens**. |
| $K=128$, $n_a=n_b=1/1024$, squeeze chosen for $N_a=N_b=1$, $t=1/2$ | $q=.00194742$, $\ell=1/4$. After **eight dark records**, $X$ readout identifies the band with **97.76% success**. The stopping rule takes **64 raw specimens on average**. At this operating point ordinary endpoint data also carry label information. |

At $q=0$ a single ordinary **post-source** Fourier readout returns the one-hot label on every odd-loss event. An ordinary receiver with a second parity contact on the same specimen can coherently compare before and after and obtain $Le_h$ at any temperature. A frequency-resolved intensity or loss-environment record can reveal the marked band directly. The matched separation therefore targets inaccessible partner modes and one parity contact, with a mandatory source or a private marker that distinguishes applied and skipped histories.

**A physical counterexample uses an ordinary interferometer.** Suppose the squeezers prepare the pairs upstream and an ordinary receiver can coherently bypass the attenuator with its natural vacuum-environment dilation. First Fourier-read the entire pre-parity string $z$, then interfere “attenuation” with “bypass.” Write $\tau=1-t$ and $G=\mathbb E[(\sqrt{\tau})^{n_{\rm sig}}]=[1+N_a(1-\sqrt{\tau})]^{-1}$, where $n_{\rm sig}$ is the signal photon count before loss. The two histories still interfere on the no-photon-loss component. At the matched operating point, $\mathbb E[(-1)^{z_h}s^{n_{\rm sig}}]=u$ for every $s\in[-1,1]$, since it equals the final parity sign for loss fraction $(1-s)/2$. The conventional interference visibility conditioned on sign $a=(-1)^{z_h}$ is consequently $(G+au)/(1+au)$. A dark click occurs with probability $(1-G)/[2(1+au)]$. By Bayes' rule the marked pre-parity bit is then exactly fair, with all other bits still independently odd at rate $q$. This gives the same conditional classical data as the switched dark-address $X$ readout. Its total click probability $(1-G)/2$ is at least half of the switched value $\ell/2$, since

$$
\frac{1-G}{\ell}
=\frac{1+2(1-\tau)N_a}{(1+\sqrt\tau)[1+(1-\sqrt\tau)N_a]}\ge\frac12 .
$$

## Finite advantage with the natural bypass available

On the matched surface one can bound **every** chronological strategy even with this coherent bypass. Let $d_0=(1-G)/2$. Generate the full parity string $y$ from the background law and a control phase-flip bit $d$ with

$$
\Pr(d=1\mid y,h)=\frac{d_0}{1+u(-1)^{y_h}} .
$$

These two classical variables suffice to simulate all ordinary exposed outputs. With parity first, take $y$ as the initial string. Implement the address gate $Z^y$ and then the bypass phase $Z^d$. The conditional overlap is exactly the no-jump visibility computed above. With attenuation first, resolve the final parity string $y$ immediately before the parity contact. This intermediate projection leaves all exposed statistics invariant because the parity contact is diagonal in those sectors and the specimen is traced out. The matched pre/post laws give both bypass-control diagonal blocks weight $P(y)$. The off-diagonal block gets only the no-jump overlap, of weight $P(y)(G+au)/(1+au)$, $a=(-1)^{y_h}$. Conditional on $y$, the first contact therefore implements precisely the random phase $Z^d$ on the bypass control, and the subsequent address contact implements $Z^y$. These simulations permit arbitrary intermediate memory operations. Conversely, preparing an equatorial bypass control, reading it in $X$, and Fourier-reading the parity address extracts both classical variables in a single ordinary specimen.

Even a joint decoder for all such records gains at most the following information per specimen, in nats,

$$
I_0=\sum_{a=\pm1}\frac{1+au}{2}\,
D_{\rm bin}\!\left(\frac{d_0}{1+au}\,\middle\|\,d_0\right).
$$

Compare each label's record to a common reference in which $y$ has the same distribution and $d$ is an independent $\operatorname{Bernoulli}(d_0)$. Their relative entropy is $I_0$. Independence across specimens gives the bound for arbitrary adaptive readout. As $u$ tends to zero, $I_0=d_0u^2/[2(1-d_0)]+O(u^4)$ for fixed $0<d_0<1$. Ordinary dark-record screening also attains $O(\log K/(d_0u^2))$ specimens in this regime by averaging the odd-parity bit per candidate across dark records and separating mean $1/2$ at $h$ from $(1-u)/2$ elsewhere. The switched computational-basis masks retain their contrast through complete thermal parity mixing.

For **16 bands**, choose $n_a=n_b=1$, $\cosh(2r)=3$ and $t=.2$. Then $N_a=N_b=4$, $u=1/9$, $\ell=4/13$, $d_0=.148454559$, and $I_0=.0010840912501$ nats. At 95% success Fano's inequality requires at least **2,250 ideal ordinary specimens**, even with the natural coherent bypass just described. An ideal switch needs **at most 72**. Choose every mask bit independently with probability $1/2$ on every trial. A dark event occurs exactly when $L=1$ and the true site is included. Discard every site excluded by that successful mask. Each false candidate survives $N$ trials with probability $(1-\ell/4)^N$. The union bound over 15 decoys gives error below .05.

For context, maximum likelihood on the ordinary record suffices with **10,547 specimens**. Conditional on dark, the marked bit has odd probability $1/2$. Conditional on bright its odd probability is $(q-d_0/2)/(1-d_0)$. The other bands always have odd probability $q$. For any two distinct labels the two marked positions exchange roles, giving the mean of the squared Bernoulli affinities as a pairwise affinity, .999459322. A union bound over the 15 alternatives gives the stated budget. If the lost-light output is instead directly frequency resolved, the probability of seeing at least one photon there is $1-[1+tN_a]^{-1}=4/9$. **Six specimens** suffice to see such a photon with probability above .95 and identify its band. This direct-readout comparison is relevant when choosing a laboratory platform.

Independent order-sign errors and packet erasures still leave a finite separation. With visibility $V$ and label-independent survival $\eta$, the conditional dark probabilities on a registered trial are $a_0=(1-V)/2$ and $a_1=a_0+V\ell$ according to mask membership. For any false label, its mask bit differs from the true bit on half the independent random masks. The averaged per-attempt probability affinity is $1-\eta[1-\sqrt{a_0a_1}-\sqrt{(1-a_0)(1-a_1)}]/2$. Maximum likelihood with the chosen masks has error at most 15 times this factor to the $N$th power. This gives **194 attempts at $V=.9,\eta=.8$** or **346 at $V=.8,\eta=.7$**, against the same ideal ordinary lower bound.

These finite comparisons allow the canonical common-phase beam-splitter dilation, the known squeezing operation on both conventional paths, one exposed parity contact, and no separate energy or radiation record. A frequency-dependent coherent phase in the bypass arm can itself carry the label. The switch also requires the two orders to leave identical loss records for each loss-number branch. The experiment would sense a frequency-selective parity-changing loss process. A claim of horizon radiation needs an independent physical relation between that process and the source.

The verifier constructs the dark state amplitude by amplitude on three bands, checks the correlated thermal sector law and computes the finite examples, including the ordinary information bound and the noisy maximum-likelihood budgets. [Reproduce these calculations](check_frequency_parity_address.py)
