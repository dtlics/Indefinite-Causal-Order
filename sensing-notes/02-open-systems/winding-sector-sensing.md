# Sensing a winding event on a noisy lattice

An opaque source flips a closed string of edge spins on a square torus. Does the string wind horizontally? On an $8\times8$ torus with 30% independent initial edge errors, **four switched specimens give 95.83% success**, with 80% survival and 80% whole-interferometer visibility. An ideal ordinary receiver that reads **every terminal edge** needs **at least 13,604 specimens for 95% success**. The advantage counts independent specimens under a single-access constraint. An ordinary before-and-after measurement on the same specimen would also recover the event.

## Two contacts on one specimen

Put a spin on each of the $2L^2$ edges of a periodic square lattice. Write addition of edge strings modulo two. Let $\mathcal B$ be the span of the elementary plaquette boundaries, and let $\gamma$ be a known horizontal winding loop. Each specimen starts in $|z\rangle$ with independent $\Pr(z_e=1)=q\le 1/2$. An opaque source $A$ applies $X^{b+h\gamma}$, where $b$ is uniform on $\mathcal B$ and $h\in\{0,1\}$ is the signal. Both $b$ and $z$ are fresh and private. The second contact applies $Z^x$ to the same specimen, controlled by a freely prepared address $x$. Neither port provides direct access to the edge spins. Each contact can be visited once. If a coherent bypass of $A$ is offered, the applied branch flips a private, initially pure marker, so the applied and skipped histories are distinguishable to the environment. Both switch orders flip this marker once. [Related spin-memory access model](../05-oracles/spin-memory-oracle.md)

A vertical dual Wilson loop $w$ crosses $\gamma$ once and crosses every plaquette boundary an even number of times. The two orders end in the same state $|z+b+h\gamma\rangle$. Their relative phase is $(-1)^{w\cdot(b+h\gamma)}=(-1)^h$. An $X$ measurement of the order control gives $h$ exactly in one ideal specimen. This works for every $b,z$.

In chronological order, a read before the source encodes $z$, independently of $h$. A read after the source encodes

$$
T=z+b+h\gamma .
$$

A simulator given $T$ implements any after-source address operation. For a before-source read it draws a fresh independent $z$ of the known law, since that specimen has no later read. This extends to classical adaptive ordering, quantum memory and interleaving independent specimens. Conversely, a uniform superposition of addresses followed by a Hadamard transform reads all of $T$ in one contact. Thus the ordinary decision problem is exactly classical decoding from complete independent endpoint maps.

## What the ordinary receiver can recover

Record the vertex syndrome $\sigma=\partial_1 T$ and two fixed dual seam parities of $T$. The joint map has kernel $\mathcal B$. Write $a_{\sigma i j}$ for the probability that the initial noise $z$ has syndrome $\sigma$ and seam bits $i,j$ in the two directions. The observed coordinates are $(\sigma,i+h,j)$. Since $b$ is uniform, every representative within an observed coset has the same likelihood. The optimal single-specimen error under equal priors is

$$
P_{\rm err}=\sum_{\sigma,j}\min(a_{\sigma 0j},a_{\sigma 1j}).
$$

Symmetric tie-breaking gives the same error for either signal. Exact integer convolution over the edge errors gives these optimal ordinary success probabilities.

| Torus | $q=.05$ | $q=.10$ | $q=.30$ | $q=.45$ | $q=.50$ |
|---|---:|---:|---:|---:|---:|
| $3\times3$ | .970449 | .880896 | .547934 | .500750 | .500000 |
| $4\times4$ | .964658 | .860099 | .521671 | .500076 | .500000 |

At low noise a minimum-weight correction matching the measured syndrome also works. A wrong horizontal winding requires a simple primal cycle of length $k\ge L$ with at least $k/2$ edges in error. Indeed, toggling the correction along that cycle preserves its syndrome and cannot lower its weight. Such a cycle crosses a fixed seam on one of $L$ edges. Orient that crossing, choose at most three continuations at each of the next $k-2$ steps, then close the cycle. For $L\ge3$ the last edge is unique. With $c=6\sqrt{q(1-q)}<1$, summing the binomial tail bound over these cycles gives

$$
P_{\rm err}\le \frac{L}{9}\frac{c^L}{1-c}.
$$

At $L=8,q=.01$, one ordinary map already gives at least 96.44% success. The toric-code decoding literature relates inference of both winding bits to the random-bond Ising model. Its numerical critical error fraction is about 10.9%. Our binary test knows that the injected vertical winding is zero, so it can use the measured vertical noise winding as side information. The table and bound above apply directly to this binary test. [Dennis et al.](https://arxiv.org/abs/quant-ph/0110143) · [Hasenbusch et al.](https://doi.org/10.1103/PhysRevE.77.051115)

## A high-noise lower bound against full endpoint decoding

Let $p=(1-2q)^2$. Consider an auxiliary observation in which each **clean** edge of $b+h\gamma$ is independently retained with probability $p$ and otherwise marked erased. For any prior on $h$, this replacement can only increase the variance explained about $h$. To see this, condition on all other observations and write the clean edge as $X=\pm1$, its noisy version as $Y$. The conditional mean of the target given binary $X$ is affine in $X$. The noisy observation explains the following fraction of the conditional variance of $X$,

$$
\frac{\operatorname{Var}(\mathbb E[X\mid Y])}{\operatorname{Var}(X)}
= p\,\frac{\operatorname{Var}(X)}{\operatorname{Var}(Y)}\le p.
$$

Here $\operatorname{Var}(Y)=1-p(\mathbb E X)^2$. A deterministic $X$ contributes zero. The erasure observation explains exactly fraction $p$. Replace the independent observation channels edge by edge, including all specimens. This is an application of the information-percolation comparison. [Polyanskiy and Wu](https://arxiv.org/abs/1806.04195) · [Abbe and Boix-Adserà](https://arxiv.org/abs/1806.03227)

Conditional on the retained edges $F$, the two possible clean records are uniform over two projected affine spaces. These spaces are identical or disjoint. They are disjoint exactly when a vector supported on $F$ annihilates all of $\mathcal B$ and pairs oddly with $\gamma$. Such a vector is a union of dual cycles and contains a simple dual cycle of odd vertical winding. Call the probability of this event $\rho_L$. With a balanced prior, the posterior sign on $m$ erased maps is certain if any map contains a witness and is otherwise unbiased. Cauchy–Schwarz then bounds the total variation distance between the two laws of the actual noisy maps,

$$
\mathrm{TV}_m^2\le 1-(1-\rho_L)^m .
$$

A finite bound on $\rho_L$ follows by orienting a simple detecting cycle upward and choosing its start on one fixed dual row, with $L$ choices. Lift the path to the plane and stop at its first arrival at vertical displacement $L$. Its projected edges are distinct, so a particular length-$k$ prefix has probability $p^k$. Summing over all first-arrival lattice walks overcounts these prefixes. For $p<1/4$ this sum is the hitting probability of a square-lattice random walk that takes each direction with probability $p$ and otherwise stops. Its first-passage recurrence gives

$$
a=\frac{2p}{1-2p+\sqrt{1-4p}},\qquad \rho_L\le L a^L .
$$

Indeed the hitting probability from height $j<L$ is $a^{L-j}$, with boundary values one at $L$ and zero at minus infinity. More generally, a winding cycle must leave a box of radius $\lfloor L/3\rfloor$ around a possible start. Subcritical exponential decay on the square lattice and its exact bond threshold $1/2$ imply exponentially small $\rho_L$ whenever $q>(1-1/\sqrt2)/2\approx .14645$. This is a sufficient high-noise regime. [Square-lattice threshold](https://arxiv.org/abs/math/0410359) · [Subcritical exponential decay](https://arxiv.org/abs/1502.03050)

For $L=8,q=.30$, $p=.16$, $a=1/4$ and $\rho_L\le1/8192$. Equal-prior error at most .05 requires $\mathrm{TV}_m\ge.9$, hence $m\ge\lceil\log(.19)/\log(8191/8192)\rceil=13{,}604$. A constructive ordinary upper bound comes from the $L$ disjoint straight dual loops. Each gives an independent vote of contrast $(1-2q)^L$. Over $m$ maps their majority has error at most $\tfrac12[1-(1-2q)^{2L}]^{mL/2}$, which certifies 1,340,281 specimens suffice in this example. At $q=1/2$ the two endpoint distributions coincide for every sample size.

On the switched receiver let $\eta$ be the per-attempt survival, independent of the bit, and $V$ the visibility on accepted attempts. At $\eta=V=.8$, each attempt gives correct, wrong and erased probabilities $.72,.08,.20$. With independent trials, majority and a fair tie give error .066336 after three attempts and **.0416576 after four**. These visibilities refer to the complete device, including the length-eight Wilson read.

## A continuously variable event rate

Let the injected winding be freshly drawn from $\operatorname{Bernoulli}(\theta)$ each specimen. This estimates the population of winding events, including cases in which each individual event is transient. The endpoint score is $(\mathbb E[h\mid T]-\theta)/[\theta(1-\theta)]$. The auxiliary erasure experiment explains at most fraction $\rho_L$ of the latent-bit variance for every $0<\theta<1$. Consequently the Fisher information per raw specimen obeys

$$
F_{\rm ordinary}(\theta)\le\frac{\rho_L}{\theta(1-\theta)},\qquad
F_{\rm switch}(\theta)=\frac{4\eta V^2}{1-V^2(1-2\theta)^2}.
$$

For independent specimens the information scales linearly because all ordinary strategies factor through the complete endpoint records. At $\theta=1/2$ in the same example, the noisy switch has at least **4,194 times** the ordinary information per specimen. If $\theta$ is calibrated as a function of temperature or field, both information values acquire the factor $(\partial\theta/\partial T)^2$ or $(\partial\theta/\partial B)^2$.

## What a physical implementation must preserve

- An ordinary nondemolition Wilson read immediately before and after the same event recovers $h$ by XOR. A second address contact also enables an ordinary echo. Prepare a superposition of $x=0,w$ and apply the two address reads on opposite sides of $A$. Their relative phase is $(-1)^h$. A chronological sensor with either capability closes the packet gap.
- The ordinary lower bound uses independent edge errors and an exactly uniform plaquette-boundary mask. These assumptions are testable separately. For example, if independent plaquette coins have sign bias $u\ne0$, a known straight injected loop leaves mean terminal sign $(-1)^h(1-2q)u^2$ on each of its edges. Those $L$ edge outcomes are independent for $L\ge3$. A fixed mask bias can therefore give the ordinary receiver a local signal that improves with size. Likewise, a random initial plaquette boundary can have unbiased individual edges while its Wilson parity is known exactly.
- The physical target is an injected winding change in an inaccessible spin array. A comparison in elapsed time, energy or damage needs measured costs for the source flip, a length-$L$ coherent Wilson operation, and erasure of order records in both arms. Independent sign error $\epsilon$ at each crossed edge multiplies visibility by $(1-2\epsilon)^L$. Experimental toric-code state preparation and simulated anyon interferometry establish related ingredients. They do not establish the single-access restriction or end-to-end visibility assumed here. [Satzinger et al.](https://arxiv.org/abs/2104.01180)

The standard-library checker evaluates the finite torus likelihoods with integers, directly enumerates all two-by-two erasure masks, and reproduces the specimen budgets and information ratio. [Reproduce the calculations](check_winding_sector.py)
