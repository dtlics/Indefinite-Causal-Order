# How many queries does a spin specimen need to supply a useful oracle?

Suppose an unknown mechanism flips a fixed subset of $K$ inaccessible spins. A second port applies known phase pulses to a selected subset. The two orders retain the **parity of the overlap**, even when each individual spin is completely unpolarized. The specimen's original spin configuration determines whether superposed addresses also retain coherence. For a known $r$-dimensional space of possible thermal phase errors we can calculate the **exact best probability of learning the entire flip pattern after any number of switched calls**.

A simpler version needs only classical pattern selection. With one active spin at an unknown site among **128**, a fixed schedule of **21 switched specimens** locates it with **at least 95.17% success** at 90% visibility and 80% survival. Every definite-order receiver with a fresh, fully mixed specimen on each attempt sees identical outputs for all 128 sites. This models an apparatus with a hidden spin register and one opening per port. It does not describe a microscope with direct spin readout. [Exact finite calculations](check_spin_memory_oracle.py)

## What the sensor physically implements

Use bit strings over $\mathbb F_2$; a dot product is taken modulo two. The unknown flip pulse is $A_s=X^s$, one Pauli $X$ on each site with $s_i=1$. On an address $x$ the other port applies $B_x=Z^x$. The physical address, if coherent, contains $K$ binary controls. Start the hidden spins in $|z\rangle$, with a new unknown $z$ drawn independently on each specimen from a known law $P$. A private unaddressed marker flips with every use of $A$ and records whether that pulse was bypassed. It ends in the same state in the two full order branches. This prevents a coherent bypass from gaining an extra identity test. The mechanism $s$ stays fixed over the measurement campaign.

For the **one-active-site** problem on a diagonal, fully mixed bath, the marker can be omitted. Every possible $s$ is nonzero, so the bath states $|z\rangle$ and $|z+s\rangle$ themselves are orthogonal for applied and skipped pulses on each mixture component. Also, physical $\pi$ rotations can supply a phase $(-i)^{|x|}$ multiplying the programmed Pauli $Z^x$. For coherent addressing that known phase is corrected on the address register; for a fixed classical mask it cancels between the two orders.

If $B$ acts first the phase is $(-1)^{z\cdot x}$; if $A$ acts first it is $(-1)^{(z+s)\cdot x}$. Both branches leave the specimen in $|z+s\rangle$. With order bit $b$ the action on the exposed registers is exactly

$$
|x,b\rangle\longmapsto(-1)^{z\cdot x+b\,s\cdot x}|x,b\rangle .
$$

Tracing a general initial spin state yields the same channel for its computational-basis diagonal $P$: the off-diagonal address factor involves $\operatorname{Tr}(\rho Z^{x+x'})$. Any purification or storage register for $z$ remains inaccessible. For a fixed classical $x$, reading the order in the $X$ basis returns the clean parity $s\cdot x$. For a superposition, fluctuating $z$ can erase the coherences that a Fourier readout requires. This distinction directly tests the premise of computing with a noisy physical oracle. [Shen and Choi, oracle distillation](https://arxiv.org/abs/2609.31596)

An ordinary receiver in the order $A$ then $B$ can initialize a uniform address superposition and Fourier-read the entire classical sample $s+z$. Conversely giving that sample to the receiver simulates any query of $B$ after $A$. If $B$ is first, an independent sample $z$ suffices. The private marker removes interference between applied and skipped $A$; either case is simulated without additional information. This covers arbitrary ancillary memory, classical order selection and interleaving across fresh specimens in this two-port model. If the register can instead be used twice **without resetting it**, two ordinary $B$-then-$A$ queries measure $z$ and $z+s$ and reveal $s$ exactly. The reset changes the mathematics of the inference.

An even cheaper conventional control is available if only the phase port can be used a second time on the **same** specimen. The chronological sequence $B_x A_s B_x=(-1)^{s\cdot x} A_s$ factors the unknown label phase cleanly from the final spin state. A uniform address and one Fourier readout recover all $K$ bits in **one specimen, with three contacts**, for any initial bath state. This is an important comparison for NMR and individually addressable spin hardware.

## The exact query curve

Let $P$ be uniform on a known binary subspace $U$ of dimension $r$. The best ordinary success for a uniform label, after one or more calls, is exactly $2^{-r}$: one sample gives the coset $s+U$ and every subsequent sample has the same distribution throughout that coset. This also equals the best worst-site guarantee over all $2^K$ labels, with random tie-breaking.

Set $k=K-r$. For $0\le m\le r$, the best possible worst-label success with $m$ switched calls is

$$
p_m^\star=\frac{1+(2^m-1)2^k}{2^K}.
$$

At $m=r+1$ the success reaches one. If $r=K$, it already reaches one at $m=K$. If $r=0$, one ordinary or switched query suffices for any $K>0$. For **12 spins with rank-three mask noise**, the best ordinary success remains $1/8$. The switched success is $3585/4096$, or **87.52%**, with three specimens and **100% with four**. At full rank, one attempt supplies exactly one clean bit about the thermal flip pattern. At rank three the many address coherences that survive inside a fixed sector of the mask make three attempts much more informative.

**Upper bound for adaptive quantum strategies.** Use dual coordinates $x=(w,\ell)$, $s=(a,h)$, where $w,a$ have $k$ bits and $\ell,h$ have $r$ bits. Averaging the nuisance phases is equivalent to measuring $\ell$ without reading $w$. Give the receiver the measurement outcome, retaining each adaptive history $L=(\ell_1,\ldots,\ell_m)$ as an orthogonal classical record. Purify all other operations. For fixed $L$, expand each controlled oracle in its two order-bit projectors. The final, possibly subnormalized vector has the Fourier form $\psi_{s,L}=\sum_{c\in S_L}(-1)^{s\cdot c}\xi_{c,L}$ with label-independent coefficients. Its frequencies have the form $c=\sum_t b_t(w_t,\ell_t)$. When the $\ell_t$ are independent, the all-inactive choice contributes only $c=0$, and each other $b$ adds at most $2^k$ frequencies. If their rank is less than $m$, at most $2^{m-1}2^k$ frequencies occur for $m\ge1$. In either case $|S_L|\le 1+(2^m-1)2^k$.

For any guessing measurement $\{M_s\}$, apply Cauchy–Schwarz to $\|\sqrt{M_s}\psi_{s,L}\|^2$, then sum over $s$. Dividing by $2^K$ bounds the mean success on this record by $(|S_L|/2^K)\sum_c\|\xi_{c,L}\|^2$. Parseval identifies the sum as the label-averaged probability of that record. Summing the records proves the upper bound, including adaptive feedback and quantum memory. Character counting for noiseless symmetric oracle identification is established; here conditioning on the history of the physical dephasing gives the bound for fresh masks. [Group oracle identification](https://doi.org/10.22331/q-2021-03-07-403)

**Achievability.** Fix $m$ independent $\ell_t$ in advance. Prepare an equal superposition over all $1+(2^m-1)2^k$ reachable frequencies. For each such $c$, reversibly compute its active-order word $b$ from its final $r$ coordinates. Assign the first $k$ coordinates of $c$ to the first active address $w_t$ and set the other $w_t$ to zero. Use the $m$ controlled phase queries and undo this bookkeeping. Every mask contributes just a common phase because $\ell_t$ is fixed at each use. The frequency register has acquired $(-1)^{s\cdot c}$. A $K$-bit Fourier transform gives the claimed probability for **every** $s$. For a simple exact decoder at $m=r+1$, first choose $\ell=0$, $b=1$ and Fourier-read $a$. Then use $r$ classical addresses to read $h$ in the order bit. Once the label is learned, a standard circuit implements its ideal phase oracle on later unknown input data. This last construction uses classical learning and recompilation.

## Locating one active spin with finite readout errors

At full rank and with exactly one active site $j$, a classically chosen $x$ selects a subset of sites. Its parity answer says whether $j$ is in that subset. Seven ideal yes/no addresses identify any of 128 sites. For noisy measurements encode each seven-bit site index by 21 parity checks: for row vector $g_t$, apply the phase mask to the sites satisfying $g_t\cdot j=1$. At 90% visibility and 80% independent survival the correct bit, wrong bit and erasure occur with probabilities $.76,.04,.20$. Pick a nearest codeword on the retained positions and resolve ties uniformly.

The [checker](check_spin_memory_oracle.py) lists all 21 row vectors. For each competing site it computes the probability that the competitor wins the pairwise comparison, charging half a tie. These probabilities depend only on codeword distance. Summing them gives a uniform error bound of **0.04824701** over all site indices. The calculation counts all 21 attempted interrogations, including erasures. An address pulse may illuminate many nuclei at once. This comparison prices fresh specimens and encounters; optical power, angular resolution and field calibration across the mask are additional costs.

### A weak polarization gives the ordinary receiver a real signal

Let every initial bit be independent with polarization $\beta=0.05$, so the probability of a one is $q=(1-\beta)/2=19/40$. On each fresh specimen the ideal ordinary receiver can read the entire $128$-bit string $z+e_j$. The exceptional site has one-probability $1-q$; all other sites have one-probability $q$. Full strings simulate every definite-order strategy in the stated model. Across $n$ attempts the maximum-likelihood rule picks the site with the most ones, breaking ties uniformly. Its success is the same for every true site, hence it is minimax.

Write $f_q$ and $F_q$ for the mass and cumulative functions of $\mathrm{Bin}(n,q)$. Conditional on $k$ ones at the active site, random tie-breaking gives success $\int_0^1 [F_q(k-1)+u f_q(k)]^{127}\,du$. Sum this over $k$ with weights $f_{1-q}(k)$. The verifier encloses the expression with directed integer arithmetic. At **21 attempts** ordinary success is **2.3023%**. At 1,921 it is **94.99070%** and at **1,922** it first exceeds 95%, reaching **95.00131%**. Success cannot decrease with sample count since a receiver can ignore additional records. The same noisy 21-attempt switched decoder still gives **at least 95.17%**: the initial polarization cancels in each fixed-address order bit. This finite comparison even grants the ordinary receiver noiseless readout of the entire string.

More generally, relative entropy to the hypothetical baseline with no active site is $\beta\log[(1+\beta)/(1-\beta)]$ per ordinary sample. Fano's inequality gives the lower bound $n\ge[\log K-h(\delta)-\delta\log(K-1)]/\{\beta\log[(1+\beta)/(1-\beta)]\}$ for error $\delta$, with natural logarithms. Thresholding the coordinate counts and applying Hoeffding gives a matching order $\log K/\beta^2$ at fixed error and weak polarization. [Finite threshold and code verification](check_spin_memory_oracle.py)

## Beyond perfectly uniform masks

For a general i.i.d. mask distribution $P$ with entropy $H(P)$ in bits, compare the same adaptive experiment with independent fully uniform masks. The relative entropy of all the actual classical mask programs to the uniform ones is $m[K-H(P)]$. The experiment is a channel on these programs and the independent uniform source label; processing cannot increase the relative entropy. In the uniform reference model the exact success is at most $2^{m-K}$ for $m\le K$. Coarse-graining the two final states to correct/incorrect therefore implies, for success $p$,

$$
m\ \ge\ \frac{pK-h_2(p)}{p+K-H(P)} .
$$

Consequently if the entropy deficit $K-H(P)$ stays bounded while the target label has $K$ independent bits, learning it at fixed high confidence requires linearly many specimens. An independent thermal polarization of order $1/\sqrt K$ per site gives such a deficit. A fully correlated unknown mask may instead have maximally mixed single-spin marginals with total entropy only one bit. The exact rank-one case then recovers any linear label in two switched queries. Local thermometer readings alone cannot tell these regimes apart.

Spin registers in diamond have demonstrated site-selective electron–nuclear control and multi-spin parity measurements. Combining a concealed source flip, the registered phase port, and coherent routing on the same inaccessible specimen is a proposed experiment. Directly initializing, tracking or reading the spins, as is useful in existing register experiments, gives an ordinary receiver additional information. The one-active-site protocol requires only programmable *classical* masks; the full rank-dependent curve requires a coherent address register. [Ten-qubit solid-state spin register](https://doi.org/10.1103/PhysRevX.9.031045) · [Multi-spin operations in diamond](https://doi.org/10.1038/s41586-022-04819-6)
