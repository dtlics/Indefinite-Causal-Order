# How many noisy addressed measurements find one phase defect?

A stable defect at one of $M$ addresses shifts the probe phase by a known $\Delta$. Each visit uses fresh sensing elements. Let $c$ be the visibility of interference between an active address and a bypass, and let $w=|\sin(\Delta/2)|$. With arbitrary coherent memory and fixed success probability, the number of raw visits needed to locate the defect, or detect its presence against an empty sample, scales as

$$
\boxed{\displaystyle \Theta\!\left(\max\left\{
\frac{\sqrt M}{c w},\ \frac{M(1-c^2)}{c^2 w^2}
\right\}\right).}
$$

This assumes $M\ge2$, $0<c\le1$, $w>0$, known calibrations, one stable defect under the alternative, and address-independent free operations. When $c$ is near one, coherent search persists until $1-c^2$ becomes comparable to $w/\sqrt M$. At low visibility, fixed-address Ramsey measurements already attain the optimal scaling $M/(c^2w^2)$. A medium whose address noise remains static across revisits supplies a different experiment.

For a sign defect, this raw gate has an exact published counterpart. Draw independent signs with mean $c$ at each address on every visit and reverse the mean at the marked one. A bit-flip oracle with these Bernoulli rewards, in the Hadamard basis of its response qubit, has exactly the channel below. Buchholz, Kübler and Schölkopf establish classical-order complexity for their one-time stochastic bandit oracle, including the interior-probability regime of this sign model. The formulas here give both shrinking-phase and vanishing-noise limits and explicit finite lower bounds. The squared-distance proof adapts the progress method of Regev and Schiff. [Buchholz, Kübler and Schölkopf](https://quantum-journal.org/papers/q-2025-03-25-1672/) · [Regev and Schiff](https://arxiv.org/abs/1202.1027)

## Finite detection and identification bounds

Let $f$ be an upper bound on the false-alarm probability and $p>f$ a lower bound on detection probability averaged over a uniformly chosen defect. Set $z=e^{i\Delta}$, $d=|1-z|=2w$, and

$$
B=\sqrt{fp}+\sqrt{(1-f)(1-p)},\qquad
C=\frac{(\sqrt{1-f}-\sqrt{1-p})^2}{p}.
$$

Every algorithm with at most $T$ calls satisfies

$$
T\ \ge\ \max\left\{
\frac{\sqrt{2M(1-B)}}{cd},\
\frac{M(1-c^2)C}{c^2d^2}
\right\}.
$$

For identification with average success at least $p$, take $f=1/M$. The evaluator samples the true address uniformly and counts a correct label as the positive outcome. On the empty sample the algorithm's output is independent of that address. Allowing abstention can only reduce its null probability of guessing the sampled label. Worst-case success implies the same average guarantee.

For $M=1024$, false alarms at most $5\%$ and detection at least $90\%$, the table gives minimum integer query counts. These are converse bounds, so an experimental protocol may need more queries.

| Marked phase | $c=.99$ | $c=.90$ | $c=.50$ | $c=.10$ |
|---|---:|---:|---:|---:|
| $\pi$ | 16 | 29 | 370 | 12,210 |
| $0.2$ radians | 252 | 2,903 | 37,121 | 1,224,979 |

## Proof for a circuit with shared quantum memory

Write $P_{\mathrm b}$ for the bypass subspace, $P_x=|x,1\rangle\langle x,1|$ for the active subspace at address $x$, $P_{\mathrm a}=\sum_xP_x$, and $s=\sqrt{1-c^2}$. The channel first applies $O_h=I+(z-1)P_h$ at marked address $h$ and then applies the noise with Kraus operators $P_{\mathrm b}+cP_{\mathrm a}$ and $sP_x$ for every $x$. Under the null, $O_h$ is identity. Distinct active addresses have coherence $c^2$. The receiver can use arbitrary ancillas, controls, intermediate measurements and feedback between calls. The private environment of each call is fresh. A controlled unitary dilation exposing this environment is an additional physical resource.

Purify the null channel by recording $|*\rangle$ on the bypass and $c|*\rangle+s|x\rangle$ on each active address. Call its isometry $V$. For the marked channel retain a single subnormalized map $W_h$ that agrees with $V$ except at $h$, where its record is $zc|*\rangle+\lambda s|h\rangle$. Add a separate Kraus branch $s\sqrt{1-|\lambda|^2}P_h$. Together these reproduce the exact public marked channel for any $|\lambda|\le1$. After any number of uses, the marked output includes the positive contribution from retaining $W_h$ at every call.

Let $\psi$ be the normalized null purification and $\phi_h$ this retained marked vector. Intervening controls are isometries on the public laboratory and preserve their vector differences. With $0<c<1$ choose

$$
\lambda=\frac{s^2}{1-c^2\overline z},\qquad
\gamma=1-c^2z-s^2\lambda,\qquad \mu=s^2(1-|\lambda|^2).
$$

Then $V^\dagger W_h=I-\gamma P_h$, $W_h^\dagger W_h=I-\mu P_h$ and $|\gamma|^2/\mu=c^2d^2/s^2$. For a scalar $t\ge0$ track $H_h=\|\psi-t\phi_h\|^2-(1-t)^2$, initially zero. Completing the square gives the one-call inequality

$$
\Delta H_h
=2t\operatorname{Re}\!\left(\gamma\langle P_h\psi,P_h\phi_h\rangle\right)
 -t^2\mu\|P_h\phi_h\|^2
\ \le\ \frac{c^2d^2}{s^2}\|P_h\psi\|^2.
$$

The null state is the same for all $h$ and $\sum_hP_h\le I$. Summing over $h$ and calls bounds their total progress by $Tc^2d^2/s^2$. For the final readout, collect the $M$ comparisons in an equally weighted direct sum. Projection onto the negative outcome leaves null amplitude norm at least $\sqrt{u}$, $u=1-f$, and retained alternative norm at most $\sqrt v$, $v=1-p$. Their squared distance is at least $(\sqrt u-t\sqrt v)_+^2$. Taking $t=(1-\sqrt{uv})/(1-v)$ and subtracting $(1-t)^2$ gives mean progress at least $C$. This proves the second bound.

For the first bound choose $\lambda=1$. All marked purifications are normalized, and the per-call difference $(V-W_h)\psi$ has norm $cd\|P_h\psi\|$. The triangle inequality for the direct sum of the $M$ vector differences gives final mean squared distance at most $T^2c^2d^2/M$. The two-outcome measurement bounds the real overlap between the null and marked stacked purifications by their classical affinity $B$. Their squared distance is at least $2(1-B)$. This proof also covers $c=1$. At $c=0$ or $d=0$ all hypotheses induce the same public channel.

## A matching strategy, including weak defect phases

A fixed-address qubit in an equal superposition with bypass has mean equatorial readouts separated by $2cw$ along the calibrated quadrature. At $c^2\le1/2$, use these readouts in a knockout tournament. In round $j$, test the first address of each candidate pair against the midpoint of the two means. Its decision error falls below a constant times $1/j^2$ after $O(\log(j+1)/(c^2w^2))$ shots. At most $\lceil M/2^j\rceil$ comparisons occur per round, with byes as needed. The geometric decrease gives total cost $O(M/(c^2w^2))$. Following the marked address's path bounds its total elimination probability by a convergent sum. A final fixed-confidence check distinguishes an empty sample.

At $c^2\ge1/2$, put $\nu=1-c^2$, $a=\max(\nu,w)$, and group $m=\max\{1,\lfloor1/(2a)\rfloor\}$ successive raw calls on the same logical register. Their calibrated visibility is $c_m=c^m$ and their marked phase is $z_m=z^m$. Choosing $|\Delta|\in(0,\pi]$ modulo $2\pi$ gives $m|\Delta|/2\le\pi/2$, $c_m^2\ge e^{-2}$ and $w_m=|\sin(m\Delta/2)|=\Theta(mw)$. When $w\le\nu$, the same tournament with these grouped Ramsey shots costs $O(M\nu/w^2)$ raw calls.

When $w\ge\nu$, the grouped phase has $w_m$ bounded below by an absolute constant. Write $\eta=1-c_m^2\le m\nu$. Split the addresses into blocks of size $L$ of order $\min(M,\eta^{-2})$, taking $L=M$ when $\eta=0$. On each block start in the uniform active superposition $|u\rangle$. After each query, apply the known phase $z_m$ to $|u\rangle$. Conditional on the branch with no address record, the normalized Grover iteration is the ideal one. This branch has probability $(1-\eta)^k$ after $k$ iterations, bounded below by a constant for $k=O(\sqrt L)$ because $c_m^2\ge e^{-2}$.

For a block containing a defect let $\omega=2\arcsin(w_m/\sqrt L)$. Up to a global phase, the amplitude on the normalized uniform superposition of the unmarked sites after $k$ iterations is

$$
\sqrt{1-1/L}\ \frac{\cos[(k+1/2)\omega]}{\cos(\omega/2)}.
$$

This follows from the two-dimensional iteration with eigenvalues $e^{\pm i\omega}$. Rounding $k$ to the integer nearest $\pi/(2\omega)-1/2$ gives ideal success at least $1-1/L$ for $L\ge2$. A one-address block returns its sole candidate directly. The receiver samples one candidate per block and repeats the entire scan a constant number of times, obtaining a list that contains the defect with high constant probability. A grouped Ramsey tournament over this list and a final verification use $O(\lceil M/L\rceil)$ additional grouped queries. The raw cost is $O(m(\sqrt M+M\eta))$, or $O(\sqrt M/w+M\nu/w^2)$. The circuits use a fixed query budget at fixed confidence. [Amplitude amplification with arbitrary phases](https://arxiv.org/abs/quant-ph/0006031)

## How accurate universal gate synthesis would have to be

Suppose each synthesized sign oracle for an arbitrary stable truth table uses at most $r$ raw sign-gate queries, with error at most $\epsilon$ in half diamond norm. Invoke the synthesizer afresh each time, with only the algorithm's public registers retained between calls. Run $K$ ordinary Grover iterations on a subset of $m\le M$ addresses promised to contain one defect. The ideal success is $\sin^2[(2K+1)\arcsin(1/\sqrt m)]$. A hybrid argument subtracts at most $K\epsilon$ from this success because each simulated call obeys the stated bound on arbitrary inputs and references. Apply the identification converse to the resulting $Kr$-query algorithm. With $K=\Theta(\sqrt m)$, choosing $m$ of order $\min(M,\epsilon^{-2})$ with a sufficiently small constant gives

$$
r=\Omega\!\left(\frac{1-c^2}{c^2}\min(\sqrt M,1/\epsilon)\right)
$$

in the regime of small $\epsilon$ and nontrivial subset size. For $M=1024$, $c=.5$, $K=25$ and $\epsilon=.003$, ideal search succeeds with probability $0.999461$. The simulated search therefore succeeds with probability at least $0.924461$, and the finite identification bound requires **at least 18 raw queries per synthesized gate** for this worst-case cost guarantee. A protocol dedicated to a single known address or reporting an occasional flagged success supplies a different guarantee. [Executable proof and numerical checks](check_defect_search_bound.py)
