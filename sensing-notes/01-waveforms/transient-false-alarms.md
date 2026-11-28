# Hidden routes and very small false-alarm probabilities

When every pre-change reading is paid for, a long watch can require a very small probability of alarming in a particular interval. In the masked phase router, the false-alarm cost and the hidden-rail cost can enter a single ordinary lower bound. The finite 80% experiment below is better bounded by a Fisher angle. General quantum quickest-change theory studies adaptive measurements on incoming states and channels. The result here depends on the masked-router query law and on the length of an excursion that can end. [Finite transient experiment](transient-monitoring.md) and [Fanizza, Hirche and Calsamiglia](https://doi.org/10.1103/PhysRevLett.131.020602).

For a specified burst interval of duration $L$, signed frequency displacement $A$, phase diffusion rate $D$ and $d$ private rails, let $p_0,p_1$ be the null and changed probabilities of the same alarm event. For every $r>1,w>1$, every ordinary receiver with adaptively committed delays and quantum memory satisfies
$$
\log p_1\le (1-1/r)\log p_0+
L\left[\frac{A^2}{2D(w^2-1)}+\frac{2D(w^{2r}-1)}{rd}\right].
$$
The result includes measurements that straddle the unknown onset or offset. In a campaign with overall false-alarm probability $\alpha$, one of $K$ disjoint candidate intervals has $p_0\le\alpha/K$ for its first-alarm event. A guaranteed timely power $p>\alpha/K$ consequently requires
$$
L\ge\frac{\log p+(1-1/r)\log(K/\alpha)}
{A^2/[2D(w^2-1)]+2D(w^{2r}-1)/(rd)}
$$
whenever the numerator is positive. For example, take $A=D,d=128,p=.10,\alpha/K=10^{-10}$. Already $r=2,w^2=4$ requires more than $32/D$, against $26.50/D$ from the binary angle and $7.91/D$ from the entire unwrapped Gaussian phase record. At the finite campaign's 80% operating point the binary angle is stronger. [Numerical evaluation](check_transient_false_alarms.py).

## Proof

As in the ordinary phase-router comparison, disclose the hidden index $j$ and the entire second phase immediately after the first query. Write $P=|j\rangle\langle j|$, $Q=I-P$. Up to parameter-independent output operations, a null acquisition has Kraus operators $K_0=Q+z_0P$ and $K_1=sP$, where $s^2=1-|z_0|^2$. The signal shares its visibility, so the altered operators are $K_0+aK_1,K_1$, where $a=(z_1-z_0)/s$. For any $w_i>1$ its completely positive map is bounded in the positive-map order by
$$
\left(1+\frac{|a|^2}{w_i^2-1}\right)
\left[K_0(\cdot)K_0^\dagger+w_i^2K_1(\cdot)K_1^\dagger\right].
$$
The difference between the two sides has a positive $2\times2$ coefficient matrix in the span of the original Kraus pair. Its determinant is $|a|^4/(w_i^2-1)^2$. Positive composition through the receiver preserves this relation.

A record of length $t_i$ overlaps the changed interval for $\ell_i$. Use $w_i^2=1+(\ell_i/t_i)(w^2-1)$, taking unchanged queries directly when $\ell_i=0$. Since $|a|^2\le A^2\ell_i^2/(e^{2Dt_i}-1)$, the product of the scalar prefactors is at most $\exp[LA^2/(2D(w^2-1))]$ on every history.

To bound the remaining event probability, introduce the invisible Kraus label $I_i=1$ when $K_1$ occurred in a null trajectory. The reweighted map multiplies its joint probability by $w_i^{2I_i}$. Conditional on the earlier history, including any earlier invisible labels, the fresh rail is uniform and the input is already committed. Thus the conditional jump probability is at most $s_i^2/d$. Convexity gives $w_i^{2r}-1\le(\ell_i/t_i)(w^{2r}-1)$, and $s_i^2\le2Dt_i$. The product of $w_i^{2rI_i}$ divided by the predictable factors $1+s_i^2(w_i^{2r}-1)/d$ is a nonnegative supermartingale. Every path satisfies $\sum_i\ell_i\le L$. The moment is therefore bounded by $\exp[2DL(w^{2r}-1)/d]$, including for bounded stopping or by truncation. Hölder's inequality applied to the event indicator supplies $p_0^{1-1/r}$ and completes the proof.

## High-reliability limit

With $A/D$ fixed, $r=2,w^2=d^{1/3}$ gives a necessary duration of order $d^{1/3}\log(K/\alpha)/D$ for fixed target power and sufficiently large $K/\alpha$. Letting $r=1+1/\log d$ and $w^2=d^{1/(r+1)}$ gives order $\sqrt d\,\log(K/\alpha)/(D\log d)$ when $\log(K/\alpha)$ exceeds a sufficiently large constant times $\log d$. These are lower bounds; their dependence on $d$ at extreme reliability may admit improvement. Fixed-cadence switched vote counts attain a duration of order $\log(K/\alpha)/D$ at fixed $A/D$, visibility and detection efficiency, using bounded independent votes and a union bound over a fixed number of candidate placements.

For a persistent step and a required mean null waiting time $\Gamma$, consider a synchronized block of length $L$ starting at a clean acquisition boundary. Some survival-conditioned block has null alarm probability at most $L/\Gamma$, up to an arbitrarily small slack. Replace $\alpha/K$ by $L/\Gamma$ in the same result. If every onset must be detected with conditional mean delay at most $m$, take a grid-aligned $L$ slightly above $2m$ and use Markov's inequality to obtain post-change power at least $1/2$. This gives an implicit delay converse with the logarithm of $\Gamma/L$.
