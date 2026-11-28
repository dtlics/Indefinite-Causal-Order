# How many internal modes suffice for stationary phase search?

With **1,024 locations and 16 internal modes**, the ideal switched receiver finds the reversed response in **34 packets with 95.3677% success**. Every receiver committed to a classical spatial order needs **at least 65 packets for 95%**. With 4,096 locations and 32 modes, the counts are **67 versus at least 262**. For $M$ locations and fixed drive statistics, the ordinary lower bound is $\Omega(\min\{M,d\sqrt M\})$. An internal dimension $d$ proportional to $\sqrt M$ therefore suffices for a square-root versus linear separation in packet count. The proof allows arbitrary quantum controls between sites and quantum memory across independently refreshed, completed packets. [Stationary devices and switched search](../../05-oracles/stationary-masked-search.md)

## Device and cost

The unknown location $m$ has $s_m=-1$, while every other location has $s_j=1$. One packet supplies a single use of each of two stationary devices acting on an address and a $d=2^k$ dimensional target. Sample uniform signed anticommuting Pauli strings $Z,G$, set $V=iZG$, and independently sample $u=1.6\cos\phi$ for uniform $\phi$. Each address receives a private uniform Pauli $C_j$ from the centralizer of $Z$, and a private uniform cube root $x_j$. One more uniform cube root $\zeta$ is common to the packet. With $R_j=\exp(i s_j uG/2)$, the device blocks are

$$
A_j=x_j R_j Z C_j R_j,\qquad
B_j=\zeta\bar x_j R_j^\dagger C_j^\dagger R_j^\dagger .
$$

At either arrival time the same device applies the same block. The ordered products are $\zeta W_j,\zeta\bar W_j$, with $W_j=\cos u\,Z+s_j\sin u\,V$ and $\bar W_j=\cos u\,Z-s_j\sin u\,V$. Interfering the orders heralds an exact mark $S_m=\sum_j s_j|j\rangle\langle j|$ with probability $q=\mathbb E\sin^2u=0.6600940848\ldots$; the other flag leaves the address unchanged. Each application counts as one packet with two occupied contacts. A conventional interferometer that coherently implements both orders supplies the same operation.

The fixed-order receiver can choose the order from earlier classical outcomes, change address between contacts, substitute an entangled target, and coherently choose forward, adjoint or bypass at each site. The choice of spatial order binds even skipped slots. Each packet finishes before the next one opens. All sampled nuisance settings remain private and refresh between packets. The ordinary bound counts available packets, including those with bypasses.

## What can survive averaging the masks?

Purify the receiver and take the output immediately after its last unknown contact. A known decoder can act afterward. Under the $x_j,\zeta$ averages, histories with unequal phase charges are orthogonal in a private environment. Any nonzero indexed charge exposes every occupied address on the history, at most two. The null experiment has all signs positive. Changing a sign outside the exposed set leaves the channel of that sector identical to its null channel. Zero indexed charge permits an empty history or two uses of matching polarity at a common address. The $\zeta$ charge distinguishes the forward and adjoint pairs.

Condition on $Z,G,u$ in either matching sector. The $C_j$ are independent across addresses. The channel splits into the outer product of the sum of the mean amplitudes and positive fluctuation terms localized at individual addresses. Include these fluctuations among the exposed sectors. For the mean, let $T_j$ be the entering amplitude on address $j$ and the specified first polarity, and $K_j$ the same-address block of the intermediate contraction. Both include any receiver memory. Define $k_{0,j}=\operatorname{Tr}_{\rm int}(K_j)/d$ and $k_{F,j}=\operatorname{Tr}_{\rm int}[(F\otimes I)K_j]/d$.

Twirling $K$ by the Pauli centralizer leaves precisely $I\otimes k_0+Z\otimes k_Z$, because the only Pauli strings commuting with the whole centralizer are $I,Z$ up to phase. Inserting the surrounding $R_j$ rotations gives $W_j\otimes k_{0,j}+I\otimes k_{\bar W_j,j}$ for $A$-first forward use. In the other order or polarity the two $W$'s can exchange roles, which changes the overall sine amplitude's sign. The two marginals $F=Z$ and $F=V$ have the same uniform signed nonidentity Pauli law. The drive symmetry removes cosine–sine cross terms.

For a single coherent sector write $a_j,b_j$ for the following amplitude operators. They carry a private orthogonal label $F$, with its probability square root, and the last physical address $j$:

$$
a_j=\bigoplus_F\sqrt{p_F}\,|j\rangle(F\otimes k_{0,j})T_j,\qquad
b_j=\bigoplus_F\sqrt{p_F}\,|j\rangle(I\otimes k_{F,j})T_j.
$$

Keep the different polarity and classical first-site flags in disjoint private sectors. The two coherent Kraus rows in the null experiment are therefore $\sqrt{1-q}\sum_j(a_j+b_j)$ and $\sqrt q\sum_j(a_j-b_j)$. In the marked experiment only the second row's amplitude at $j=m$ changes sign. Wherever the overall sine row changes sign with the orientation or polarity, choose its Kraus phase consistently for the null and marked experiment.

For any input $\psi$, including a reference, the small amplitude satisfies

$$
 \sum_j\|b_j\psi\|^2\le \frac{\|\psi\|^2}{d^2-1}.
 \tag{1}
$$

Indeed, Parseval in the normalized Pauli basis gives $\sum_{F\ {\rm unsigned}}k_{F,j}^\dagger k_{F,j}=\operatorname{Tr}_{\rm int}(K_j^\dagger K_j)/d\preceq I$. Averaging over nonidentity strings gives the denominator $d^2-1$. Summing the entrance weights $\|T_j\psi\|^2$ over *all* addresses and both first polarities costs at most $\|\psi\|^2$, as these are disjoint components before the first unknown contact. A classical choice of order also has disjoint flags.

## A lower bound using the physical channel directly

Put $\tau=1-2q$, $\lambda=2\sqrt{q(1-q)}$, and $r=q/(1-q)$, for $0<q<1$. Rotate the two private Kraus labels by the real orthogonal matrix whose rows are $(\sqrt{1-q},\sqrt q)$ and $(\sqrt q,-\sqrt{1-q})$. At each last address the resulting pair of amplitudes is

| Last address | First row | Second row |
|---|---|---|
| Null, or $j\ne m$ | $a_j+\tau b_j$ | $\lambda b_j$ |
| Marked, $j=m$ | $\tau a_j+b_j$ | $\lambda a_j$ |

For each $m$, keep a subnormalized part of the **physical marked channel** by discarding its entire second row and every exposed sector containing $m$. Keep the complete first row, including at $m$, and every other sector. These are Kraus deletions. The resulting completely positive map remains dominated by the physical one after adjoining a reference or composing the next completed packet. The second row must be dropped at **all** addresses in this construction. Dropping it only at $m$ would modify coherences between addresses within a single Kraus row.

Let $\alpha$ be the unit null vector and $\beta_m$ the retained marked vector, with all private Kraus labels held out of future controls. Track $h_m=\|\alpha-\beta_m\|^2$. Apply the null isometry to both incoming vectors as a starting point for calculating one packet's change. On a subspace discarded by the marked map, the change is at most the squared norm of the corresponding null output, since $\|A\|^2-\|A-B\|^2\le\|A\|^2$.

For the exposed sectors write $e$ for their combined null probability. Each one can contain at most two marks, so their total contribution to $\sum_m\Delta h_m$ is at most $2e$. For the deleted second row, (1) gives an additional total contribution at most $M\lambda^2/(d^2-1)$.

It remains to bound the first row at the changed address. Set $A=(a_m+\tau b_m)\alpha$, $B=(a_m+\tau b_m)\beta_m$, and $y=b_m\beta_m$, using the incoming vectors here. The retained marked amplitude is $\tau B+\lambda^2 y$. Completing the square gives

$$
\|A-\tau B-\lambda^2 y\|^2-\|A-B\|^2
=\|\sqrt r A-\lambda y\|^2
 -\lambda^2\left\|B-\frac{A}{1+\tau}-\tau y\right\|^2 .
\tag{2}
$$

Let $L=\sum_m\|A_m\|^2$, the null probability in the first row. It satisfies $L+e\le1$. The inputs $\beta_m$ can differ for every $m$; nevertheless (1) and $\|\beta_m\|\le1$ give $\sum_m\|y_m\|^2\le M/(d^2-1)$. With $X=\sqrt{M/(d^2-1)}$, the sum of the first terms in (2) is at most $(\sqrt{rL}+\lambda X)^2$ by Cauchy–Schwarz. Combining all three contributions yields

$$
\sum_m\Delta h_m\le C,\qquad
C=\max\{2,r\}+4q X+8q(1-q)X^2 .
\tag{3}
$$

To finish, let $p_m$ be the probability the null declares $m$. The physical marked state has probability at most $\delta$ of returning any other outcome when worst-case error is at most $\delta$. The retained vector outside outcome $m$ therefore has norm at most $\sqrt\delta$; the null vector there has norm $\sqrt{1-p_m}$. Since $\sum_m p_m\le1$ and $[\sqrt{1-p}-\sqrt\delta]_+^2$ is decreasing and convex in $p$, summing the final distances and applying (3) gives

$$
 \boxed{N_{\rm fixed}\ge
 \left\lceil \frac{M[\sqrt{1-1/M}-\sqrt\delta]_+^2}
 {\max\{2,q/(1-q)\}+4q\sqrt{M/(d^2-1)}+8q(1-q)M/(d^2-1)}
 \right\rceil .}
$$

The null is a mathematical reference. The search task may promise that exactly one mark exists. For fixed $q,\delta$ in the interior and growing $M$, the denominator is $O(1+M/d^2)$. This proves the stated scaling. At fixed internal dimension, this bound alone leaves the asymptotic ordinary search complexity open.

## Retaining part of the second Kraus row

One can improve the lower bound for smaller internal registers by multiplying the *whole* second marked row by a real $0\le t<1$, in each matched sector. This is a legitimate private Kraus filter even on a coherent address. Keep the exposed-sector filter and the first marked row as above. With $X=\sqrt{M/(d^2-1)}$, the proof works with the smaller of (3) and any of the constants

$$
 C(t)=\max\!\left(2,\frac{r+t^2}{1-t^2}\right)
 +X\min\!\left(4\sqrt q,\ 4q+\frac{2\lambda^2}{\sqrt{d^2-1}}\right)
 +\lambda^2 X^2\frac{1-t}{1+t}.
$$

To check this, write $(A,D)$ for the two null outputs on rail $m$ from $\alpha$, and $(B,\lambda y)$ for those from the incoming shadow $\beta_m$, with $y=b_m\beta_m$. The physical marked outputs before attenuation are the orthogonal reflection $(\tau B+\lambda^2y,\lambda B-\tau\lambda y)$. On that rail the increase in squared distance is at most

$$
 \frac{\|\sqrt r\, A-tD\|^2}{1-t^2}
 +2\lambda\,\Re\langle D-\sqrt r\, A,y\rangle .
$$

For an algebraic verification, put $z=B-\tau y$. After subtracting the two squared distances the $z$-dependent terms are $2\lambda\Re\langle\sqrt r A-tD,z\rangle-(1-t^2)\lambda^2\|z\|^2$. Completing their square gives the displayed bound. At unmarked rails only the second row changes; the increase is bounded by $(1-t)/(1+t)$ times its null probability. Summing over marks costs at most $\lambda^2 X^2(1-t)/(1+t)$ using (1). The first term on marked rails is at most $(r+t^2)/(1-t^2)$ times the null mass there across both rows. This mass is disjoint from the exposed sectors. For the cross term, the collection of $y_m$ from the different shadows has norm at most $X$; the combined null collection satisfies $\|(A,D)\|\le1$ and $\|D\|\le\lambda/\sqrt{d^2-1}$. Applying both Cauchy–Schwarz bounds gives exactly the minimum in $C(t)$.

Writing $s=(1-t)/(1+t)$, the fraction $(r+t^2)/(1-t^2)$ becomes $(r+1)(s+1/s)/4+(r-1)/2$. Choosing $s=\min\{1,\sqrt{r+1}/(2\lambda X)\}$ bounds $C(t)$ by $O(1+X)$ for fixed $q$. Consequently the ordinary cost is **$\Omega(\min\{M,d\sqrt M\})$**. For fixed $d$ and $M\to\infty$, the coefficient of $X$ in this upper bound on per-packet progress is at most $2\sqrt q+\min(4\sqrt q,4q+2\lambda^2/\sqrt{d^2-1})$. The switched fixed-deadline success formula tends to $\sin^2(2cq)$ at $N/\sqrt M\to c$, by concentration of the binomial mark count. At $d=8$ and the stated $q$, the 95% ordinary deadline has limiting lower coefficient **greater than 1.065** times $\sqrt M$; the switched protocol attains any coefficient just above **1.0191** on the first rising fringe. Thus three internal qubits suffice for a fixed-factor separation at large $M$. The optimal fixed-dimension search cost and constant remain open.

The following finite lower bounds use the explicit displayed $t$, without assuming a numerical minimizer is exact. The companion verifier uses rational upper bounds on every denominator and a lower bound on the numerator.

| $M$ | $d$ | $t$ | Switched packets, ideal | Ideal fixed order needs at least |
|---:|---:|---:|---:|---:|
| 1,024 | 16 | 0.417 | 34 | 65 |
| 1,024 | 128 | 0.139 | 34 | 228 |
| 4,096 | 8 | 0.799 | 67 | 68 |
| 4,096 | 32 | 0.416 | 67 | 262 |
| 4,096 | 256 | 0.139 | 67 | 913 |

## Finite packet counts and destructive loss

The entries are rigorous 95% ordinary lower bounds from the boxed expression. The ideal switched deadlines are 34 and 67 packets respectively. For each row the first dimension shown where the ordinary lower bound exceeds that deadline is 16 or 32.

| Locations $M$ | $d=8$ | $d=16$ | $d=32$ | $d=64$ | $d=128$ | $d=256$ | $d=512$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,024 | 15 | **43** | 96 | 164 | 223 | 262 | 284 |
| 4,096 | 18 | 60 | **171** | 384 | 655 | 891 | 1,047 |

The same flag supports restarting after destructive loss. With 5% loss and 0.5% errors in recording surviving flags, the 1,024-location receiver reaches 95.0443% by packet **194**. An ideal fixed-order receiver using the same $d=128$ aperture needs **at least 223**. With 5% loss and 1% flag errors, 4,096 locations take **780** switched packets for 95.0105%, compared with **at least 891** at $d=256$. These are the smallest powers of two at which this proof certifies the respective restart comparisons. The receiver bound includes all losses, restarts and candidate verifications. It assumes that lost packets are flagged and the loss is independent of address; the visibility model must support the stated classical flag-error probabilities. [Restart procedure, error model and deadline calculation](../../05-oracles/restarting-a-lossy-phase-search.md)

At fixed 5% destructive loss and 0.5% flag errors, that restart analysis also gives an asymptotic 95% upper coefficient below $0.158M$ packets. With $d\ge2\sqrt M$, (3) gives a limiting ordinary lower coefficient of at least $0.1599357M$. Thus this specified lossy comparison retains a constant-factor gap even at the smaller internal dimension. The ideal, lossless comparison has the stronger square-root versus linear scaling. Both comparisons count packets and require independent hidden masks across the aperture. The target dimension, mask hardware and coherent routing cost grow in the stated families. [Exact arithmetic for the packet bounds and square completion](check_stationary_pauli_progress.py)
