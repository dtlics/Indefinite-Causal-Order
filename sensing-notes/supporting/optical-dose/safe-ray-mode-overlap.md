# How the return mode changes the damage per decision

A polarization-selective specimen may send the surviving photon into slightly different output modes depending on which input it accepts. This changes how quickly additional visits improve a damage-free decision. For a lossless accepted input and ten permitted visits, the exact probability of an intact, error-free report is **90.91% for orthogonal outputs**, **99.42% at output amplitude overlap \(1/2\)**, and **99.95% for identical outputs**. All three results use an ordinary interferometer with one photon. [Common-output receiver and damage model](safe-ray-receiver.md)

Let $T_0=\sqrt t\,|o_0\rangle\langle a|$ and $T_1=\sqrt t\,|o_1\rangle\langle b|$, with orthonormal input modes $a,b$, normalized collected outputs $o_i$, and accepted-mode intensity transmission $0<t\le1$. Choose the phase convention for the two calibrated input rays so that the output amplitude overlap is $\gamma=|\langle o_0|o_1\rangle|$. A phase-stable bypass remains available. Both return modes and their coherent superpositions must be accessible between visits. Random phase noise or an environment that records the outgoing mode would require a different model.

Let $e_N$ denote the optimal worst-case probability of failing to issue an unambiguous intact report with at most $N$ visits. Its exact recursion is

$$
\boxed{\qquad e_0=1,\qquad e_{j+1}=\frac{1-t+e_j}{1+t\gamma+e_j}.\qquad}
$$

At $t=1$ this gives $e_N=\gamma/[(1+\gamma)^{N+1}-1]$ for $\gamma>0$, and $e_N=1/(N+1)$ at $\gamma=0$. Any fixed positive coherent overlap gives exponential suppression at sufficiently large $N$. For $N\gamma\ll1$ the suppression is close to the orthogonal-output value. When $t<1$, the limiting failure probability is $(\sqrt{t^2\gamma^2+4(1-t)}-t\gamma)/2$. For example, at $t=.9$ and $\gamma=.9$, ten visits give 89.09% success and arbitrarily many visits approach 89.12%. With $t=1$, achieving 99% confidence requires 99, 9 and 6 visits at $\gamma=0$, $1/2$ and $1$, respectively.

## Bound and receiver

Write $H=(a+b)/\sqrt2$, $D=(a-b)/\sqrt2$. The sum and difference of the two intact hypothesis amplitudes, divided by two, are denoted $\xi$ and $\zeta$. Set $k=t(1+\gamma)/4$, $l=t(1-\gamma)/4$. The symmetric and antisymmetric combinations of the return modes define orthogonal output directions $O_+$ and $O_-$. At $\gamma=1$ the antisymmetric term vanishes. Up to mode phases the sample gives

$$
\begin{aligned}
\xi'_{\rm sig}&=\sqrt{k}\,O_+(\xi_H+\zeta_D)+\sqrt{l}\,O_-(\xi_D+\zeta_H),\\
\zeta'_{\rm sig}&=\sqrt{l}\,O_-(\xi_H+\zeta_D)+\sqrt{k}\,O_+(\xi_D+\zeta_H).
\end{aligned}
$$

Define $b_0=0$ and $b_{j+1}=k(1+b_j)/[1-l(1+b_j)]$. These weights increase and stay at most one. Weighted Cauchy–Schwarz, $\|x+y\|^2\le(1+b_j)(\|x\|^2+\|y\|^2/b_j)$, shows that $\|\xi_j\|^2+\|\zeta_j\|^2/b_j$ never exceeds one. At the first visit use $\zeta_0=0$. In detail, the larger coefficient on the two output terms is $l+k/b_{j+1}=1/(1+b_j)$. Bypass components also obey the bound because $b_{j+1}\ge b_j$. In the $n$-photon incident sector the corresponding coefficient is $t^n[(1+1/b_{j+1})+(1/b_{j+1}-1)\gamma^n]/4$ for $n\ge1$. It is at most the one-photon value. The vacuum sector passes through unchanged. This extends the bound to arbitrary photon-number distributions, memory and intervening controls on the exposed modes.

Disjoint conclusive labels contribute at least half the mean reporting probability to each of $\|\xi_N\|^2$ and $\|\zeta_N\|^2$. Hence $q_N\le 2b_N/(1+b_N)$. Substituting $e=(1-b)/(1+b)$ gives the displayed recursion.

To attain the bound, keep the common and signed amplitudes in orthogonal known modes, with norms $x_j,z_j$. Before the next visit use a lossless rotation to store $\sqrt{x_j^2-A_j^2}$ in the bypass and put common amplitude $A_j$ into $D$, while directing all of the signed amplitude $z_j$ into $H$. On return, the common amplitude occupies a known combination of the bypass and $O_-$, perpendicular to the signed component in $O_+$. Their new norms obey

$$
x_{j+1}^2=x_j^2-A_j^2+l(A_j+z_j)^2,\qquad z_{j+1}=\sqrt{k}(A_j+z_j).
$$

Start the backward design with $z_N^2=b_N/(1+b_N)$, set $A_j=z_{j+1}/[\sqrt{k}(1+b_j)]$ and $z_j=b_j A_j$. This saturates the weighted bound at each stage and gives equal final norms $x_N=z_N$. Every rotation is feasible. In fact $A_{N-1}^2=1/\{(1+b_{N-1})[1+(k-l)(1+b_{N-1})]\}\le1/(1+b_{N-1})$. Earlier $A_j$ are no larger since $A_{j+1}^2/A_j^2=[1-l(1+b_j)]^2/k\ge1$. The last inequality follows from $1-2l\ge(1+\gamma)/2\ge\sqrt{k}$. Therefore $A_j^2\le1/(1+b_j)$, precisely the condition $A_j^2\le x_j^2$ under the saturated norm bound. The final intact states are orthogonal and have common squared norm $q_N$. All controls follow the predetermined schedule.

The checker uses the two physical, overlapping output vectors to propagate each hypothesis separately. It compares the resulting readout, loss and normalization against the recursion. [Numerical mode-overlap check](check_safe_ray_overlap.py)
