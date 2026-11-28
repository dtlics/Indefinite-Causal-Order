# Reset-rate precision with the conventional lag optimized

Set the precession to zero and estimate the director-reset rate $r$ at an operating value $r_0$. Define $y=r_0L$ and $p=e^{-y}$ at lag $L$. A pair consumes $L+H$, where $H$ charges both field interactions, routing, and readout. The local information below holds the physical lag and overhead fixed when differentiating. Assume $r_0 H=1/10$, independent freshly drawn pairs, calibrated pulse scale, and identical throughput outside these charged times.

Writing $u=0.771302$, the rational certificate for the dephaser pair gives the ordered upper bound
$$
F_t^{\rm ord}\leq \frac{u}{\min(4t,4(1-t)/3)},\qquad t=2(1-p)/3 .
$$
Multiply by $(2Lp/3)^2$ and divide by $L+H$. The dimensionless upper bound on the ordered information rate times $r_0$ is
$$
\begin{cases}
\displaystyle\frac{u}{6}\frac{y^2e^{-2y}}{(1-e^{-y})(y+0.1)}, &p\ge5/8,\\[4pt]
\displaystyle u\frac{y^2}{(e^{2y}+2e^y)(y+0.1)}, &p\le5/8.
\end{cases}
$$
In the first case, $1-e^{-y}\ge y e^{-y/2}$. The maximum of $f(y)=e^{-3y/2}y/(y+.1)$ occurs at $y(y+.1)=1/15$, whose solution lies between $0.212$ and $0.214$. Therefore $f(y)\le0.214/[0.314(1+0.318+0.318^2/2)]<1/2$.

In the second case $y\ge\log(1.6)>0.3$. Cubic Taylor bounds give $e^{2y}+2e^y-11y\ge(y-3/4)^2(5y/3+11/2)+5y/16-3/32\ge0$. For $y\le1.1$ one has $y/(y+.1)\le11/12$. Beyond $1.1$, the rate upper bound decreases since the log derivative of $y^2/(y+.1)$ is $(y+.2)/[y(y+.1)]\le1$, while that of $e^{2y}+2e^y$ exceeds one. Hence every nonnegative lag obeys $r_0 R_{\rm ord}\le u/12=0.0642751667\ldots$. The bound also holds at total charged time for mixtures over predetermined lag schedules. Each pair's gauge has zero cross term, including with quantum memory between consecutive fresh pairs.

The switched receiver has $F_p^{\rm sw}=1/[2(2+p)(1-p)]$. Choose $p=4/5$, equivalently $y=\log(5/4)$. Then
$$
r_0 R_{\rm sw}=\frac{4y^2}{7(y+0.1)}=0.08805\ldots .
$$
This certifies more than 36.98% extra information per total time compared with every ordered choice of lag at the operating rate, after charging the same overhead per pair. An unknown rate needs a preliminary coarse estimate to place the lag. This is a local operating-point comparison. The bound describes serial acquisition of pairs with charged waits. Pipelining independent samples, access to running field logs, and separately optimized interrogation lengths change the cost model.
