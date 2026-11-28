# Fixed-window detection of two correlated Gaussian displacements

Each device adds a prescribed classical force to one normalized bosonic mode. Its unitary is $D(\alpha)$ or $D(\beta)$. The null has $\alpha=\beta=0$. The signal has a zero-mean circular complex Gaussian vector with $\mathbb E|\alpha|^2=\mathbb E|\beta|^2=s$ and $\mathbb E[\alpha^*\beta]=c=rs$ real. The proof takes $0\le r<1$, treats a single frozen pair, and counts one forward call per device. A zero false-alarm probability is required. The tested mode is in the vacuum before each call **under the null**. Under the signal the receiver can retain all excitations created by the first device. The accessible mode can be swapped with memory or replaced between calls. We allow arbitrary nonradiative memory and controls consistent with the null-vacuum condition.

## The switch and the ordinary test

With a vacuum sensing mode and balanced order qubit, the switched target for a given draw is $|\alpha+\beta\rangle$. The control phase difference is $2\operatorname{Im}(\beta\alpha^*)$. The null is the single state $|0,+\rangle$, and the optimal zero-false-alarm rule projects onto its complement. The miss probability is

$$
P_{\rm sw}=\mathbb E\!\left[e^{-|\alpha+\beta|^2}
                 \cos^2(\operatorname{Im}(\beta\alpha^*))\right]
=\frac12\left[\frac1{1+S}+\frac1{1+S+H}\right],
\qquad S=2(s+c),\quad H=s^2-c^2 .
$$

To check the integral, put $\gamma=\alpha+\beta$ and $\xi=(\beta-\alpha)/2$. They are independent circular Gaussians of variances $S$ and $(s-c)/2$. Averaging the relative phase over $\xi$ gives $\exp[-(s-c)|\gamma|^2/2]$. The same formula holds with $S=\mathbb E|\alpha+\beta|^2$ and $H=\det\operatorname{Cov}(\alpha,\beta)$ for unequal variances and real covariance. For independent draws, a conventional receiver using two fresh vacuum probes has miss $(1+s)^{-2}$, strictly below $P_{\rm sw}$ for $s>0$.

In fixed order, purify the initial memory as $|e\rangle$ and the intervening instrument as an isometry $V$. Under the null $V|0,e\rangle=|0,f\rangle$. An optimal final zero-false-alarm measurement can accept every state orthogonal to the purified null. The miss probability is therefore at least the expected squared modulus of

$$
e^{-(|\alpha|^2+|\beta|^2)/2}
\sum_{m,n\ge0}\frac{\alpha^n(-\beta^*)^m}{\sqrt{m!\,n!}}\langle m,f|V|n,e\rangle .
$$

The Gaussian law is invariant under simultaneous phase rotation of $\alpha,\beta$. Terms with different $n-m$ become orthogonal in this squared norm. Keep just its nonnegative $n-m=0$ contribution. Set $w=\alpha\beta^*$ and $z_n=\langle n,f|V|n,e\rangle$. Then $z_0=1$, $|z_n|\le1$ and

$$
P_{\rm ord}\ge\mathbb E\, e^{-|\alpha|^2-|\beta|^2}|F(w)|^2,\qquad
F(w)=\sum_{n\ge0}\frac{z_n(-w)^n}{n!}.
$$

This argument covers arbitrary quantum memory and intermediate measurements. It only requires a vacuum drive input on the null. Both possible definite orders have the same bound by symmetry, including initial classical randomization. Control or readout that provides a classical record of the individual forces is extra access. If a fixed but unknown frequency bin is active, condition on that bin and include all other modes in the memory. The same bound holds for each bin and their mixtures.

## An exact optimal ordinary receiver

Let $H=s^2-c^2$, $B=(1+s)^2-c^2$, and suppose $q=c/H\le1$. Under the weighted inner product above the generating function is

$$
J(x,y)=\mathbb E\exp[-|\alpha|^2-|\beta|^2-xw-y\bar w]
       =\frac1{B+c(x+y)-Hxy}.
$$

In particular, $J(x,q)=1/(B+cq)$ is independent of $x$. Every monomial $w^n$ with $n\ge1$ is therefore orthogonal to $e^{-qw}$. The difference $F(w)-e^{-qw}$ has zero constant coefficient. Its orthogonality follows term by term since $2|w|\le|\alpha|^2+|\beta|^2$ and all coefficient magnitudes in $F$ are bounded as above. The squared norm of $F$ is at least that of $e^{-qw}$.

An ordinary receiver attains equality. After the first displacement, put a beamsplitter of amplitude transmission $q$ between the driven mode and a vacuum memory. The second device displaces the transmitted arm. The two final coherent amplitudes are $q\alpha+\beta$ and $\sqrt{1-q^2}\,\alpha$ up to a known port sign. Count both outputs and accept the null only for two vacua. The resulting exact optimum is

$$
P_{\rm ord,opt}=\frac1{B+c^2/H}\qquad(c/H\le1).
$$

At $s=0.36$, $r=0.30$, the optimal beamsplitter amplitude is $q=0.9157509$. The ordinary miss is $0.5163056824$ and the switched miss is $0.5016995066$.

## The full false-alarm tradeoff

There is a stronger operator bound. Write $a=s/H$, $q=c/H$, $\ell=|\alpha|^2+|\beta|^2$, and let $|\psi_{\alpha\beta}\rangle$ denote the entire purified ordinary output. For order $\alpha$ first, use the complex weight

$$
\bar v(\alpha,\beta)=e^{-\ell/2-q\alpha^*\beta}.
$$

Multiplying the original Gaussian density by this weight leaves a function proportional to $e^{-(a+1/2)\ell+q\alpha\beta^*}$. At the first port, $D(\alpha)|0\rangle=e^{-|\alpha|^2/2}\sum_n\alpha^n|n\rangle/\sqrt{n!}$. Integrate radially over $\alpha$ while holding $\beta$ fixed. Every positive power vanishes since $e^{q\alpha\beta^*}$ is analytic in $\alpha$. The only term left is the vacuum and the scalar integral $\pi/(a+1)$. The intermediate instrument now evolves the null input, so the second port also receives vacuum. The remaining radial integral over $\beta$ again leaves the null state. Including the Gaussian normalization,

$$
\mathbb E[\bar v\,|\psi_{\alpha\beta}\rangle]=M|\psi_0\rangle,\qquad
\mathbb E|v|^2=M=\frac1{H(a+1)^2}=\frac1{B+c^2/H}.
$$

Vector Cauchy–Schwarz gives $\rho_1=\mathbb E|\psi_{\alpha\beta}\rangle\langle\psi_{\alpha\beta}|\succeq M\rho_0$. The bound survives discarding inaccessible registers. For independent fixed pairs the product of these weights gives $M^m\rho_0$ after $m$ pairs. Integrating encounters in chronological order also permits interleaved pairs when each incoming null mode is vacuum. For a recorded classical branch, fix its encountered order and conjugate the relevant weights for reversed pairs. The argument holds on each unnormalized branch and summing preserves the bound. It assumes the force acts even on the vacuum entering its named port.

Consequently at false-alarm probability $f$ every ordinary receiver has hit probability at most $1-(1-f)M^m$. When $q\le1$ the beamsplitter receiver attains equality by declaring a signal on any photon and randomizing on no clicks. The standard switch has the analogous attainable curve with $P_{\rm sw}^m$. Its null is an eigenstate of its signal output: joint phase rotation eliminates vacuum–excited coherences, and exchanging $\alpha,\beta$ eliminates the off-diagonal between the two order-control outcomes in the vacuum sector. The result here concerns independent pairs and an ideal vacuum null. It does not supply the likelihood for a thermal force present on every window.

## A certificate for stronger correlations

Weight the Gaussian law by $e^{-|\alpha|^2-|\beta|^2}$. Its total mass is $1/B$ with $B=(1+s)^2-c^2$. The normalized law has equal variances $t=(s+s^2-c^2)/B$ and covariance $x=c/B$. Let $\mathbb E'$ denote this tilted expectation. Its generating function is

$$
\mathbb E'e^{u w+v\bar w}=[1-x(u+v)-(t^2-x^2)uv]^{-1}.
$$

With $G=1-w$, the inequality $|F|^2\ge2\operatorname{Re}(\bar G F)-|G|^2$ removes the unknown isometry. In particular,
$\mathbb E'[\bar G w^n]/n!=x^{n-1}[x(1-x)-nt^2]$ for $n\ge1$. Allow each $z_n$ its worst phase. This proves

$$
P_{\rm ord}\ge L=\frac{1-t^2-x^2-2\sum_{n\ge1}x^{n-1}|x(1-x)-nt^2|}{B}.
$$

All displayed series are absolutely integrable. The certified sum is two geometric sums split at $n=\lfloor x(1-x)/t^2\rfloor$. At $s=9/40,\ r=23/100$, the rational certificate gives $L=0.6427801572$ and $P_{\rm sw}=0.6340715287$. Here $c/H>1$, so the optimal-beamsplitter proof above does not establish the exact ordinary optimum.

An elementary ordinary receiver feeds the same vacuum mode through both devices and counts photons, with miss $1/(1+S)$. The switch's fractional increase in hit probability over even this receiver is $(1-r)s/[4(1+2(1+r)s+(1-r^2)s^2)]$, at most $1/16$ over all $s\ge0,\ 0\le r<1$. The probe-energy restriction also matters. An ordinary receiver injecting $|1\rangle$ on a tagged fraction $p$ of trials, vacuum otherwise, detects a change in photon number. It has miss $1/(1+S)-2pS/(1+S)^3$. It catches up to the vacuum switch at $p=H(1+S)^2/[4S(1+S+H)]$, or $0.05748$ in the $s=0.36$, $r=0.30$ example. Optimization of both receivers at equal positive injected energy is a different problem. [Exact certificate and quadrature verification](../../03-models/check_dark_matter_cavities.py)
