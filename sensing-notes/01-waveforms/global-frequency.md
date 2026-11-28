# Learning an unknown line center over a wide frequency band

The line center can be genuinely unknown. In the passive, independently masked phase-diffusion model, suppose it lies anywhere in $[-W,W]$. At fixed positive visibility, survival and confidence, learning it to angular-frequency accuracy $\sigma\lesssim D$ requires **order $D/\sigma^2$ serial exposure with the switch and order $dD/\sigma^2$ with ordinary access**. Here $D$ is the phase diffusion rate and $d$ counts possible side rails. The delay resolution must scale with $1/W$, and wider bands require more short exposures. This result charges their duration. A nonzero cost per fresh specimen adds to the experiment's elapsed time.

Each specimen traps the two endpoint phases of an interval, with a fresh, private uniform phase offset common to that pair. The apparatus supplies each forward operation once, with a single photon. The interval is charged and committed before any route-sensitive operation. An ordinary receiver may retain quantum memory, interleave the held readings and choose future delays after earlier results. A persistent, directly trackable clock permits a different ordinary experiment. [Physical model, timing requirements and clock counterexample](phase-diffusion.md)

## A finite estimate with no choice of two announced alternatives

First let $W=D$, with $D$ calibrated. Use $t=1/(2D)$ and measure the sine quadrature. Assign a zero value to a flagged erasure. Its mean is $b\sin(\omega t)$, where $b=\eta v e^{-1/2}$, and its second moment is $\eta$. Divide the sample average by $b$, clip to $[-\sin(1/2),\sin(1/2)]$ and take the arcsine divided by $t$. Over the *whole* allowed band its worst-case mean-square error satisfies

$$
\sup_{|\omega|\le D}\mathbb E(\hat\omega-\omega)^2
\le \frac{4eD^2}{N\eta v^2\cos^2(1/2)} .
$$

For an ordinary receiver the frequency information is at most $2T/(dD)$ regardless of its delay choices. Apply the Bayesian Cramér–Rao inequality with prior $\cos^2[\pi\omega/(2D)]/D$ on $[-D,D]$. The density vanishes at the endpoints and its prior information is $\pi^2/D^2$. The minimax mean-square error is at least $[2T/(dD)+\pi^2/D^2]^{-1}$. [Information bound for the ordinary ports](phase-diffusion.md)

At $d=128$, $\eta=0.80$, $v=0.90$, a switch guarantees **RMS error at most $0.1D$ with 2,179 observations**, consuming $1{,}089.5/D$. Any ordinary strategy giving the same guarantee over the full interval needs at least **$5{,}768.35/D$**. No frequency-dependent feedback or long-lived quantum memory is needed for this example.

## Resolving ambiguity when the band is much wider

Take $t_*=1/(2D)$ and $t_j=2^{j-L}t_*$, $j=0,\ldots,L$, where $L=\max(0,\lceil\log_2(4Wt_*/\pi)\rceil)$. The shortest delay places every possible phase in $[-\pi/4,\pi/4]$. At each delay estimate the sine and cosine with separate switched photons and take their phase angle. Use the principal angle at the first delay. At each subsequent delay pick the multiple of $2\pi$ that makes the estimated phase closest to twice the preceding unwrapped estimate. This uses the established multi-delay principle of quantum phase estimation. Here the unknown evolution is diffusive and each pair has independent disorder. [Higgins et al.](https://arxiv.org/abs/0709.2996) · [Robust phase estimation](https://arxiv.org/abs/1502.02677)

For an explicit confidence guarantee, put $b=\eta v e^{-1/2}$ and let the total failure allowance be $\beta<1/2$. At delay $j$, use the following number of observations **per quadrature**:

$$
\beta_j=\beta\,2^{-(L-j+2)},\qquad
m_j=\left\lceil 32 b^{-2}\log(4/\beta_j)\right\rceil .
$$

The two true quadratures form a vector of length at least $b$. Hoeffding's inequality puts both estimates within $b/4$ in their respective coordinates except with probability $\beta_j$. The measured angle then differs from the true one by less than $\pi/6$. If the previous angle is good, its doubled error plus the new angle error is less than $\pi/2$, which selects the correct branch. The sum of the allocated failure probabilities is at most $\beta/2$. This allocation protects the shortest delays most strongly, since an early wrap error could shift the answer across much of the band.

All coarse measurements together cost at most

$$
2\sum_j t_jm_j\le4t_*\,[1+32 b^{-2}(\log(16/\beta)+\log 2)] .
$$

The bound follows from $\sum_{k\ge0}2^{-k}=2$ and $\sum_{k\ge0}k2^{-k}=2$. It is independent of $W$. The **number** of coarse measurements grows as $O(b^{-2}[(L+1)^2+(L+1)\log(1/\beta)])$. A clock that cannot implement the shortest delay, finite optical bandwidth, and setup time per record limit the usable frequency range.

For precision, center a final sine-quadrature measurement on the coarse estimate at $t_*$. Conditional on correct unwrapping the true residual lies in $[-\pi/6,\pi/6]$. Clip to this interval in sine coordinates before inversion. The inverse slope is bounded by $2/\sqrt3$, so

$$
n=\left\lceil\frac{8\log(4/\beta)}{3 b^2(t_*\sigma)^2}\right\rceil
$$

further measurements make the probability of angular-frequency error greater than $\sigma$ at most $\beta/2$ on that branch. Together this yields the stated exposure upper bound uniformly over the unknown frequency for fixed $\eta,v,\beta$.

## Why both exposure scalings are tight

An estimator that succeeds everywhere must distinguish any two frequencies $3\sigma$ apart inside its band. The binary lower bound gives ordinary exposure at least $2dD\arcsin^2(1-2\beta)/(9\sigma^2)$, provided $2W\ge3\sigma$. The ordinary guessed-route circuit also supplies a matching upper bound. Attempt each scheduled delay on freshly masked samples until its route herald succeeds. The success probability is $1/d$ regardless of the phase. On success the logical qubit carries the exact switched phase. Expected exposure is $d$ times the ideal switched schedule, since unsuccessful delays are still charged. Markov's inequality gives a fixed time cap at the desired constant confidence by reserving half the failure allowance for a timeout. Thus the dimension factor is optimal even for broad-band learning.

For a lower bound on the switch itself, grant the receiver the unwrapped physical Brownian increment from each specimen. A Gaussian variable of mean $\omega t$ and variance $2Dt$ has frequency information $t/(2D)$. Summing these budgets and applying the same binary angle test gives exposure of order $D/\sigma^2$. This argument assumes fresh, independent increments, parameter-independent masks and no other frequency-dependent signal in the hardware.

The finite comparison and coarse delay budget are reproducible. [Numerical and unwrapping checks](check_global_frequency.py)
