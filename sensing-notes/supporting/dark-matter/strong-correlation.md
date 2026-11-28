# The optimal ordinary receiver for stronger force correlations

**The largest relative increase in detection probability anywhere in the equal-strength, positively correlated Gaussian-force model is 3.02320437%.** It occurs at $s\simeq0.360335$ photons per exposure and $r\simeq0.294014$, where the optimal ordinary receiver uses a beamsplitter. In the complementary range $q=c/H>1$, with $c=rs$ and $H=s^2-c^2$, the sharp upper limit is **2.95085%**. A photon-number-conditioned memory operation matters in this range. For example, at $s=0.2$, changing $r$ from 0.56540 to 0.56541 reverses which instrument detects the force more often. These comparisons use the standard balanced switch, fixed exposures, vacuum at both null encounters, and zero false alarms. [Two-cavity model and assumptions](../../03-models/axion-cavities.md) · [Beamsplitter optimum](paired-force-bound.md)

## A realizable and convergent optimization

Let $w=\alpha\beta^*$ for the two Gaussian forces and $\ell=|\alpha|^2+|\beta|^2$. The ordinary miss probability has exact optimum

$$
P_*=\min_{z_0=1,\ |z_n|\le1}\mathbb E\!\left[e^{-\ell}\left|
\sum_{n\ge0}z_n(-w)^n/n!\right|^2\right].
$$

The lower bound for arbitrary quantum memory follows by rotating both complex forces through a common phase and keeping the nonnegative contribution with equal incoming and outgoing photon numbers. To attain it, use a number-conditioned ancilla rotation $|n,0\rangle\mapsto|n,f_n\rangle$ with $\langle0|f_n\rangle=z_n$, between the two force exposures. Project the final cavity and ancilla jointly onto their initial vacuum state. This realizes each sequence without injecting a probe photon on the null. Real coefficients suffice because the covariance is real and the kernel is positive semidefinite. Number-selective phase control has been demonstrated in a circuit-QED cavity. The proposed receiver also requires sufficient selectivity and fidelity for its occupied Fock levels. [Derivation of the causal lower bound](paired-force-bound.md) · [Number-selective phase-gate experiment](https://doi.org/10.1103/PhysRevLett.115.137002)

There is a useful sum of squares. Write $B=1+2s+H$, $d=B+c^2/H$ and $\lambda=H/d$. Completing the Gaussian weight leaves independent circular variables and the analytic function $e^{qw}\sum_n z_n(-w)^n/n!$. Angular integration gives

$$
P(z)=\frac1d\sum_{n\ge0}\lambda^n
\left|\sum_{j=0}^n {n\choose j}(-q)^{n-j}z_j\right|^2.
$$

For $q\le1$, $z_j=q^j$ makes every square beyond the first zero. For $q>1$, the first two terms alone give $P_*\ge d^{-1}+H(q-1)^2/d^2$. Retaining more squares gives finite convex lower bounds converging to $P_*$ by compactness of the coefficient intervals. The physical upper bound uses a finite list of ancilla rotations and one common rotation for the remaining Fock levels.

The verifier certifies its numbers in the original Gram matrix, with $Q_{nm}=[x^ny^m]\,(B+c(x+y)-Hxy)^{-1}$. For a finite trial $z$, padded with zeros, $U=z^TQz$ is achievable. Set $h=Qz$. Positivity of the Gram matrix gives $P_*\ge2(h_0-\sum_{n\ge1}|h_n|)-U$. The absolute row sums of $Q$ are $\xi^n/(B-c)$ with $\xi=(c+H)/(B-c)<1$. Hence the tail of $\sum|h_n|$ after row $L$ is at most $\xi^{L+1}/(1+2s-2c)$. The same row sums bound the error of an exact finite polynomial minimum through degree $N$ by $2\xi^{N+1}/(1+2s-2c)$. Floating point supplies a candidate receiver. Only exact rational operations certify the output interval.

| Energy $s$ | Correlation $r$ | Optimal ordinary miss, bounded outwards | Switch miss | Lower miss |
|---:|---:|---:|---:|---|
| 0.225 | 0.23000 | [0.6437077324, 0.6437077325] | 0.6340715287 | Switch |
| 0.200 | 0.50000 | [0.6221791915, 0.6221791916] | 0.6192484663 | Switch |
| 0.200 | 0.56540 | [0.6098851885, 0.6098851886] | 0.6098849346 | Switch |
| 0.200 | 0.56541 | [0.6098833019, 0.6098833020] | 0.6098835294 | Ordinary |
| 0.200 | 0.70000 | [0.5842928600, 0.5842928601] | 0.5916675068 | Ordinary |

Continuity guarantees a crossing between the two nearby correlations shown. At $s=0.1$ another crossing lies between $0.44774$ and $0.44777$. These are sign-certified brackets. They do not require assuming that a scan grid captures every crossing. [Reproduce or evaluate another point](check_strong_correlation.py)

## What happens for very weak forces

At fixed $0<r<1$, a particularly simple ordinary receiver takes $z_0=1$ and $z_n=(-1)^{n+1}$ for $n\ge1$. It uses parity and a vacuum-selective phase. Its miss is

$$
P_g=\frac4B-\frac4{B-c}+\frac1{1+2(s-c)}.
$$

It attains all algebraic orders of the optimal weak-signal expansion. To see why, the component $(Qz)_n$ has the sign of $Q_{n0}$ independent of any feasible coefficients whenever $2c^n/B^{n+1}>(c+H)^n/(B-c)^{n+1}$. The minimizing coefficient is then forced to be $(-1)^{n+1}$. At fixed positive $r$, this condition holds up to $N\sim r\log(2)/s$. Replacing the remaining tail of an optimum by the proposed phases changes the cost by at most $4\xi^{N+1}/(1+2s-2c)$, smaller than any fixed power of $s$. Expanding the two explicit miss probabilities gives

$$
P_*-P_{\rm sw}
=\tfrac12(1-9r^2)s^2+(-2+6r+26r^2+6r^3)s^3+O(s^4).
$$

At fixed $0<r<1/3$ the switch wins at sufficiently small $s$. Above $1/3$ the ordinary receiver wins in this limit. At $r=1/3$ the switch still wins, by $28s^3/9+O(s^4)$. In the boundary layer $r=1/3+\kappa s$, the sign changes at $\kappa=28/27$ to leading order. The error estimate is uniform for $r$ near $1/3$.

## A sharp ceiling throughout $q>1$

Even passing an unseeded mode through both devices with no intermediate control attains miss $1/[1+2s(1+r)]$. The relative hit gain of the switch over this receiver equals

$$
G_{\rm serial}(s,r)=\frac{(1-r)s}{4[1+2(1+r)s+(1-r^2)s^2]}.
$$

The stronger ordinary optimum can only lower this gain. In the region $q>1$, $s<r/(1-r^2)$. At fixed $r$, the unconstrained maximum of $G_{\rm serial}$ occurs at $s=1/\sqrt{1-r^2}$. For $r<1/\sqrt2$ the allowed supremum is on the $q=1$ boundary, where the gain is $r(1-r)/[4(1+2r+2r^2)]$. For larger $r$, the unconstrained maximum decreases with $r$. Thus the strongest possible gain in this entire region is bounded by $(\sqrt5-2)/8$, or 2.9508497%. It is a sharp supremum as $q\downarrow1$ at $r=(\sqrt5-1)/4$, because the unchanged serial receiver is optimal at that boundary and $P_*$ is continuous there. The bound is on relative detection probability per pair. The opportunities and costs of a longer dwell or seeding a cavity are separate comparisons.

## The maximum on both sides of the boundary

For $0\le q\le1$ put $x=s(1+r)>0$. The two exact miss probabilities become

$$
M=\frac{1+2qx}{[1+(1+q)x]^2},\qquad
C=\frac12\left[\frac1{1+2x}+
\frac{1+2qx}{(1+2x)(1+2qx)+x^2}\right].
$$

The relative hit gain $G=(1-C)/(1-M)-1$ is rational. Along $q=0$ it is negative. Along $q=1$ its maximum is the ceiling just derived. The gain tends uniformly to zero for $x$ tending to zero or infinity. An interior point already exceeds 3%, so the maximum occurs at a stationary point. Eliminating $q$ from the two stationary equations leaves a degree-ten polynomial in $x$ and factors positive on $x>0$. The degree-ten polynomial has just one coefficient sign change, giving exactly one positive root. At that root the $q$ equation has exactly one positive solution. The verifier checks the elimination by an exact polynomial identity, then bounds this stationary point using rational intervals.

The optimum lies at $x\simeq0.46627845$ and $q\simeq0.89315392$. Evaluating the gain on the certified enclosure gives **3.02320436839% to 3.02320436840%**. This is the maximum for the stated balanced switch compared with every ordinary receiver at the same fixed, zero-input-energy exposure. [Exact stationary-point and global bound verifier](check_global_gain.py)
