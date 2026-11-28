# Which decisions can a single fragile specimen survive?

Suppose the first absorbed photon destroys the specimen. A receiver can return a decision while the specimen is intact, or abstain. For two calibrated passive optical responses, one inequality gives the entire range of reporting probabilities, including different requirements under the two hypotheses. An ordinary interferometer with one photon and a reference arm reaches its boundary in the limit of ideal feedback.

Let $T_0,T_1$ be distinct, strictly contractive transmission matrices between the same input and output spaces. The unknown matrix stays fixed on every forward pass. Each encounter couples to fresh vacuum loss modes. All power missing from the modeled outputs counts as specimen absorption. Assume lossless auxiliary optics, coherent access to the selected input and output modes, and a calibrated relative phase. The resource here is **one specimen**, with any number of visits before the first absorption.

## The reporting region

Under hypothesis $i$, write $c_i$ for the probability of issuing a report while the specimen is intact. Specify the desired report distribution $P_i$ conditional on issuing one. The joint probability of an intact report $y$ is $c_iP_i(y)$, an expression that also covers $c_i=0$. Define

$$
B=\sum_y\sqrt{P_0(y)P_1(y)},\qquad
D_i=(I-T_i^\dagger T_i)^{1/2},\qquad
\sigma=\left\|D_0^{-1}(I-T_0^\dagger T_1)D_1^{-1}\right\| .
$$

For a binary test with conditional false-positive and true-positive rates $f,p$, the coefficient is $B=\sqrt{fp}+\sqrt{(1-f)(1-p)}$. Unambiguous identification has $B=0$. The closure of the attainable region is exactly

$$
\boxed{\quad B\sqrt{c_0c_1}+\sigma\sqrt{(1-c_0)(1-c_1)}\ \ge 1.\quad}
$$

In particular, the largest guaranteed reporting probability is $c_*=(\sigma-1)/(\sigma-B)$, attained symmetrically in the ideal feedback model. If both hypotheses require reporting probability at least $q\le c_*$, the smallest possible worst-case damage probability is $q(1-B)/(\sigma-1)$. An independent coin implements that tradeoff by running the optimal symmetric protocol with probability $q/c_*$ and otherwise abstaining without exposure. For an unambiguous answer this gives $c_*=1-1/\sigma$.

## Why the bound survives multiple photons and changes of order

Purify the receiver's controls. Follow the subnormalized states for which every loss mode remains in vacuum. Define $M=D_0^{-1}(I-T_0^\dagger T_1)D_1^{-1}$. On an $n$-photon input, temporarily label tensor slots and write $F_{ij}=T_i^{\otimes(j-1)}\otimes D_i\otimes I^{\otimes(n-j)}$. Two telescoping identities give

$$
\begin{aligned}
I-(T_0^\dagger T_1)^{\otimes n}
&=\sum_{j=1}^n F_{0j}^\dagger(I\otimes M\otimes I)F_{1j},\\
\sum_{j=1}^n F_{ij}^\dagger F_{ij}
&=I-(T_i^\dagger T_i)^{\otimes n}.
\end{aligned}
$$

The second operator measures the probability of **at least one** absorption at this visit. The first identity inserts $M$ at slot $j$. Cauchy–Schwarz bounds the change in overlap by $\sigma$ times the geometric mean of the two first-loss probabilities. Apply the same argument across photon-number sectors and visits. It holds on the bosonic symmetric subspace and with entangled receivers. If $d_i$ is the probability of any damage and $z$ the final no-loss overlap, this gives $|1-z|\le\sigma\sqrt{d_0d_1}$. Coherently exchanging the order of exposed operations leaves the global no-loss record in vacuum. The proof applies to physically routed order branches with fresh reservoirs.

Let $g_i=1-d_i-c_i$ be the probability of abstaining with the specimen intact. Reading the report or abstention bounds $|z|$ by $B\sqrt{c_0c_1}+\sqrt{g_0g_1}$. Since $\sigma\ge1$, a final Cauchy–Schwarz gives the boxed inequality. Taking arithmetic means before the final step also gives $(1-B)(c_0+c_1)\le(\sigma-1)(d_0+d_1)$, the damage lower bound used above. The proof makes no demand on what a detector could discover *after* the specimen has been damaged.

## How one photon reaches every boundary point

Put $A=T_0$, $D_A=(I-A^\dagger A)^{1/2}$ and $D_{A^*}=(I-AA^\dagger)^{1/2}$. Program the known lossless block matrix with rows $(-A,D_{A^*})$ and $(D_A,A^\dagger)$. Route its internal output through the sample and return it to its internal input. The external transmission is

$$
S(T)=-A+D_{A^*}T(I-A^\dagger T)^{-1}D_A.
$$

The sample experiences only forward transmission. The network maps $T_0$ to zero and satisfies $I-S(T_1)^\dagger S(T_1)=M^{-\dagger}M^{-1}$. The strongest singular-mode pair of $S(T_1)$ thus has scalar transmission $\delta=\sqrt{1-\sigma^{-2}}$. The same modes have transmission zero for $T_0$. This reduction includes nonnormal matrices. [Operator-ball transformation and defect identity, Harris](https://www.ms.uky.edu/~larry/paper.dir/bounded_symmetric_domains.pdf) · [Julia block unitarity](https://arxiv.org/abs/1803.09329)

For a boundary point set $d_i=1-c_i$ and $R=d_0/d_1$. Equality in the boxed formula and $\sqrt{c_0c_1}\le(c_0+c_1)/2$ imply $\sqrt R+1/\sqrt R\le 2\sigma$. Program a second, scalar feedback element to act as $z\mapsto(z+v)/(1+vz)$, with

$$
v=\frac{\sqrt R/\sigma-1}{\delta},\qquad
t_0=v,\qquad t_1=\frac{v+\delta}{1+v\delta},\qquad
w=\frac{d_0}{1-v^2}.
$$

The ratio bound ensures $|v|\le1$. Put a fraction $w$ of a single photon's probability in the sample arm and the rest in the reference arm. Under hypothesis $i$, its unnormalized survivor is $\sqrt{1-w}|R_{\rm ref}\rangle+\sqrt w\,t_i|S_{\rm out}\rangle$. Its norm squared is $c_i$, and its overlap with the other survivor is $1-\sigma\sqrt{d_0d_1}=B\sqrt{c_0c_1}$. The two-state Gram determinant is both $c_0c_1(1-B^2)$ and $w(1-w)(t_1-t_0)^2$, which gives $w\le1$ for a nondegenerate point. The normalized survivors therefore admit a common isometry to the two target states $\sum_y\sqrt{P_i(y)}|y\rangle$. Measuring $y$ delivers the specified conditional distributions.

For a nonzero interior pair, increase $c_0,c_1$ by a common factor until the inequality first becomes an equality. The left-hand side is continuous and is at most one when the larger reporting probability reaches one. Thin the boundary protocol by the inverse factor using one independent coin. The zero pair is free abstention. At $B=1$ a common law may be returned without exposure whenever both reporting probabilities are one. A boundary with a zero reporting probability is interpreted through its joint subprobabilities. For identical responses, the two entire output laws must agree, including the report probability.

## When one hypothesis is more probable

For unambiguous identification the boundary is $(1-c_0)(1-c_1)=\sigma^{-2}$. It has a simple parametrization. Map $(0,\delta)$ to $(-a,b)$ for $0\le a\le\delta$, $b=(\delta-a)/(1-\delta a)$, and put $1/(1+ab)$ of the photon's probability in the sample arm. The intact states are orthogonal, with $c_0=\delta a$ and $c_1=\delta b$.

For known positive priors $\pi_0+\pi_1=1$, the largest prior-weighted probability of an unambiguous intact answer is

$$
\begin{cases}
1-2\sqrt{\pi_0\pi_1}/\sigma, & \max_i\pi_i/\min_i\pi_i\le\sigma^2,\\
\max_i\pi_i\,(1-\sigma^{-2}), & \max_i\pi_i/\min_i\pi_i\ge\sigma^2 .
\end{cases}
$$

This minimizes $\pi_0(1-c_0)+\pi_1(1-c_1)$ on the product boundary. In the second regime the optimum can devote all conclusive reports to the more probable hypothesis. The scalar unambiguous product bound was given by Mitchison and Massar. The construction above yields its analytic achievability for complex scalar and strictly contractive matrix responses and also gives the finite-error conditional region. [Mitchison and Massar](https://doi.org/10.1103/PhysRevA.63.032105)

For example, $\delta=3/5$ gives $\sigma=5/4$ and symmetric unambiguous success $1/5$. At priors $(100/221,121/221)$, choosing $a=1/5$ gives $(c_0,c_1)=(3/25,3/11)$ and weighted success $45/221$. At priors $(1/5,4/5)$, answering only for the second hypothesis gives weighted success $36/125$. A finite-error example uses the same effective amplitudes with $w=1/2$. It gives $(c_0,c_1)=(13/25,73/121)$ at conditional rates $f=0$, $p=324/949$.

The boundary constructions use the transfer function of a lossless feedback interferometer. Finite-duration wave packets and a finite number of traversals approximate it. On the accessible one-photon subspace the two survivors remain pure. If their overlap exceeds the desired $B$, a heralded two-state filter maps them to the targets with success $(1-|\langle\psi_0|\psi_1\rangle|)/(1-B)$. This tends to one as the transfer approaches its target for $B<1$. If their overlap is below $B$, an unobserved auxiliary state can absorb the difference. Thus the conditional error rates can be exact along a sequence approaching the boundary. This argument gives a supremum and does not require finite-pass attainment at every endpoint. Output-mode collection, phase stability and parasitic absorption determine how closely a laboratory receiver can approach it. [Numerical grid and matrix check](check_intact_decisions.py)
