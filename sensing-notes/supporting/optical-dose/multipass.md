# Reading a dichroic axis before a photon is absorbed

A conventional interferometer can identify which way a linear polarizer tilts while making the probability of damaging it arbitrarily small, provided its transmitting axis is lossless. With small power loss $\ell$ along that axis and a fully absorbing orthogonal axis, the best damage-to-identification ratio scales as $\sqrt\ell/\sin(2\theta)$ for fixed candidate orientations $\pm\theta$. A sequence of ordinary beam splitters attains this leading constant. It requires many encounters with the same stable specimen.

Take equal priors and $0<\theta\le\pi/4$. The input polarization $|H\rangle$ bisects the candidate axes. The sample has real transmitting amplitudes $r>d\ge0$ on its two principal axes. Assume single-photon pulses, calibrated polarization and spatial paths, no unobserved scattering apart from sample absorption, and a stable response over one run. Let $q$ be the probability of identifying the orientation without error before absorption, and $p$ the probability of sample absorption. An inconclusive, surviving outcome can be tried again. For the symmetric protocols below, the probability of completing the identification before the first damage event is $q/(q+p)$ for either orientation.

## Finite circuit and damage bound

Start in the bypass path. At cycle $j$ rotate the bypass and sample paths by $\delta_j$, then pass only the sample path through the plate. For an eigenpolarization with amplitude transmission $t$, the surviving path vector is

$$
v_t=\left[\prod_{j=N}^{1}\operatorname{diag}(1,t)R(\delta_j)\right](1,0)^T.
$$

Put $c=\cos\theta$, $h=\sin\theta$. For sample orientation $\pm\theta$ the unnormalized surviving photon is $u|H\rangle\pm w|V\rangle$, where $u=c^2v_r+h^2v_d$ and $w=ch(v_r-v_d)$. Orthogonal polarization tags make these two components orthogonal, including when the two path vectors overlap. An ordinary filter attenuates the larger component until their norms match. An analyzer in the sum/difference basis then identifies the orientation exactly on every accepted trial. Unambiguous discrimination of the two pure surviving states gives

$$
q=2\min(\|u\|^2,\|w\|^2),\qquad
p=1-c^2\|v_r\|^2-h^2\|v_d\|^2.
$$

For the ideal polarizer $(r,d)=(1,0)$ and uniform steps $\delta=\pi/(2N)$, put $z=\cos^{2N}\delta$. The bright eigenpolarization ends in the sample path, and the dark one survives in the bypass with amplitude $\sqrt z$. Hence

$$
q=\tfrac12(1+z)\sin^2(2\theta),\quad p=h^2(1-z),\quad
\mathbb E[\text{sample crossings}]=c^2(N+1)/2+p .
$$

At $\theta=\pi/8$ and $N=1000$, the chance of identifying the axis before any damage is 99.928%. Each injected photon averages 427.20 sample crossings. The formula counts path occupation immediately before each interaction. A fixed number of scheduled slots, incident photon crossings and absorbed photons are three different costs.

For $0\le d<r<1$, any chronological receiver using at most one incident photon per call obeys

$$
\frac{\bar p}{\bar q}\ge\frac{1}{L-1},\qquad
L=\sqrt{1+\frac{(r-d)^2\sin^2(2\theta)}
{(1-r^2)(1-d^2)}} .
$$

Bars denote averages over the two hypotheses. The bound allows arbitrary ancillary memory, feedforward and repeated photon injection before the first absorption. To see it, let $J_\pm$ be the two Jones matrices and $E_\pm=I-J_\pm^\dagger J_\pm$. In the two respective principal-axis bases, $E_+^{-1/2}(I-J_+^\dagger J_-)E_-^{-1/2}$ has diagonal entries $\cos(2\theta)$ and opposite off-diagonal entries of magnitude $(1-rd)\sin(2\theta)/\sqrt{(1-r^2)(1-d^2)}$. Its operator norm is $L$. At each call the change in overlap of the two surviving histories is bounded by $L$ times the geometric mean of their absorption probabilities at that call. Summing over calls and using Cauchy–Schwarz gives $1-|z_f|\le L\sqrt{p_+p_-}$ for the final overlap. Unambiguous surviving readouts give $|z_f|\le\sqrt{(1-p_+-q_+)(1-p_--q_-)}$. The arithmetic–geometric mean inequality yields the result. The general Jones-matrix treatment gives the optimum with a lossless optical feedback network. [General result and feedback construction](../../03-models/damage-limited-polarimetry.md)

## Reaching the finite-loss optimum with two paths

For any fixed $0\le d<r<1$, two paths suffice to approach $p=1/L$ and $q=1-1/L$. Every surviving photon gives a conclusive answer. This construction requires independent path rotations for horizontal and vertical polarization. Write $Z=\operatorname{diag}(1,-1)$, $J=J_+$, so $J_-=ZJZ$. The paired surviving states are $|H\rangle a\pm|V\rangle b$, where $a,b$ are real path vectors. Put $A=\|a\|^2$ and $B=\|b\|^2$. Known path rotations can present any common horizontal and signed vertical amplitudes $(x,\pm y)$ to the sample provided $x^2\le A$ and $y^2\le B$. These rotations are predetermined from the promise and do not depend on which orientation is present.

For input $u=(x,y)^T$ to $J$, a pass absorbs $\Delta p=u^T(I-J^2)u$ and changes $B$ by $\Delta B=(Ju)_V^2-y^2$. Choose a unit vector $e$ with $(Z-JZJ)e=L(I-J^2)e$. Such a vector exists because the whitened real symmetric matrix has trace zero and singular values $L$ from the overlap calculation above and $J_-=ZJZ$. Every input proportional to $e$ then obeys $2\Delta B=(L-1)\Delta p$. Its vertical probability gain $g=(Je)_V^2-e_V^2$ is strictly positive.

Seed the vertical component with a small first horizontal exposure of probability $\alpha$. It creates $B_0=\alpha J_{VH}^2>0$ at cost $p_0$, and define $C=p_0-2 B_0/(L-1)\ge0$. Next use input $\sqrt B\,e$ at each pass. As long as $A\ge B$, this is feasible and multiplies $B$ by $1+g$. Shorten the final exposure to reach $A=B$ exactly. Throughout these steps $p=2B/(L-1)+C$. At the endpoint the two surviving states are orthogonal, $p=1/L+(1-1/L)C$, and $q=1-p$. Since $C=O(\alpha)$, the exact optimal damage ratio is approached in $O(\log(1/\alpha))$ cycles at fixed sample parameters. The initial seed is chosen sufficiently small to start below the endpoint.

For $r=0.9$, $d=0.1$, $\theta=\pi/8$ and $\alpha=10^{-4}$, **134 cycles** give a 39.155485% conclusive-survival rate, within **0.000230 percentage points** of the unrestricted chronological limit of 39.155714%. Each injected photon averages **2.4651 sample crossings**. The modest photon exposure coexists with a long coherence-time requirement. [Two-path implementation and numerical check](check_multipass.py)

## A polarization-independent path schedule for weak loss

Set $d=0$, $r=\sqrt{1-\ell}$ and hold $\theta$ fixed. The lower bound above is $\sqrt\ell/\sin(2\theta)+O(\ell)$. Uniform steps with $N\sim\pi\tan\theta/\sqrt{2\ell}$ attain a ratio larger by a factor $\pi/(2\sqrt2)\simeq1.111$. They incur bright-axis absorption $c^2\ell N/2$ and dark-axis absorption $h^2\pi^2/(4N)$ to leading order.

Varying the coupling removes this factor. Beginning at cumulative angle $F=0$, choose

$$
k=\sqrt\ell\cot\theta,\qquad \epsilon=\ell^{1/4},\qquad
\delta=\min\{\pi/2-F,\;k(\sin F+\epsilon)\},
$$

and increase $F$ by $\delta$ until it reaches $\pi/2$. This takes $O(k^{-1}\log(1/\epsilon))$ cycles. The largest step is $O(k)$. For the dark axis, $1-\prod_j\cos^2\delta_j=\sum_j\delta_j^2+O(k^2)$. For the bright axis, telescoping its path vector against lossless rotation bounds the amplitude error at cycle $j$ by $j(1-r)$. Thus its absorbed probability is $\ell\sum_j\sin^2(F_j+\delta_j)+O(\ell^2N^2)$, where $F_j$ is the angle before step $j$. As $\ell\to0$, the two Riemann sums obey

$$
\frac1k\sum_j\delta_j^2\longrightarrow\int_0^{\pi/2}\sin F\,dF=1,\qquad
k\sum_j\sin^2(F_j+\delta_j)\longrightarrow1 .
$$

For the second limit, the integrand is $\sin^2 F/(\sin F+\epsilon)$ before taking $\epsilon\to0$ and is uniformly Lipschitz. The clipped final step contributes $O(k)$ to either rescaled sum. Hence $p=\sqrt\ell\sin(2\theta)+o(\sqrt\ell)$ and $q\to\sin^2(2\theta)$. The chronological circuit attains the lower bound to leading order.

| Bright-axis power loss $\ell$ | Cycles | Minimum $\bar p/\bar q$ | Achieved $p/q$ | Mean sample crossings per injected photon |
| ---: | ---: | ---: | ---: | ---: |
| $10^{-2}$ | 9 | 0.163764 | 0.174005 | 3.30 |
| $10^{-4}$ | 126 | 0.014344 | 0.014544 | 31.55 |
| $10^{-6}$ | 1,721 | 0.00141622 | 0.00142004 | 338.60 |

The table uses $\theta=\pi/8$. At 126 cycles, an independent common round-trip transmission above 99.451% is required to retain half of the otherwise conclusive outputs. At fixed $r<1$, indefinitely extending a uniform chain eventually loses discrimination. With $K_t=(1+t)/(1-t)$, its path vector is $(1-K_t\pi^2/(8N),(K_t-1)\pi/(4N))+O(N^{-2})$. This follows from the eigenvalue near one of $\operatorname{diag}(1,t)R(\pi/(2N))$, whose characteristic polynomial is $x^2-(1+t)\cos(\pi/(2N))x+t$. Both eigenpolarizations then approach the bypass. The conclusive rate is $O(N^{-2})$ while absorption is $O(N^{-1})$. [Reproduce the finite circuits and limits](check_multipass.py)

Chowdhury, Rarity and Hance already studied Zeno polarimetry of diattenuators, including Fisher information for the orientation of a plate with one transparent axis. Mitchison, Massar and Pironio derived minimum-damage bounds and variable-angle Zeno protocols for scalar transparencies. Hasenöhrl and Wolf characterize which channels admit interaction-free discrimination. The calculation here specializes these questions to two differently oriented Jones matrices, unambiguous signed decisions and the explicit dose of a fixed-polarization circuit. [Polarimetry preprint, §V.3](https://arxiv.org/html/2207.13539v3#S5.SS3) · [Minimum photons for scalar transparencies](https://arxiv.org/abs/quant-ph/0105098) · [Interaction-free channel discrimination](https://doi.org/10.1007/s00023-022-01175-z)

Juffmann and colleagues experimentally measured retardance and transmission in a self-imaging multipass microscope. They reported 4.4 dB variance reduction for polarization microscopy at constant photon–sample interactions. Their apparatus demonstrates repeat imaging and identifies sample and cavity losses as limiting factors. The shaped circuit above is a proposed control schedule. It applies to a stable, revisitable plate with calibrated low-loss routing. A comparison restricted to a single traversal of each drifting or irreplaceable specimen has a different exposure budget. [Juffmann et al., *Multi-pass microscopy*](https://doi.org/10.1038/ncomms12858)
