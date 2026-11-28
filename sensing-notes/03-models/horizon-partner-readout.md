# What the Hawking partner adds to analogue thermometry

**With calibrated loss, ordinary joint measurements can distinguish a change in pair creation from a change in the incoming thermal population.** In the example below, one outgoing mode carries zero information about squeezing once the input temperature is unknown. Measuring both modes gives an attainable quantum Fisher information of **2.657 per emitted pair**. Ordinary homodyne detection gives **2.030**. A switch acting only on copies of the emitted pair has the same state-measurement bound.

## Measuring the gain through thermal stimulation

Consider one resolved frequency bin of a stationary, linear two-mode scatterer. Its output obeys $a'=a\cosh r+e^{i\phi}b^\dagger\sinh r$ and the same relation with $a,b$ exchanged. The inputs are independent thermal states with unknown mean occupations $n_a,n_b$. The two detectors have calibrated transmissions $\eta_a,\eta_b>0$ and vacuum enters the loss ports. Write $N_a,N_b$ for detected mean counts and $m$ for the detected anomalous moment $\langle a'b'\rangle$ after loss. With $w=1+n_a+n_b$,

$$
\frac{N_a}{\eta_a}=n_a+w\sinh^2r,\qquad
\frac{N_b}{\eta_b}=n_b+w\sinh^2r,\qquad
\frac{2|m|}{\sqrt{\eta_a\eta_b}}=w\sinh(2r).
$$

Consequently the two counts and the phase-sensitive partner correlation give

$$
\tanh(2r)=
\frac{2|m|/\sqrt{\eta_a\eta_b}}{1+N_a/\eta_a+N_b/\eta_b}.
$$

This works for unequal input temperatures. A known thermal detection background is handled by subtracting $(1-\eta_i)n_{{\rm bath},i}$ from each count for independent loss baths. A single outgoing thermal state supplies only one mean. With unknown thermal input, its mean can be reproduced by changing $r$ and the input heat together.

In an ideal Hawking window, $\tanh r(\omega)=\exp(-\pi\omega/\kappa)$ with angular frequency $\omega$ and frequency-valued analogue surface gravity $\kappa=2\pi k_BT_H/\hbar$. The information about $\kappa$ is $F_\kappa=F_r[\pi\omega\sinh(2r)/(2\kappa^2)]^2$. Muñoz de Nova and colleagues measured a cross-horizon density-correlation spectrum in a condensate and compared the inferred temperature with the flow's surface gravity. The calculation here assumes a resolved pair and access to its quadratures. A co-propagating third mode and frequency-dependent scattering can modify that relation. [Condensate experiment](https://arxiv.org/abs/1809.00913) · [Three-mode scattering analysis](https://doi.org/10.1103/PhysRevD.97.025006)

## The ordinary quantum limit under loss

For an explicit limit, take $n_a=n_b=n$, equal transmission $\eta$, and known squeeze phase. Set $u=2n+1$, $h=1-\eta$, $A=h+\eta u\cosh(2r)$ and $C=\eta u\sinh(2r)$. In vacuum-variance-one units the observed state is a two-mode squeezed thermal pair with thermal variance $\lambda=\sqrt{A^2-C^2}$ and effective squeezing $s=\tfrac12\operatorname{artanh}(C/A)$. In coordinates $(\lambda,s)$ its quantum information matrix is diagonal with entries $2/(\lambda^2-1)$ and $8\lambda^2/(\lambda^2+1)$. The first follows from two geometric count distributions. The second follows by inserting the generator $a^\dagger b^\dagger-ab$ into the spectral formula. Transforming to $(r,n)$ and taking the Schur complement for the unknown $n$ gives

$$
D=\lambda^2+2h^2\sinh^2(2r),\qquad
F_{r\mid n}=\frac{8\eta^2u^2}{1+D}.
$$

This is a locally attainable scalar limit. At a nominal operating point undo $s$ and define $T_0=a^\dagger a+b^\dagger b+1$, $X_0=a^\dagger b^\dagger+ab$ and $Q=\eta u+h\cosh(2r)$. The observable

$$
O=\frac{QX_0-h\sinh(2r)(T_0-\lambda)}{2\eta u\lambda}
$$

has $\partial_r\langle O\rangle=1$, $\partial_n\langle O\rangle=0$ and variance $1/F_{r\mid n}$ at that point. These identities follow from $d\langle T_0\rangle=d\lambda$, $d\langle X_0\rangle=2\lambda\,ds$, and the independent thermal-mode variances $\operatorname{Var}T_0=(\lambda^2-1)/2$ and $\operatorname{Var}X_0=(\lambda^2+1)/2$, with zero covariance. The underlying Gaussian information formulas are standard. [Gaussian quantum estimation](https://arxiv.org/abs/1801.00299)

A simpler receiver measures the same phase-aligned quadrature on both outgoing modes. The sum and difference divided by $\sqrt2$ are independent Gaussians with variances $V_\pm=h+\eta u e^{\pm2r}$. Thus $r=\tfrac14\log[(V_+-h)/(V_--h)]$. Their classical information after eliminating $n$ is $4\eta^2u^2/D$, at least half the quantum optimum. At $(r,n,\eta)=(0.35,0.20,0.70)$ it attains **76.43%** of that optimum. The lossless vacuum case gives $F_r=4$, also attained by counting a single outgoing mode when vacuum input is established. [Numerical verification](../supporting/analogue/check_horizon_partner_readout.py)

## What independent calibration buys

If both $\eta$ and $n$ are unknown, the full symmetric Gaussian state at one frequency depends on just $A,C$. For any nearby $r'>0$ with physical parameters, choose $\eta'=1-A+C\coth(2r')$ and $2n'+1=C/[\eta'\sinh(2r')]$. For example, $(0.36,0.2025423,0.6749932)$ reproduces the entire output state at the operating point above to the quoted precision. No number of copies distinguishes the exact parameter triples.

If an unchanged apparatus can turn off pair creation while preserving its inputs, the symmetric model gives an ordinary reference $A_{\rm off}=h+\eta u$ and $\tanh r=(A-A_{\rm off})/C$. A second option uses stable, possibly unequal transmissions and two independently accessible inputs. Add an incoherent seed to input $a$, then repeat with a seed in $b$. Let $\Delta_i N_j$ be the excess count in output $j$ when seeding input $i$, measured against the unseeded baseline. Each seed generates a same-arm response proportional to $\cosh^2r$ and a partner response proportional to $\sinh^2r$. Their ratio

$$
\frac{\Delta_aN_b\,\Delta_bN_a}{\Delta_aN_a\,\Delta_bN_b}=\tanh^4r
$$

cancels both seed strengths and both detector efficiencies, including unequal efficiencies. Optical horizon experiments have demonstrated stimulated emission. The proposed calibration additionally requires controllable stimulation from either input and unchanged scattering between runs. [Stimulated optical horizon experiment](https://arxiv.org/abs/1808.09244)

When each call supplies an emitted pair, a receiver can acquire the copies and implement any parameter-independent routing or steering on them in ordinary circuit order. For $L$ independent pairs the quantum information matrix before readout is $L$ times the single-pair matrix. Data processing bounds every later measurement, including heralded partner measurements when all emitted pairs are counted. A switch advantage for an analogue horizon would therefore require access to parameter-dependent interactions beyond the emitted states. One proposed experiment supplies two independently routable scattering cells and estimates the correlation of their propagation delays. [Two-cell delay-correlation comparison](analogue-horizon-and-gravity.md)
