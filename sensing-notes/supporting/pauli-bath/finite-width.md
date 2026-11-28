# Finite spin contacts and residual detuning

With an isotropic, unpolarized Pauli bath, **two contiguous rectangular pulses** distinguish the spin from its matched classical sign fields with **94.15%** equal-prior success in the example below. A residual precession of one-tenth the noise bandwidth leaves certified success of at least **93.16%** against a classical process with the *perturbed* symmetrized spectrum. [Main spin witness](../../02-open-systems/pauli-bath-witness.md) · [Independent verification](check_finite_width.py)

## The chronological comparison survives pulse shaping

Let independent Poisson jumps $X,Y,Z$ have rates $k_X,k_Y,k_Z$. In the frame of their accumulated unitary, the two physical observables are $s_A(t)X$ and $s_B(t)Z$. A $Z$ jump flips $s_A$, an $X$ jump flips $s_B$, and a $Y$ jump flips both. For the classical null multiply the same sign trajectories by independent, uniformly random fixed bits $a,b\in\{-1,1\}$. These bits give a stationary classical process even if the two toggling-frame signs were initialized to $+1$. The spin is initially $I/2$. The two order histories share the *same* Markov dynamics on the same spin at the same laboratory times. If a routing device changes those dynamics or labels each jump by path, the shared-jump calculation needs modification.

Fix an entire trajectory of jumps. One chronological visit to the $X$ port, with general accessible time-dependent meter controls and any finite pulse envelope, has the conditional form $\sum_a P_a\otimes M_a$ with $P_a=(I+aX)/2$. The $Z$ port analogously has projectors $Q_b$. Each port is visited at most once per route. In any pair of $A$-before-$B$ histories, tracing the spin gives

$$
\tfrac12\operatorname{Tr}(P_{a'}Q_{b'}Q_bP_a)=\tfrac14\delta_{aa'}\delta_{bb'} .
$$

This is exactly the average over the two independent classical bits. It applies even to different arrival times in the ket and bra, since only the meter matrices depend on the jump times. An omitted contact has $M_+=M_-=I$. The reverse chronological order gives the same result. Conditional equality proves equality on any number of fresh specimens for definite-order protocols using a single contiguous visit to each port. A third encounter, a direct spin measurement, or a history that coherently exchanges the two ports changes this proof.

## Exact rectangular-pulse contrast

Use area $g_A$ at the first type of port and $g_B$ at the second, with width $w$ for each. The two available windows have centers separated by $\tau\ge w$. If $\Theta_{i,j}$ is the signed pulse area integrated in window $j$ at port $i$, direct Pauli multiplication gives the difference of dark probabilities

$$
\Delta=P_Q(-)-P_C(-)=
\mathbb E\prod_{i=A,B}\sin\Theta_{i,0}\sin\Theta_{i,1}.
$$

The hidden signs have four states $s=(s_A,s_B)$. Their continuous-time generator $G$ has a rate $k_Z$ to flip just the first sign, $k_X$ to flip just the second, and $k_Y$ to flip both. Use negative row sums on the diagonal. Define $D_\pm=\operatorname{diag}(g_A s_A\pm g_Bs_B)$ and

$$
T=\tfrac12\operatorname{Re}\left[e^{wG+iD_-}-e^{wG+iD_+}\right],\qquad
m=(T\mathbf1)_{(+,+)} .
$$

The two matrix exponentials are the exact integrated-phase characteristic functions of the rectangular pulse. Their difference weights a transition across the window by $\sin\Theta_A\sin\Theta_B$. Translation symmetry of the sign process implies $T\mathbf1=m\chi$, where $\chi(s)=s_A s_B$. Reversibility makes $T$ symmetric. The intervening idle interval multiplies this parity eigenvector by $e^{-2(k_X+k_Z)(\tau-w)}$. Hence

$$
\Delta=m^2 e^{-2(k_X+k_Z)(\tau-w)},\qquad
P_{\rm success}=\tfrac12(1+\Delta).
$$

The second identity is for the indicated two hypotheses, equal priors and a dark-means-spin decision. The script computes their two individual dark probabilities directly by summing all 16 spin-projector histories.

| Rates $(k_X,k_Y,k_Z)/\lambda$ | $w/\tau$ | Classical dark | Quantum dark | Equal-prior success |
|---|---:|---:|---:|---:|
| $(1/4,1/4,1/4)$ | 0 | 0.04758 | 0.95242 | 0.95242 |
| $(1/4,1/4,1/4)$ | 0.25 | 0.05036 | 0.94960 | 0.94962 |
| $(1/4,1/4,1/4)$ | 1 | 0.05815 | 0.94123 | 0.94154 |
| $(1/2,0,1/2)$ | 0 | 0.09063 | 0.90937 | 0.90937 |
| $(1/2,0,1/2)$ | 1 | 0.08893 | 0.90932 | 0.91020 |

All rows have $\lambda\tau=0.1$ and $g_A=g_B=\pi/2$. For contiguous windows the interaction norm is $g_A/w=15.71\lambda$. The $w=0$ rows denote the instantaneous-pulse limit.

When $k_Y=0$ the two sign processes are independent. For a port with flip rate $k$ and area $g$, put $z=\sqrt{(kw)^2-g^2}$, $f(z)=\sinh(z)/z$, with $f(0)=1$. The two-window sine and cosine expectations are
$$
M=e^{-2k\tau}[g f(z)]^2,\qquad
C=\{e^{-kw}[\cosh z+kw f(z)]\}^2 .
$$
Then $\Delta=M_A M_B$, $L_C=(C_A+M_A)(C_B+M_B)$, and $L_Q=L_C-2\Delta$ for the real order coherences. These expressions follow by exponentiating the two-state generator $k(X-I)$ with an imaginary counting term $i(g/w)Z$ inside a pulse.

## A residual magnetic field with an exactly matched classical spectrum

For isotropic rates $k_X=k_Y=k_Z=\lambda/4$, add a residual Hamiltonian $H=-\hbar\Omega Y/2$ and start the spin in $I/2$. The symmetric covariance of the $(X,Z)$ observables at positive delay $t$ is $e^{-\lambda t}R(\Omega t)$, with $R$ the ordinary real two-dimensional rotation matrix. The channel is unital and $I/2$ stays stationary.

A matched stationary classical process exists for $|\Omega|\le\lambda/2$. Arrange the four sign states as $(+,+),(-,+),(-,-),(+,-)$ on a cycle. Jump to the next state at rate $\lambda/4+\Omega/2$, to the preceding state at $\lambda/4-\Omega/2$, and to the opposite state at $\lambda/4$. Uniform occupation is stationary. The first Fourier harmonic of this generator has eigenvalues $-\lambda\pm i\Omega$. The two observed signs therefore have the exact rotated covariance, including the antisymmetric-in-time cross correlation.

For any experiment completed in time $T_{\rm obs}$, the output trace distance between the detuned and undetuned spin models is at most $a=|\Omega|T_{\rm obs}/2$. This is the integrated Hamiltonian-norm bound, valid under arbitrary intervening meter control. An initial spin preparation of trace distance $d_0$ from $I/2$ adds at most $d_0$. For the classical models, maximally couple the jump times and choose the same direction whenever possible. The direction labels disagree at rate $|\Omega|/2$, giving path total variation at most $1-e^{-a}$. As a result

$$
 \epsilon=d_0+a+1-e^{-a},\qquad
 P_{\rm ord}\le(1+\epsilon)/2,\qquad
 P_{\rm sw}\ge(1+\Delta-\epsilon)/2 .
$$

For $T_{\rm obs}=\tau+w$, $w=\tau$, $\lambda\tau=0.1$, $|\Omega|=0.1\lambda$, $d_0=0$, this gives $P_{\rm ord}\le0.50998$ and $P_{\rm sw}\ge0.93157$. The finite-detuning comparison charges the bound on elapsed observation time; arbitrarily prolonged waiting enlarges $a$. Exact spectral matching above was for the stationary tracial state. The extra $d_0$ term is a preparation tolerance.

For these parameters a direct propagation gives $p_{Q,-}=0.94123376$ and $p_{C,-}=0.05816719$, or **94.1533%** success for the specified pair. The spin calculation propagates the off-diagonal path block with the isotropic Lindblad generator and the residual Hamiltonian. The classical calculation propagates $G_\Omega$ with counting terms $\pm i\operatorname{diag}(g s_A-g s_B)/w$ in the two windows. For *every* exogenous classical field with the detuned spectral matrix, let $z=(\lambda-i\Omega)w$. Equal rectangular windows and areas $g$ give the phase-difference variance $4g^2(R_0-R_1)$, where

$$
R_0=2\operatorname{Re}\frac{z-1+e^{-z}}{z^2},\qquad
R_1=\operatorname{Re}\left[e^{-(\lambda-i\Omega)(\tau-w)}
              \left(\frac{1-e^{-z}}{z}\right)^2\right].
$$

The antisymmetric cross covariance contributes zero to this equal-window phase variance. The moment bound in the main note gives $p_{\rm dark,C}\le0.14519174$. The worst-case switched success is therefore at least **89.8021%**, and the specified matched classical member still bounds the worst-case ordinary success by **50.9975%**.

## Physical precedent and missing hardware

Zero *applied* field is experimentally accessible in diamond. A room-temperature NV experiment implemented holonomic operations on nearby nuclear-spin memories in zero external field. Its carbon spins still experience electron-state-dependent hyperfine fields, so a vanishing applied field does not establish the residual-$\Omega$ condition or the simultaneous, time-independent $X,Z$ access here. Another NV experiment extracted fourth-order correlations of a single $^{13}$C spin using electron-spin control and a nuclear memory at a **finite** bias field. These are precedents for spin control and nonlinear readout. Neither demonstrates a coherently routed, one-visit pair of fixed quadrature ports. Those platforms routinely permit extra chronological pulses, which have to be included when quoting a practical advantage. [Zero-field nuclear memory experiment](https://doi.org/10.1038/s42005-022-00875-6) · [Single-spin fourth-order spectroscopy](https://doi.org/10.1038/s41467-022-32610-8)
