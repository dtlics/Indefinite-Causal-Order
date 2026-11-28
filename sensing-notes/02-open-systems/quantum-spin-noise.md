# Can two contacts tell a quantum spin from classical magnetic noise?

**A route-controlled pair of pulses can distinguish a thermal spin from a strictly stationary classical field with the same complete symmetrized power spectra.** In one finite example the switch succeeds with probability **90.73% on one specimen**. A chronological receiver with the same two time slots, including coherent bypasses, succeeds with probability at most **51.25%** at spin polarization 0.05. When the chronological receiver uses one contact in each slot in a definite order, its complete output distribution is identical under the two hypotheses at every temperature.

The gain is in the number of physical contacts with the same specimen. A third chronological contact at the same total pulse area and total duration gives **95.13%** in the example. Conventional nitrogen-vacancy spectroscopy has already distinguished a single nuclear spin from a random-phase field by measuring fourth-order correlations. This note asks what is possible with *two* contacts and presents a different matched classical null. [Meinel et al., quantum nonlinear spectroscopy of single nuclear spins](https://doi.org/10.1038/s41467-022-32610-8) · [Xia et al., fourth-order spin-bath correlations](https://doi.org/10.1103/4fdk-dblq)

## Two physically specified alternatives

**Quantum specimen.** One isolated spin has $H=\hbar\omega Y/2$ and equilibrium state $\rho_p=(I-pY)/2$, with $p=\tanh(\hbar\omega/2k_BT)$. Its two accessible noise signals are

$$
Q_A(t)=s_A(t)(X\cos\omega t+Z\sin\omega t),\qquad
Q_B(t)=s_B(t)(Z\cos\omega t-X\sin\omega t).
$$

The hidden coupling signs $s_i$ are independent stationary symmetric telegraph processes. Sign flips occur at rate $\lambda_i/2$, so $\mathbb E[s_i(t)s_i(t+\tau)]=e^{-\lambda_i|\tau|}$. This is a thermal spin with deliberately fluctuating transduction. The joint driven device need not obey equilibrium detailed balance.

**Classical specimen.** Each port has its own independent stationary continuous-time Markov chain on four states in a cycle. Start uniformly, jump one place clockwise and counterclockwise at rates $(\lambda_i+\omega)/2$ and $(\lambda_i-\omega)/2$, and observe the signs $(1,1,-1,-1)$. Take $\lambda_i\ge\omega$. This strictly stationary field is exogenous: changing the probe or interrogating the first port does not modify the random signal. The sign vector consists only of the first Fourier harmonic and its conjugate on the cycle. Its normalized autocorrelation is exactly

$$
C_i(\tau)=e^{-\lambda_i|\tau|}\cos(\omega\tau).
$$

This equals $\tfrac12\langle\{Q_i(t),Q_i(t+\tau)\}\rangle$ for every $t,\tau,p$. Both alternatives have zero cross correlations between ports and identical one-contact amplitude probabilities on $\{-1,1\}$. Their full symmetrized spectral matrices therefore agree, including the two broadened peaks of each autocorrelation. The sign-flip rates and bath spin are independently refreshed across specimens.

**Access.** The specimen offers two short interaction windows at $0,\tau$. A visit applies $\exp(-iS\otimes Q_i(t))$; under the classical alternative $Q_i(t)$ is the instantaneous scalar sign. The meter generator $S$ can have arbitrary signed eigenvalues within the pulse cap. The spin, hidden sign records and unused bath outputs are inaccessible. A coherent router can exchange which physical port is visited first. Both histories act on the *same* spin and resolve the actual field values at the two times. Switching two independently reduced dephasing channels would describe a different experiment.

## What a chronological measurement can learn

Consider histories in a definite $A$-then-$B$ experiment. Write $u,u'$ for the first pulse strengths in the ket and bra and $v,v'$ for the second. Averaging the independently randomized last sign replaces $\exp[-is_B(v-v')O_B]$ by $\cos(v-v')I$, since $O_B^2=I$. Cycling the first two factors under the spin trace and averaging its sign gives the exact interference kernel

$$
\cos(u-u')\cos(v-v').
$$

Two independent classical signs give the very same kernel. Expansion in the spectral projectors of the meter generators proves equality through every intermediate intervention, including adaptive measurement and entangled ancillas. The argument also holds in the reverse order, and for arbitrarily chosen classical contact times. It does not require the spin to be unpolarized.

If an ordinary receiver can coherently omit visits and use one port in either time bin, a polarized spin can reveal an imaginary two-time response. A broader finite-temperature bound still holds for **any fixed-order routes in the two available windows**, with one visit per port at most. At $p=0$ compare each ket and bra route history. Both labels occur twice only when the two histories contain the same two contacts in the same order, which is the case above. A label occurring once averages to a scalar cosine. The remaining same-label pair has the tracial correlation $e^{-\lambda_i|\tau|}\cos(\omega\tau)$, also its classical correlation. Empty histories and repeated occurrences at one time follow by the same expansion. Hence the whole ordinary experiment still equals the classical one at $p=0$. For $N$ independent specimens the only dependence of the quantum model on $p$ is in its initial spins, so data processing gives

$$
 D_{\rm ord}(N)\le \tfrac12\|\rho_p^{\otimes N}-(I/2)^{\otimes N}\|_1
 ={\rm TV}\!\left[\mathrm{Bin}\!\left(N,\frac{1+p}{2}\right),
                    \mathrm{Bin}\!\left(N,\frac12\right)\right].
$$

The equal-prior success is at most $(1+D_{\rm ord})/2$. At $p=0.05$, one specimen gives the ceiling $0.5125$. Achieving $2/3$ success requires at least **297 specimens**: the binomial trace-distance bound is $0.3332143$ with 296 and $0.3336552$ with 297. A fixed confidence above chance requires $\Omega(p^{-2})$ specimens as $p\to0$. Arbitrary intermediate operations and classical changes of order are included. A superposition of $A$-first and $B$-first histories is precisely the extra routing resource being tested.

## The switched likelihood with finite memory

Use unconditional bath kicks of areas $g,h$ and read the order in its $X$ basis. Define $\phi=\omega\tau$, $r_i=e^{-\lambda_i\tau}$ and $C_g=\cos^2g,\ S_g=\sin^2g$ (likewise for $h$). The real order coherences are

$$
\begin{aligned}
 L_C&=(C_g+r_A\cos\phi\,S_g)(C_h+r_B\cos\phi\,S_h),\\
 L_Q&=C_gC_h+\cos\phi(r_A S_g C_h+r_B C_g S_h)-r_A r_B S_g S_h .
\end{aligned}
$$

One derivation expands the four exponentials in Pauli matrices. The two-contact terms are fixed by the common spectra. The four-spin term has normalized trace $-1$: the two perpendicular rotations at each time share the same $Y$ normal, and their antisymmetric product changes sign when the order is exchanged. A real $SU(2)$ trace contribution is independent of the initial spin polarization. In the classical field the corresponding term is the product $\cos^2\phi$. Thus the dark-port probability $(1-L)/2$ differs by

$$
\Delta_{\rm sw}=\frac{r_A r_B}{2}(1+\cos^2\phi)\sin^2g\,\sin^2h.
$$

With $g=h=\pi/2$, $\lambda_A=\lambda_B=\omega$ and $\omega\tau=0.1$, the quantum and classical dark probabilities are $0.90937$ and $0.09471$. Dark means quantum, bright means classical. Equal priors give $0.90733$. At $g=h=\pi/4$ the one-specimen success is $0.60183$. Independent routing visibility $v$ scales $\Delta_{\rm sw}$ by $v$. If the order bit survives with probability $\eta$ independent of the hypothesis and an erasure gives a random guess, the per-attempt success is $(1+\eta v\Delta_{\rm sw})/2$. In the stronger-pulse example $\eta=0.8,\ v=0.9$ gives $0.79327$. A device with an order-dependent classical disturbance, a responsive classical spin, or a leaking drive record is outside the exogenous-field null. The signal detects the specified noncommuting backaction relative to that null.

## A witness against every classical field with these spectra

The four-state construction supplies one hard alternative for the ordinary receiver. The switched decision also works against a much larger class: **every exogenous, real-valued classical field with the specified second moments**, regardless of its higher correlations, amplitude distribution, or dependence between the ports. For any realization the difference between the two accumulated ordinary scalar phases is, up to overall sign,

$$
d=g[A(0)-A(\tau)]+h[B(\tau)-B(0)] .
$$

Put $R_i=e^{-\lambda_i\tau}\cos(\omega\tau)$. The measured autocorrelations and vanishing cross correlations fix $m=\mathbb E d^2=2g^2(1-R_A)+2h^2(1-R_B)$. The classical dark probability is $\mathbb E\sin^2(d/2)$. The function $f(x)=\sin^2(\sqrt{x}/2)$ is concave on $[0,\pi^2]$, as its derivative $\sin\sqrt{x}/(4\sqrt{x})$ decreases there. Extending it as the constant one above $\pi^2$ gives a concave upper bound everywhere. Jensen's inequality yields

$$
p_{\rm dark}^{\text{any classical}}\le
\sin^2\!\left[\tfrac12\min(\pi,\sqrt{m})\right].
$$

In the stronger-pulse example this ceiling is **0.22644**, while the spin gives **0.90937**. A single "dark means quantum" decision therefore has equal-prior success of **at least 84.15%** against the worst matched classical field, or **74.59%** with $\eta=0.8,v=0.9$. If an independent calibration also establishes that each classical field value lies in $\{-1,1\}$, a dark outcome at $g=h=\pi/2$ requires an odd number of sign changes between the two port endpoints. Its probability is at most $(1-R_A)/2+(1-R_B)/2=0.09968$, even when changes of the two ports are correlated. The worst-case success then rises to **90.48%**. The exhibited four-state process belongs to both classes, so its ordinary bound also limits any ordinary receiver required to perform uniformly over the class.

## Finite pulse widths and peak strength

For equal caps $g=h$, put a nonnegative normalized pulse envelope of width $w$ about each window center, with $w<\tau$. The classical phase calculation now contains the averages of $A,B$ over each envelope. Its variance cannot increase above $m$: the Fourier transfer of each normalized envelope has modulus at most one, the same envelope is used at both times for a given port, and the cross spectrum vanishes. The $0.22644$ classical ceiling at the stronger setting still applies.

For the spin, the probability of any coupling-sign flip for either port across the two windows is at most $(\lambda_A+\lambda_B)w$. Otherwise the spin-axis drift from the center is at most $\omega w/2$ in operator norm. Integrating the norm of the Hamiltonian difference bounds the distance in trace distance from the instantaneous, center-frozen experiment by
$$
\epsilon_Q\le g\omega w+(\lambda_A+\lambda_B)w.
$$
This bound also applies to the chronological comparison if each window can address just one port per history and its integrated interaction norm is at most $g$. Pure meter operations between or during the visits may be arbitrary. For fixed sign and frozen axis, even shaped meter pulses act conditionally on that same axis's two projectors. For the hard classical four-state model, any Markov jump occurs in those windows with probability at most $\epsilon_C=2(\lambda_A+\lambda_B)w$.

At $\omega w=0.005$, with the other strong-pulse parameters above, the composite switched success remains at least $(1+0.909365-\epsilon_Q-0.226443)/2=0.83253$. The ordinary one-specimen success is at most $(1+0.025+\epsilon_Q+\epsilon_C)/2=0.53143$ at $p=0.05$. These finite bounds assume independent signs and no extra access to the spin inside a window. They also quantify a demanding actuator requirement: the peak norm of a pulse delivering area $g$ is at least $g/w\simeq314\,\omega$. The earlier 297-specimen necessity is for the ideal contact model.

## When the chronological receiver wins

1. **One additional reference encounter.** Conditional on a Ramsey meter sign $s=\pm1$, apply $A(sg/2)$ at time zero, the same unconditional $B(h)$ at $\tau/2$, and $A(-sg/2)$ at $\tau$. Taking the real overlap of the two output histories gives the dark-probability difference $\Delta_{\rm echo}=r_A\cos^2(\phi/2)\sin^2g\sin^2h$. This follows from conjugating the final $A$ axis by the intervening $B$ rotation and averaging its sign. Only one $B$ encounter is needed. For $0\le\phi\le\pi/2$ the echo has at least the switched signal at the same total area and elapsed time. It gives $0.95129$ success with the stronger pulses above.
2. **More coherent time bins.** A fixed-order receiver can compare an $A$-then-$B$ history with the same history translated by $\delta$ when the specimen allows more arrival times. For $\pi/2$ kicks, the quantum product of the two spin axes is invariant under the common $Y$ rotation. The classical temporal correlations give a dark-probability difference $e^{-(\lambda_A+\lambda_B)\delta}\sin^2(\omega\delta)/2$. Thus an unrestricted coherent clock can reveal the difference even at $p=0$. Merely retiming two classically chosen contacts leaves the earlier chronological kernel unchanged.
3. **Ordinary noise asymmetry.** In the absence of coupling-sign modulation the two unsymmetrized spectral weights of the thermal spin have a Boltzmann ratio. For the fluctuating transduction their lines are broadened, with the odd spectral part proportional to $p$. A transverse resonant detector that can compare its excitation and relaxation rates can access that asymmetry. Its continuous interaction with the same spin is extra access in this model. Existing chronological protocols already measure higher-order spin correlations and probe-induced backaction directly. [Quantum-bath correlation protocols](https://arxiv.org/abs/1902.03606) · [Experimental backaction measurement](https://doi.org/10.1103/PhysRevLett.125.047701)

A practical trial needs a shared spin that can see either pulse first, two externally enforced, short exposure windows, identical sign trajectories for the alternative uses of each port within a specimen, and an order bit that can be recombined. Neutron interferometers have demonstrated path-specific spin rotations and coherent recombination, providing one way to test the pulse algebra on a flying spin. In such a benchmark the neutron spin is normally accessible, and coils placed separately in both arms can amount to duplicate sources. A blind bath measurement would additionally need a shared, inaccessible target and common noise realizations in the two histories. [Neutron spin-flipper experiment](https://doi.org/10.1103/PhysRevLett.78.755)

A pulse-programmable stationary spin generally permits the three-contact echo. The calculation establishes a two-contact distinction; realization in a native two-window spin sensor remains open. [Independent finite-spin and stationary-noise verification](../supporting/spin-noise/check_stationary_spin.py)
