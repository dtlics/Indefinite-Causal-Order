# Detecting a continuous force on a resonator

Consider a mechanical or electromagnetic mode exposed to a weak tone for a fixed time $T$. Its phase is unknown and uniform on each independent acquisition. A calibrated impulse applied coherently before or after this exposure produces a force-sensitive phase. An ordinary chronological receiver with a conditional calibrated impulse reproduces its entire output. At one mean quantum of probe energy, the best zero-false-alarm receiver can do better at finite force. The distinction between sensing that a force exists and locating its frequency is visible even for two candidate frequencies.

## One exposure and one known kick

In a rotating frame let $H_I=i\hbar[f(t)a^\dagger-f(t)^*a]$. This describes the resonant complex envelope; using it for a real near-resonant force assumes the rotating-wave approximation. For a single unaddressed mode the exact propagator is $U=e^{i\theta[f]}D(\alpha)$, $\alpha=\int_0^T f(t)\,dt$. The scalar $\theta[f]$ is the same on both timing paths. It cannot be discarded when a frequency register itself controls $f$.

Let $B=D(\beta)$ be a calibrated pulse with the same rotating-frame orientation at either endpoint. The two histories $U B$ and $B U$ share the same net displacement. Their relative phase is $2\operatorname{Im}(\alpha\beta^*)$. A chronological receiver applies $B$ at the beginning conditional on control value zero and at the end conditional on value one. It traverses the same field once, applies one kick per history, and produces exactly the same joint target, control and reference state. This equivalence uses two available calibrated pulse windows. A sealed one-use black box can impose a distinct access restriction. The continuous-wave Hamiltonian by itself supplies no such box.

For a fair centered probe start in $|-\beta/2\rangle$ with a balanced control. Just before the field, the two conditional coherent amplitudes are $\pm\beta/2$. Their mean occupation is $E=|\beta|^2/4$. Here energy means the mean mode occupation of the *prepared probe* at the force input. It excludes signal-generated excitations and counts the energy of conditional displacements. Preparation, readout and associated timing costs would need their own limits when appropriate.

## An optimum at finite displacement

The null is absence of force. The alternative is $\alpha=\sqrt{x}e^{i\phi}$ with uniform $\phi$. Require zero false alarms. Pure probe preparation with auxiliary memory is allowed, as is any joint output measurement. For a fixed preparation, the best measurement projects off the pure joint null state. If the sensing mode has reduced state $\rho$, the miss probability is the angular mean of $|\operatorname{Tr}[\rho D(\alpha)]|^2$. The argument also upper-bounds any mixed strategy by supplying a purification. Phase-averaging $\rho$ weakly lowers this squared average by convexity, preserves its energy, and the resulting diagonal state can be purified. The unrestricted optimum for one exposure is therefore

$$
P_{\rm miss}^*(E,x)=e^{-x}
\inf_{\substack{\sum_n p_n=1,\ p_n\ge0\\\sum_n n p_n\le E}}
\left|\sum_n p_n L_n(x)\right|^2 .
$$

Here $L_n$ is the Laguerre polynomial and $\langle n|D(\alpha)|n\rangle=e^{-x/2}L_n(x)$. The expression is for binary detection at a fixed displacement amplitude. The familiar local phase-insensitive metrology limit and its Fock-state realization have been studied in trapped ions. [Wolf et al.](https://doi.org/10.1038/s41467-019-10576-4) · [Phase-randomized displacement estimation](https://doi.org/10.1103/7pyw-tgjd)

For the three stated $x$ at $E=1$ the exact optimum is $|1\rangle$, with miss $e^{-x}(1-x)^2$. One supporting line suffices: $L_n(x)\ge1-nx$ for every $n$ at these points. The verifier checks the finite initial range by rational arithmetic. For the remaining $n$, unitarity gives $L_n(x)\ge-e^{x/2}$, which lies above the line. This proves optimality against even rare arbitrarily energetic inputs of bounded mean energy. At $x=1$ the alternative is exactly orthogonal to the initial number state for every phase.

The centered early/late probe has full-output miss $e^{-x}[1+J_0(4\sqrt{Ex})]/2$. Its two conditional force overlaps have opposite phase; the uniform angular average of their interference supplies the Bessel function. The zero-false-alarm hit probabilities below count every launch.

| Displacement amplitude $\sqrt{x}$ | Ordinary vacuum, $E=0$ | Centered switch, $E=1$ | Optimal one-quantum receiver, $E=1$ |
|---:|---:|---:|---:|
| 0.2 | 3.9211% | 11.3053% | 11.4536% |
| 0.5 | 22.1199% | 52.3416% | 56.1925% |
| 1.0 | 63.2121% | 88.9112% | 100% |

As $x\to0$ the centered switch attains $(2E+1)x+O(x^2)$ hit probability, the optimal leading coefficient. For any pure input and one direction $\phi$, the loss of overlap is at most $x\,\mathrm{Var}(i e^{i\phi}a^\dagger-i e^{-i\phi}a)$. Averaging over directions gives at most $(2E+1)x$. Photon-number projections and conditional forces are substantive experimental capabilities; a comparison restricted to one of these readouts asks a different question.

## Frequency and arrival time

For $f(t)=(a_0/T)e^{i(\Delta t+\phi)}$, $\alpha=a_0e^{i(\phi+\Delta T/2)}\operatorname{sinc}(\Delta T/2)$ with $\operatorname{sinc}u=\sin u/u$. Owing to random $\phi$, the complete force channel for detuning $+\Delta$ equals that for $-\Delta$ in one unmodulated exposure. No input energy, repeated identical exposures or placement of a known pulse *at the endpoints* resolves the ambiguity under independent phase refresh. A pulse located anywhere within a broad flat observation window can likewise have indistinguishable arrival times if the only change to its complex integral is an unobserved phase.

At $\Delta=\pm\pi/T$, a known $\pi/2$ oscillator phase rotation **at the midpoint** makes one sign yield exactly zero displacement and the other $|\alpha|=(2\sqrt2/\pi)|a_0|$. Both alternatives still use time $T$, the same unknown-phase field, and the same input energy. The fixed rotation leaves an irrelevant known output rotation. Preparing $|1\rangle$ and setting the bright candidate to $|\alpha|=1$ distinguishes the two frequencies in one ideal acquisition. The detuning separation is $2\pi/T$ and the force scale here is specified; this example does not imply one-shot localization across an arbitrary band or at arbitrarily weak force.

Thus the impulse-order fringe alone cannot certify a search advantage. The physical source, the controls available *during* exposure and the task's allowed false alarms determine the comparison. [Unknown-frequency sensing problem of Allen et al.](https://arxiv.org/abs/2501.07625) · [Direct rational and phase-space checks](check_continuous_force_window.py)
