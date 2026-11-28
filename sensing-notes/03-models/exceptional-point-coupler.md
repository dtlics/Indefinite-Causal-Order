# What a switch measures at a passive optical exceptional point

**Two noncommuting, lossy couplers can exhibit a measurable switch fringe across an exceptional point while an ordinary two-detector experiment produces exactly the same counts.** In the example below, 46.88% of incident photons are lost at the exceptional point. Including those events gives Fisher information **2.2020 per incident photon** for the dimensionless coupling. Every point on the switched response curve has a forward, fixed-order counterpart. The result applies to specified pairs of couplers and access to their optical output modes.

## Two waveguides and one perturbation

Klauck et al. fabricated fused-silica directional couplers with loss in one waveguide. They measured a change in two-photon interference across an exceptional point using a sequence of chips with different losses. Their reported coincidence measurements selected runs in which both photons survived. The sensing calculation here uses that coupling model and a proposed, phase-shifted companion section. It treats a common change of the inter-guide coupling as the unknown signal and counts every incident photon. The paired, switch-versus-forward measurement has not been demonstrated in that experiment. [Klauck et al., device, Hamiltonian and coincidence data](https://pmc.ncbi.nlm.nih.gov/articles/PMC11708895/)

Let $g$ be the inter-guide coupling, $2\gamma$ the amplitude-loss coefficient of the second guide, and $\ell$ the section length. Write $q=g/\gamma$, $x=\gamma\ell$. The one-photon transmission matrix is

$$
K=e^{x(-I+Z-iqX)}=e^{-x}[aI+f(Z-iqX)],\quad
a=\cosh(x\sqrt{1-q^2}),\quad
f=\frac{\sinh(x\sqrt{1-q^2})}{\sqrt{1-q^2}} .
$$

The propagation-generator eigenvalues are $\gamma[-1\pm\sqrt{1-q^2}]$. They coalesce at $q=1$. Both $a$ and $f$ have convergent power series in $1-q^2$, with $a=1$ and $f=x$ at the exceptional point. The measured finite-length transfer is smooth through the square-root singularity of the individual eigenvalues. Separate work on non-Hermitian sensing also distinguishes the eigenvalue response from the noise and precision of the measured output. [Langbein](https://doi.org/10.1103/PhysRevA.98.023805) · [Lau and Clerk](https://arxiv.org/abs/1805.11760)

## The matched forward receiver

Choose $A=K$ and $B=ZKZ$. A relative $\pi$ rail phase before and after the second matched section reverses the sign of its evanescent coupling in this basis. Both sections respond to $q$. Absorption and coherent coupling make $AB\ne BA$ at the exceptional point. But $AB=Z(BA)Z$. With the photon's path as order control, the full surviving transfer is

$$
 W=|0\rangle\langle0|\otimes BA+|1\rangle\langle1|\otimes AB
   =C_Z(I\otimes BA)C_Z,\qquad
 C_Z=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes Z.
$$

The right-hand side sends the photon through $A$ then $B$ once each. The two rail phases are calibrated local controls. The abstract joint comparison assumes a spectator path, polarization, or time-bin label on which the forward chip acts identically. For the incident rail and detector counts below, the receiver needs no spectator or controlled gate.

Loss is part of the comparison. For a one-photon input $\rho$, the output of the passive optical network with inaccessible vacuum loss ports is $W\rho W^\dagger$ on the surviving modes and $\operatorname{Tr}[(I-W^\dagger W)\rho]$ on the vacuum flag. This equality extends to inputs entangled with a retained ancilla by taking the partial trace over the optical input for the lost block. More generally a passive network maps field operators as $\hat b=W\hat a+L\hat e$, with $LL^\dagger=I-WW^\dagger$. For vacuum or equal-temperature thermal Gaussian loss ports, their contribution to the output channel is determined by this last matrix. Identical $W$ means identical output states also for multiphoton probes in this linear optical architecture. Technical losses or dark counts common to both readouts act as an additional channel on the same statistics.

## Counts at and around the exceptional point

Send a heralded photon into rail zero. In the switched interferometer $W_+=(BA+AB)/2$ is diagonal, and $W_-=(BA-AB)/2=2qf^2e^{-2x}Y$. The bright component stays in rail zero and the dark component exits in rail one. In fixed order, $BA=W_++W_-$, so **counting the two output rails directly** gives the same three probabilities

$$
 p_+=e^{-4x}|(a+f)^2+q^2f^2|^2,\qquad
 p_-=4e^{-4x}q^2|f|^4,\qquad p_{\rm loss}=1-p_+-p_- .
$$

| $x=1$ | Bright or rail 0 | Dark or rail 1 | No output photon | Fisher information in $q$ |
|---|---:|---:|---:|---:|
| $q=0.9$ | 0.53271 | 0.06730 | 0.39999 | 2.35066 |
| $q=1.0$ | 0.45789 | 0.07326 | 0.46885 | 2.20202 |
| $q=1.1$ | 0.38678 | 0.07699 | 0.53623 | 2.04423 |

At $q=1$, $p_-=4x^4e^{-4x}\le4e^{-4}$. At $x=1$ the derivatives in table order are $e^{-4}(-40,8/3,112/3)$. The reported information is $\sum_j(\partial_qp_j)^2/p_j$ for all three outcomes. The entire trinomial distribution agrees for any number of incident photons measured in independent trials. Sensitivity of a normalized conditional fringe alone would discard the cost of preparing its surviving photons. [Reproduce the propagation, loss and Fisher-information checks](../supporting/exceptional-point/check_coupler.py)

There is also a precision bound that survives access to the scattered photon and its whole loss reservoir. In the vacuum, a passive unitary dilation with one incident photon stays in the zero- or one-excitation sector. If $q$ perturbs only the rail coupling, the dilation's Hamiltonian derivative per unit propagation length has norm $\gamma$ on that sector. The second, sign-shifted coupler has the same bound. The derivative generator of either chronological or coherently controlled propagation through two sections of length $\ell$ is an integral of unitary conjugates of these local derivatives, of norm at most $2\gamma\ell=2x$. Consequently $F_Q(q)\le16x^2$ for the output, including any reference or protected order qubit. This bound addresses finite-length probing with a parameter-independent bath. Pump-dependent gain or a perturbation of the loss coupling changes that generator.

## Which conclusions survive a change of device?

- **Independent reciprocal sections.** A second simple forward comparator covers the unpolarized-probe dark port even if the couplers have independently changing loss or coupling. Suppose each cell has a symmetric one-way transfer matrix in the common calibrated input/output basis, $A^T=A,\ B^T=B$. Then $U=BA$ and $AB=U^T$. For $d$ internal modes the switched dark-port probability per incident photon is $\|U-U^T\|_F^2/(4d)$. Send half of a normalized maximally entangled mode pair through $U$ and project the surviving joint state onto its antisymmetric subspace. The identity $\mathrm{SWAP}|U\rangle\!\rangle=|U^T\rangle\!\rangle$ gives exactly that probability, with loss retained. General reciprocal multiport devices relate the reverse and forward **opposite-port** transfers by transposition. Treating each one-way transfer as symmetric requires additional geometry, as in the uniform two-guide sections above.
- **Dynamical loops and poles.** The full $C_Z$ identity holds for an arbitrary longitudinally ordered or frequency-dependent transfer $A$ whenever $B=ZAZ$ across the measured modes and bandwidth. Thus a chiral mode conversion inside a section, or an actual resonance pole in its frequency response, does not by itself produce a switch advantage under this relation. The tabulated model has a propagation-generator exceptional point. An experiment has observed direction-dependent mode conversion in a waveguide enclosing an exceptional point. A claim about a directional sensor additionally requires the full forward/reverse scattering and noise model, including the ordinary choice of input and output ports. [Doppler et al., dynamical encircling](https://doi.org/10.1038/nature18605)
- **Protected controls and active media.** The photon carries the path bit in the matched linear optical model. An independently surviving order qubit can still be read after absorption. Its coherence then depends on overlaps between reservoir states for early and late loss, quantities absent from the measured transmission matrix. If loss leaves orthogonal records of the two orders, a forward simulation can reproduce the resulting incoherent loss block by dephasing its control on the vacuum flag. An active amplifier, unequal thermal reservoirs, or monitored loss ports likewise require the added noise and accessible records of their physical dilations. The result above leaves these interfaces open. Active exceptional-point sensors have been analyzed explicitly with quantum noise and heterodyne detection. [Zhang et al., quantum noise in exceptional-point amplifiers](https://doi.org/10.1103/PhysRevLett.123.180501)
