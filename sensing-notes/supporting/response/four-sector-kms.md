# Detecting a stationary detailed-balance violation hidden from two linear probes

Two stationary spin ensembles can have identical absorption, emission and cross spectra for both available probe contacts, at **every frequency**, while only one is in thermal equilibrium. In the eight-state model below, a switched pair measures a higher-order correlation that distinguishes them. With 90% visibility and 80% survival, **102 switched specimens** suffice for 95% success under either hypothesis. An ideal chronological receiver needs **at least 500** when a hidden sign has bias up to 5%. At exact sign balance the entire chronological experiment is independent of the hypothesis.

The distinction is experimentally specific. Each named contact is supplied once per specimen. A conventional sensor that can revisit the second contact before and after the first one reproduces the switched signal, even with the spin evolving freely. A linear harmonic oscillator driven by two displacements also behaves differently: its Weyl commutator is a state-independent phase. Ordinary quench and noise measurements remain the appropriate comparisons for that oscillator. [Chronological response benchmarks](../../02-open-systems/chronological-response.md) · [Wang and Clerk, quench spectroscopy](https://doi.org/10.1038/s41467-021-26868-7)

## A spin with an unobserved coupling orientation

Consider a spin with $H=\hbar\omega Z/2$, $\omega>0$, and two static binary orientation labels during each specimen's interrogation. For the ideal model, encode the four equally likely orientations as

$$
\theta_j=\pi/4+j\pi/2,\qquad u_j=\sin(2\theta_j)=(-1)^j,\qquad j=0,1,2,3 .
$$

The energy is independent of $j$. Contact $A=X$ acts on the spin. Contact $B=X_{\theta_j}=\cos\theta_j X+\sin\theta_j Y$ acts along the hidden transverse axis. In an equivalent three-spin encoding, two spectator signs $r,u=\pm1$ control $B=r(X+uY)/\sqrt2$. This could be programmed as a conditional spin rotation inside a sealed module. A physical realization would have to keep the orientation and its preparation record inaccessible to the receiver.

The uniform sector distribution is the same for both hypotheses. Within sector $j$, prepare the state

$$
\rho_{\lambda,j}=\tfrac12[I+(m+\lambda u_j)Z],\qquad |m|+|\lambda|\le1 .
$$

Every such state is stationary. At $\lambda=0$ the complete eight-state specimen is Gibbs at $m=-\tanh(\beta\hbar\omega/2)$. At $m=-1/2,\lambda=.4$, the two kinds of sector have excited populations .45 and .05. Neither is inverted. Both specimens have the same overall spin population, .25, and the same mean energy. Fresh specimens independently redraw the orientation and spin.

## What every chronological strategy sees

Each named contact may coherently control arbitrary meter unitaries on its two spin eigenvalues, including a bypass, a partial rotation, and storage of the result in quantum memory. Every such interaction expands in the identity and the corresponding reflection. A forward pulse at time $t$ uses $X_{\phi-\omega t}$ for lab axis $\phi$. The receiver may choose either chronological order and the visiting times. In each fixed order, its statistics are determined by overlaps of bath histories $W_{h'}^\dagger W_h$, where each history is a subword of the two named contacts in that order.

An odd number of transverse reflections is off-diagonal in spin energy, so its expectation vanishes. An even product has the diagonal form $\exp(i\varphi Z)$, with $\varphi$ an alternating sum of reflection angles. Two factors have coefficient $0$ or $\pm1$ multiplying $\theta_j$. If both histories use both contacts, the product has four factors, and the two occurrences of each named axis carry opposite signs. The coefficient of $\theta_j$ is then zero. This counting also holds with different interrogation times in the bra and ket. For all these histories the contribution proportional to $\lambda$ vanishes because

$$
\sum_j u_j e^{ik\theta_j}=0,\qquad k=0,\pm1 .
$$

Thus the full ordinary output law matches under both hypotheses, for any ancillary memory, intermediate controls, measurements, classical choice of order, and any number of independent specimens. The same counting for two factors shows that the ordinary, unsymmetrized correlation functions $\langle A(t)A\rangle,\langle B(t)B\rangle,\langle A(t)B\rangle,\langle B(t)A\rangle$ all match their Gibbs values for every $t$. This includes their linear-response and symmetrized-noise spectra.

## The observable that violates detailed balance

The equilibrium Kubo–Martin–Schwinger (KMS) relation relates negative- and positive-frequency spectral lines after exchanging the two observables. Use $S_{CD}(\nu)=\int dt\,e^{i\nu t}\langle C(t)D\rangle$, and quote line weights with the common $2\pi\delta$ factor suppressed. Define the Hermitian composite observable $W=ABA=X_{-\theta_j}$. Directly multiplying the spin raising and lowering terms gives

$$
\begin{aligned}
S_{BW}(-\omega)&=\tfrac14\sum_j p_{e,j}\,e^{-2i\theta_j}=-i\lambda/2,\\
S_{WB}(+\omega)&=\tfrac14\sum_j p_{g,j}\,e^{-2i\theta_j}=+i\lambda/2,\qquad
p_{e,j}=(1+m+\lambda u_j)/2,\quad p_{g,j}=1-p_{e,j}.
\end{aligned}
$$

Gibbs detailed balance requires $S_{BW}(-\omega)=e^{-\beta\hbar\omega}S_{WB}(+\omega)$. At $\lambda\ne0$ the opposite imaginary signs violate this relation for **every real inverse temperature**. The observable $W$ belongs to the algebra generated by the actual ports. The violation concerns a nonzero spin transition frequency and can be measured by conventional spectroscopy if the apparatus supplies $W$ as an independent pulse. It certifies a failure of equilibrium correlations. Inferring an irreversible heat current would require a separate dynamical model. [Cross-spectrum detailed balance in sensing](https://doi.org/10.1038/s41534-024-00842-9) · [Quantum spectral detailed-balance convention](https://doi.org/10.1088/1367-2630/14/12/123016)

To measure $\lambda$ with two visits, route the two spin kicks through slots $0,\tau$ so that the histories are $U_0=B(\tau)A(0)$ and $U_1=A(\tau)B(0)$. They are physical forward-time operations on one specimen. Using $X_\phi X_\psi=e^{i(\psi-\phi)Z}$ gives

$$
U_0^\dagger U_1=e^{2i\theta_j Z},\qquad
\operatorname{Tr}(\rho_\lambda U_0^\dagger U_1)=i\lambda .
$$

The delay cancels exactly for the common spin frequency. With this order-label convention the control's $Y$ mean is $\lambda$. This is the second orientation harmonic, which was absent from every chronological two-contact history. Its conversion into a spectral KMS residual uses the calibrated model above. One fringe alone cannot test arbitrary unknown spectra for thermality.

## Finite-duration pulses

The ordinary blindness has a stronger form. Let $R_\theta=e^{-i\theta Z/2}$, and allow any finite joint spin–meter operation at $A$ that is independent of the orientation. At $B$, allow any joint pulse or instrument whose complete exposed channel depends on the hidden angle by conjugation with $R_\theta$ on the spin alone. If $B$ comes first, the entrance rotation cancels on the spin-diagonal initial state. If it comes last, the exit rotation cancels when the receiver traces out the spin. Only one conjugation by $R_\theta$ remains. Even with arbitrary quantum memory, the four qubit matrix units carry only harmonics $k=0,\pm1$ under that conjugation. This proves the same chronological bound for shaped pulses, provided their control electronics and ancillary outputs do not separately encode the hidden orientation.

For the switch, use the same calibrated spin pulse $U$ at the reference axis and $U_\theta=R_\theta U R_\theta^\dagger$ at the hidden axis, separated by any common diagonal free evolution. Define the single-pulse spin-flip probability $P_{\rm flip}=|\langle e|U|g\rangle|^2$. With balanced orientation signs the $Y$ mean is exactly $\lambda P_{\rm flip}^2$. Indeed, a second harmonic in the interference term requires opposite spin transitions at the two occurrences of the hidden-axis pulse. Both reference-axis amplitudes must also flip the spin, giving the coefficient $P_{\rm flip}^2$. The Gibbs imaginary baseline vanishes because changing $\theta$ to $-\theta$ interchanges the two order histories up to a common spin rotation. With a biased polarity the switch can restore balance by independently cycling the hidden-axis drive by an additional known phase of zero or $\pi$ on each specimen, identically for both histories.

## Finite count with an imperfectly balanced polarity

Allow the independent spectator polarity $r$ to have $|\mathbb E r|\le b=.05$ under both hypotheses. The label $u$ remains balanced. A sign of bias $b$ can be generated as a fair sign with probability $1-b$ and a deterministic sign otherwise. The fair component provides identical chronological channels under both hypotheses. On the residual component, give the ordinary receiver both $u$ and the initial energy bit. These classical variables simulate its entire experiment on that component. This gives the receiver more information than arbitrary chronological measurements on the actual specimen.

Let $p_s(z)=(1+zs)/2$, $z=\pm1$. The affinity of the complete hidden spin/orientation record under the two hypotheses is $F=\tfrac12\sum_{u,z}\sqrt{p_m(z)p_{m+\lambda u}(z)}$. The enhanced receiver's one-specimen affinity is at least $1-b(1-F)$. For $N$ specimens the total variation is therefore at most $\sqrt{1-[1-b(1-F)]^{2N}}$. To achieve error at most .05 under both hypotheses, total variation must reach .9. With $m=-.5$ and $\lambda=.4$, $F=.96678619$ gives the **500-specimen ordinary lower bound**. If the biased spectator is treated as a transducer in the robust example, it is shared across both preparations and independent of spin energy. Alternatively its common nonuniform distribution can be put in the Gibbs reference by a calibrated spectator energy splitting. The $B,W$ spectral test is invariant to that independent bias.

The switch is insensitive to $r$ because both histories use the same $r$ once. With order visibility $V=.9$ and independent packet survival $\eta=.8$, a registered $Y=+1$ has probability $1/2$ at equilibrium and $(1+V\lambda)/2$ under the alternative. Within a fixed raw budget, let $R$ be the number of registered reports and $K$ the number of plus reports. Choose the alternative when $(1+V\lambda)^K(1-V\lambda)^{R-K}>1$, with a fair coin on ties.

| $m$ | Alternative $\lambda$ | Gibbs $\beta\hbar\omega$ | Switched specimens | False-positive / false-negative probabilities | Ideal ordinary floor at $b=.05$ |
|---:|---:|---:|---:|---:|---:|
| $-.5$ | $.4$ | $\ln 3$ | **102** | .04949 / .04584 | **500** |
| $-.2$ | $.6$ | $\ln(3/2)$ | **43** | .04820 / .04380 | **297** |

The second alternative has a population-inverted subset. At either operating point strict polarity balance makes even an unlimited number of ordinary two-contact packets uninformative. A common small error in all four orientation angles preserves the harmonic cancellation, while multiplying the ideal $Y$ signal by the cosine of twice that error.

For the noninverted alternative, **109 raw specimens** suffice when each finite pulse flips the spin with probability .98, with the same visibility and survival and with the stated polarity cycling. The exact false-positive and false-negative probabilities are .04920 and .04924. The ideal ordinary floor of 500 continues to allow the stronger finite-duration interface just described.

## An ordinary experiment that removes the advantage

Give the receiver two opportunities to apply $B$ around one full $A$ pulse on the same spin. In one arm apply only the early $B$, and in the other apply only the late $B$. Equally spaced times in the chronological $B$–$A$–$B$ circuit yield the same order quadrature, up to a selectable sign. Every arm still physically interacts once with $A$ and once with $B$. The extra resource is the ability to access or delay the same named contact into a second time slot.

A freely programmable mobile probe that can choose either coupling axis coherently in each of two time windows can likewise realize the two compared histories directly. Resolving the full sector label on each specimen or independently monitoring the hidden drive phases also changes the experiment. A laboratory comparison should establish which visits and records are physically available, verify phase coherence between the two routes, and measure the joint distribution of orientation and spin energy. The example targets a spectrally testable, stationary nonthermal population in a restricted two-port apparatus. [Reproduce the history, spectrum and count calculations](check_four_sector_kms.py)
