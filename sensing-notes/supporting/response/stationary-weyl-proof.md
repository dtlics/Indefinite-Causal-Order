# An exact bound for stationary probes of two mode transformations

Consider two local devices whose round-trip transformations differ by a phase when their order is reversed. For the three-mode specimen below, the best stationary receiver learns the sign unambiguously in half of all packets. It gets an erasure in the other half. This statement remains exact with arbitrary entangled probes, coherent local clocks, inverse polarity, and quantum memory between independent packets, provided the sites exchange no messages from the first contact window through the last. With equal priors the optimal error is $2^{-(N+1)}$ after $N$ packets. A flying three-mode carrier succeeds with probability $0.9330$ in one packet and can discriminate perfectly in two. [Finite qutrit construction and independent certificate](stationary-qutrit-weyl.md)

## Access to the two devices

On $d$ modes let $X|j\rangle=|j+1\bmod d\rangle$, $Z|j\rangle=\omega^j|j\rangle$, and $\omega=e^{2\pi i/d}$. The unknown sign $h\in\{-1,1\}$ is stable. Each fresh packet supplies

$$
A=VZV^\dagger,\qquad B_h=VX^{hk}V^\dagger,\qquad AB_h=z_h B_h A,\qquad z_h=e^{ih\phi},\quad\phi=2\pi k/d.
$$

The common hidden mode transformation $V$ is Haar-distributed, constant within the packet, and independently redrawn for each packet. Take $d\ge3$ and $d/\gcd(k,d)\ge3$. On a flying carrier, both orders leave the same target state up to $z_h$. Interfering them supplies an order qubit with relative phase $z_h$, independent of $V$. The sign changes its optimal single-packet equal-prior success to $(1+|\sin\phi|)/2$. In the qutrit case $k=1$, preparing two order controls in $(|00\rangle+|01\rangle+|11\rangle)/\sqrt3$ gives phases $1,z_h,z_h^2$. Their two possible output states are orthogonal.

A stationary receiver may distribute entanglement beforehand, choose its local contact time coherently, store outputs and later bring all systems together. Each site gets one use of its own stable black box. With no communication during the contact windows, local operations commute across sites. Local processing before and after a single forward call can be absorbed into the input preparation and final measurement. Coherent routing to different local memory registers at different times is included when these are realizations of the same local one-call channel transformation. The resulting upper bound allows an arbitrary joint input on both sites and a reference, parallel calls $A\otimes B_h$, and a joint measurement. Each completed pair can feed a later packet. Independently drawn frames are essential to the many-packet result.

Local coherent choices among forward, inverse and bypass can be included when their amplitudes use $A^s,B_h^u$ with $s,u\in\{-1,0,1\}$. To see why, replace $V$ by $VX^rZ^v$ for independent uniform integers $r,v$ modulo $d$. Haar measure is invariant, and the two forward gates acquire scalar phases $\omega^{-r}$ and $\omega^{hkv}$. Averaging $r,v$ removes all coherences between distinct local exponents. Their characters have periods $d$ and $d/\gcd(k,d)$, respectively. The time of a fixed-polarity visit may still be coherent. A skipped site leaves an $h$-independent marginal. A choice of two nonzero polarities gives the original ensemble with sign $suh$, by the simultaneous basis inversion $|j\rangle\mapsto|-j\rangle$ when $s=-1$. Revealing these branch choices can only assist the receiver. This argument specifies the microscopic reverse operation as the inverse. Distinct backward transfer matrices or independent meter readouts would require their own model.

## Haar average and the optimal probe

Use unnormalized channel Choi matrices with output partial trace equal to the input identity. Write $F$ for exchange of the two input or output modes, $P_a=(I+aF)/2$ and $n_a=d(d+a)/2$ for $a=\pm1$. First work at $V=I$ and denote $A\otimes B_h$ by $T$. Its matrix blocks are $P_aTP_b$, with $a$ the output parity and $b$ the input parity. On vectorized matrices the Haar average acts by common conjugation.

For clarity, the symmetry decomposition of each block uses the space of tensors with two upper and two lower indices. Symmetrizing or antisymmetrizing the upper pair fixes $a$ and doing the same to the lower pair fixes $b$. A full contraction gives the scalar representation when $a=b$. A single contraction with its trace removed gives one copy of the adjoint representation, of dimension $d^2-1$. The component with all contractions zero is the irreducible traceless tensor with the prescribed upper and lower Young symmetries. These four remaining representations are pairwise inequivalent whenever present. Their dimensions are $n_a n_b-(d^2-1)-\mathbf{1}_{a=b}$, so the antisymmetric–antisymmetric remaining component has dimension zero at $d=3$. This is the two-index instance of the mixed-tensor decomposition for $U(d)$. In the qutrit, the full traceless gate-pair space has the familiar decomposition $8\otimes8=1\oplus8\oplus8\oplus10\oplus\overline{10}\oplus27$.

The scalar component of $T$ vanishes because $A$, $B_h$ and $AB_h$ are traceless. For a traceless mode matrix $S$, embed its adjoint copy as $L_{ab}(S)=P_a(S\otimes I)P_b$. Expanding the two exchange projectors gives

$$
\|L_{ab}(S)\|_2^2=\frac{d+a+b}{4}\|S\|_2^2,\qquad
\operatorname{Tr}_2(P_aTP_b)=\frac{aB_h A+bAB_h}{4}.
$$

In the four normalized adjoint embeddings the same unit vector $B_h A/\sqrt d$ therefore has coefficients $c_{ab}(z)=\sqrt d(a+bz)/(2\sqrt{d+a+b})$. The squared norm of the full matrix block is $[d^2+(a+b)d]/4$, using $\operatorname{Tr}(A^\dagger B_h)=0$. The Haar-averaged Choi operator on the adjoint copies is $|c(z)\rangle\langle c(z)|\otimes I_{d^2-1}/(d^2-1)$. Each remaining component is proportional to its identity. Its total weight, the block norm squared less $|c_{ab}(z)|^2$, is the same for $z$ and $\bar z$. Write the sum of those common components as $H$. Each term of $H$ is supported on a definite input parity.

Covariance allows the optimal joint input marginal to have the form $\sigma=\sum_b q_bP_b/n_b$, with $q_b\ge0$ and $\sum_bq_b=1$. Indeed, randomly rotate an optimal tester on both sites and retain the rotation label. The objective is unchanged, and purifying the resulting invariant marginal preserves at least its distinguishability. For a purified input, calculate output trace distance by multiplying the Choi matrix on each side by $\sqrt{\sigma^T}$ on its input legs. The parity projectors here are real. The common term cancels, and each adjoint coefficient is multiplied by $\sqrt{q_b/n_b}$. Set

$$
S=\sum_b\frac{q_b d}{4n_b(d+2b)},\qquad D=\sum_b\frac{q_b}{4n_b}.
$$

The equal-parity coefficients are proportional to $1+z$, the opposite-parity ones to $1-z$. Their squared norms are $2(1+\cos\phi)S$ and $2(1-\cos\phi)D$. After removing a common phase, changing $h$ flips their relative imaginary sign. The trace distance of the complete outputs is thus $4|\sin\phi|\sqrt{SD}$. Both $S$ and $D$ are largest at $q_{-}=1$. Writing $n_-=\binom d2$, the exact single-packet stationary trace distance is

$$
\boxed{\displaystyle \tfrac12\|\mathcal N_+-\mathcal N_-\|_\diamond
=\frac{|\sin\phi|}{n_-}\sqrt{\frac d{d-2}}.}
$$

## What successive packets can add

For a normalized input on parity $b$, the active adjoint mass is

$$
m_b=\frac{d(1+\cos\phi)/(d+2b)+(1-\cos\phi)}{2n_b}.
$$

It is largest at $b=-1$. By parity covariance, $D_H=\operatorname{Tr}_{\rm out}H=\sum_b(1-m_b)P_b$. Since $H$ commutes with the input parity projectors, the positive Choi operator obtained by filtering its input with $D_H^{-1/2}$ on both sides is a normalized channel $J_c$ common to the two signs. In particular $H\succeq(1-m_-)J_c$. The full channel can be simulated by a flag that reveals $h$ with probability $m_-$ and supplies a common channel otherwise. On the reveal outcome the simulator runs the normalized residual channel for that sign. Independent such flags suffice even for arbitrary quantum memory and feedback between packets.

In the opposite direction, the purified antisymmetric input lets the receiver detect the adjoint sector and distinguish its two pure multiplicity states unambiguously. A pair of equally weighted normalized pure states of overlap magnitude $r$ admits an error-free read with acceptance $1-r$ under each hypothesis. Applying that measurement here yields raw sign-reveal probability $u_d$. Consequently, with two prior probabilities $\pi_\pm$, the optimal error after $N$ independent specimens obeys

$$
\min(\pi_+,\pi_-)(1-m_-)^N\ \le P_{\rm err}^*(N)\le\min(\pi_+,\pi_-)(1-u_d)^N,
$$
$$
m_-=\frac{d-1+\cos\phi}{(d-2)n_-},\qquad
u_d=\frac{\min\{d(1+\cos\phi)/(d-2),\,1-\cos\phi\}}{n_-}.
$$

At $d=3$, $k=1$, both probabilities equal $1/2$. The optimal input is the totally antisymmetric three-qutrit state $|\epsilon\rangle=\sum_{ijk}\epsilon_{ijk}|i,j,k\rangle/\sqrt6$, with the third qutrit retained as a reference. Measure the three-cycle $C|i,j,k\rangle=|k,i,j\rangle$ after applying the local gates. Common rotation $V^{\otimes3}$ commutes with $C$, and rotates the input by its determinant. Evaluating the six terms at $V=I$ yields outcome $1$ with probability $1/2$, $\omega^h$ with probability $1/2$, and $\omega^{-h}$ with probability zero. This implements the exact erasure experiment. The common-channel converse proves its optimality under fresh random frames. The same cyclic readout gives these outcome probabilities for each particular frame.

At $\phi=\pi/2$ the flying order readout is perfect in one lossless packet. The guaranteed lower and attainable upper counts below use equal priors and a 5% error target. The upper receiver guesses randomly on an all-erasure history, giving equal error under each sign.

| Modes | Stationary packets required, at least | Stationary packets sufficient |
|---:|---:|---:|
| 4 | 9 | 13 |
| 8 | 55 | 64 |
| 16 | 257 | 276 |
| 32 | 1,105 | 1,141 |

## Physical comparison

Laboratory work has demonstrated three-dimensional photonic holonomy and non-Abelian interference between opposite orderings of optical transformations. Those experiments support the optical ingredients. The common, freshly varying mode frame, the exact clock/shift algebra and the unavailable mode calibration are additional assumptions of this sensing model. A fixed known frame lets stationary probes identify the cyclic shift directly. The resource count here is per application of each whole $d$-mode transformation. [Three-dimensional photonic holonomy](https://doi.org/10.1038/s41567-022-01807-5) · [Non-Abelian optical Aharonov–Bohm interferometer](https://arxiv.org/abs/1906.03369)

With classical communication across the dwell and enough shared entanglement, stationary sites can also implement the flying-carrier protocol. Encode the target and a dummy register at the two sites conditional on the distributed order control. After the early call, teleport one register in each direction using two pre-shared $d$-dimensional Bell pairs. Send both Bell outcomes and correct both receivers before the late call. The joint teleporter implements a register exchange even for states entangled with the order control. Uniform Bell outcomes leave no timing record. Decode the target after both calls. The switch and this distributed implementation therefore agree once bidirectional communication, time-delocalized local calls, and suitable encoding and decoding are supplied. A comparison on an actual device needs the communication time, mode loss and cost of the distributed entanglement. [Time-delocalized subsystem formulation](https://arxiv.org/abs/1801.07594)
