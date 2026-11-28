# Reading the direction of mechanical rotation with two delayed impulses

Two phase contacts on one moving, two-dimensional oscillator can determine the sign of its rotation even when the instantaneous position distributions agree. In a specified two-window model with poor local phase references, **25 switched packets reach 95% success. The optimal fixed-clock chronological receiver needs between 3,199 and 3,205 packets.** At 85% usable throughput and 90% interferometer visibility, 43 switched packets suffice, counting every launch. If the local phase reference is stable, an ordinary impulse followed by a Ramsey readout suffices in seven packets. Two spatially distributed, time-entangled carriers provide another way to match the switched signal even with the drifting references.

The parameter is the sign of a gyroscopic response. The connection to gravitational-wave speed meters is the optical subtraction of two mechanical configurations at different times. Measurements of real mirrors already demonstrate this velocity-like transfer function. Sensing the antisymmetric response of two mechanical coordinates requires the additional impulse and phase-reference conditions below. [Measured speed-meter transfers and original data](../supporting/analogue/speedmeter-data.md) · [Chen's Sagnac speed-meter theory](https://doi.org/10.1103/PhysRevD.67.122004)

## What the order fringe measures

Port \(A\) gives the mechanics a momentum impulse \(\hbar a\) through \(e^{iaX_A(t)}\); port \(B\) acts as \(e^{ibX_B(t)}\). A single mobile carrier visits one port at time 0 and the other at \(\tau\). These are two timed couplings to a **shared** mechanical system. Its free evolution is included in \(X_s(t)\). Denote the two branch operators by \(U_1=e^{ibX_B(\tau)}e^{iaX_A(0)}\) and \(U_0=e^{iaX_A(\tau)}e^{ibX_B(0)}\). The measured complex coherence is \(C=\langle U_0^\dagger U_1\rangle\). Reversing output phase conventions conjugates \(C\).

In the laboratory frame the histories are \(BFA\) and \(AFB\), with \(F=e^{-iH\tau/\hbar}\). For stationary input and a traced mechanical output, the same two-order experiment is obtained by switching \(F^{1/2}AF^{1/2}\) and \(F^{1/2}BF^{1/2}\) on the full mechanical target. The common half-dwells at the ends cancel from the readout. Free motion continues when a contact's optical charge is zero. Tracing the mechanics after each individual contact would remove the very response being measured. This distinction matters when comparing the model to results for switches of reduced channels. [Temporal ordering of physical contacts](../02-open-systems/chronological-response.md)

Suppose the two positions commute at equal times and \(K_{ij}=[X_i(0),X_j(\tau)]/(i\hbar)\) are c-numbers, as in linear canonical mechanics. Multiplying the four Weyl operators in their actual order gives

\[
\begin{aligned}
 L&=a[X_A(0)-X_A(\tau)]-b[X_B(0)-X_B(\tau)],\\
 C&=e^{i\Phi}\langle e^{iL}\rangle,\\
 \Phi&=-\tfrac{\hbar}{2}\{a^2K_{AA}-b^2K_{BB}
                    +ab(K_{BA}-K_{AB})\}.
\end{aligned}
\]

The identity holds for any initial mechanical state with the stated commutators. The characteristic function contains motion and its fluctuations. The other phase includes the difference between the response to an impulse along \(A\) read at \(B\) and that to an impulse along \(B\) read at \(A\). Where the contrasts are nonzero, set \(P(a,b)=C(a,b)C(-a,-b)\). Then \(\arg[P(a,b)/P(a,-b)]=-2\hbar ab(K_{BA}-K_{AB})\) modulo \(2\pi\). This calibration method requires reversible signed kicks **between experiments** and a consistent analyzer phase. Conventional driven experiments have observed strong mechanical nonreciprocity directly. Linear classical mechanics also gives the impulse-response matrix. [Optomechanical nonreciprocity experiment](https://doi.org/10.1038/s41586-019-1061-2) · [Magnetic oscillator susceptibility](https://doi.org/10.1103/PhysRevA.42.4519)

For two independent free test masses the cross kernels vanish and \(K_{ss}=\tau/m_s\). The observable \(L\) becomes a weighted relative velocity times the interval. The recoil phase from the two masses cancels at equal masses and equal kick magnitudes. Thus a detected velocity fringe by itself supplies no evidence for directional cross-response. Also, with \(Z_0=aX_A(0)+bX_B(0)\) one has \([Z_0,L]=2i\Phi\). Closing the mechanical displacement exactly, so that \(L\) is scalar, sets \(\Phi=0\) in this model.

## A sign decision at a mechanical revival

Take \(H=H_{\rm iso}-\Omega L_z\) with \(H_{\rm iso}=(p_x^2+p_y^2)/(2m)+m\omega^2(x^2+y^2)/2\), \(|\Omega|<\omega\), \(X_A=x,\ X_B=y,\ a=b=k\). With \(R\) a planar rotation, \(\mathbf X(t)=R(-\Omega t)[\mathbf X(0)\cos\omega t+\mathbf p(0)\sin(\omega t)/(m\omega)]\). In a centered isotropic thermal state of \(H_{\rm iso}\), stationary for both signs of \(\Omega\), let \(\bar n\) be the occupation per mode and \(\chi=\hbar k^2/(m\omega)\). Then

\[
 C=\exp[-\chi(2\bar n+1)(1-\cos\omega\tau\cos\Omega\tau)]
   \exp[-i\chi\sin\omega\tau\sin\Omega\tau].
\]

Choose the two equally likely hypotheses \(\Omega=\pm\omega/5\), a ground-state preparation, and \(\omega\tau=5\pi/2\). They have identical position marginals and opposite phase. The \(Y\) readout has signed contrast \(d_{\rm sw}=e^{-\chi}\sin\chi\), maximized in the first positive lobe at \(\chi=\pi/4\). This is \(d_{\rm sw}=0.32239694\), or 66.1198% single-shot success. Independent preparation per packet is essential to the finite count. Majority readout of 25 shots gives error 4.7144%. With independent sign-blind erasures guessed fairly and a multiplicative visibility \(0.85\times0.90\), 43 launches give 4.9231% error.

## The access comparison

The fixed-clock chronological receiver chooses \(A\) then \(B\), or \(B\) then \(A\). It can keep arbitrary external systems, use coherent bypasses and change controls after the first visit. Each local contact has binary occupation, 0 or 1. Occupation 1 applies \(e^{i(kX_s(t)+\xi_s)}\); occupation 0 is an undisturbed bypass. The two local phase offsets are independent, unknown to the receiver, constant across the two possible arrival times within a packet, and renewed for every independent packet. Their first harmonic has calibrated real magnitude \(\lambda=|\mathbb E e^{i\xi_s}|=0.05\), identical at the two ports after mean-phase calibration. Five percent describes **local interference with bypass**, independently of the visibility of the order interferometer. Each switched path occupies both contacts once, so both local offsets cancel exactly. The mechanics, offset records and any outgoing reference beams are inaccessible.

Here is a full process bound rather than a comparison to a particular readout. For early occupation \(n\) and late occupation \(m\), each zero or one, let \(G^\pm\) be the overlap matrix of the private histories. At the specified revival put \(u=\lambda e^{-\chi/4}\). The later coordinate in one chronology is the other sign of the early coordinate's conjugate momentum, with zero symmetrized covariance in the prepared state. Direct multiplication gives, up to exchanging hypothesis labels,

\[
 G^\pm_{nm,n'm'}=u^{|n-n'|+|m-m'|}
 \exp[\,\pm i\chi(n+n')(m-m')/2\,].
\]

The reverse chronological order exchanges the signs. All amplitudes with the same late charge share the early Gram matrix \(A_{nn'}=u^{|n-n'|}\). Given this Gram matrix, there is a short certificate that **one classical noisy sign bit can simulate the whole chronological packet**, including operations a receiver inserts between its two contacts.

Take \(G=G^+\) and \(t=0.02908\). The two Hermitian matrices \(H_\pm=\operatorname{Re}G\pm i\,\operatorname{Im}G/t\) are positive definite and have unit diagonal. The checker encloses their entries using rational intervals, then certifies positive definiteness using integer principal minors with a rounding margin. Each \(H_\pm\) is physically implementable as a two-step process. On early charge \(n\) retain a private vector \(|a_n\rangle\) with Gram \(A\). On late charge \(m\), send \(|a_n\rangle\) isometrically to \(|e_{nm}\rangle\) from a Gram decomposition of \(H_\pm\). The isometry exists for each \(m\) because the within-\(m\) overlaps are exactly \(A\). No knowledge of a future control is used. Thus a coin with bias \(+t\) or \(-t\) selecting between these two processes gives \(G^+\) or \(G^-\), respectively. A simulator can store an independent coin for each open packet, including if calls are interleaved. The first-port choice can depend on earlier observations. Reversing that order just exchanges which endpoint its coin selects.

Any chronological decision is therefore at most as informative as reading the independent coins themselves. At 3,197 coins the exact majority error is 5.0013956%. A fair tie at 3,198 gives the same optimal error. This proves the **3,199-packet lower bound**. An attainable strategy gives an unconditional early kick and uses a balanced superposition of late kick and bypass. It has contrast \(u\sin\chi=0.02905236\) and succeeds at least 95% in **3,205** packets. Immediate access to a calibrated local reference changes the result: at \(\lambda=1\) the same ordinary strategy succeeds at least 95% in **seven** packets.

## Physical interpretation and limits

This comparison attributes the gain to canceling two unknown local phase zeros while retaining a phase generated by mechanical dynamics. A conventional two-carrier alternative assigns one carrier permanently to each site, in an entangled superposition of “early \(A\), late \(B\)” and “late \(A\), early \(B\).” It creates precisely \(U_1\) and \(U_0\) on the same oscillator and cancels the same local offsets. It uses two emitted carriers, the same two occupied contacts and a pair readout. In a two-slot, one-mobile-carrier implementation the switched route avoids the second source particle and its detection. A conventional sensor with direct readout of either coordinate, repeated access to a site, a sustained phase pilot, or freely tunable contact strengths also has a different information budget. When a local offset persists across only two packets, a chronological receiver can compare their phases. It reaches 95% in 22 packets when each one-packet local visibility is still 5%. Larger local charge alphabets require their higher phase harmonics in the process bound. [Paired reference measurements](../supporting/analogue/mechanical-phase-memory.md) · [Timed local-probe construction, backaction and loss](../supporting/response/twist-time-bins.md)

The required kick is substantial: \(k x_{\rm zpf}=\sqrt{\pi/8}=0.627\), where \(x_{\rm zpf}=\sqrt{\hbar/(2m\omega)}\). For an illustrative 10 ng mechanical mass at 100 kHz, a single reflection of 1,064 nm light gives \(k x_{\rm zpf}\simeq3.4\times10^{-8}\). The tabletop optical data validate the delayed optical *readout*; they supply no demonstration of this kick or of independently drifting local references with a stable order fringe. A trapped-particle impulse interferometer is a closer platform for testing the impulse magnitude. The required two-coordinate rotation, return timing, phase correlations and admissible conventional readouts remain to be demonstrated together. [Trapped-ion recoil and ordinary motional readouts](../supporting/response/trapped-ion-gyro.md) · [Trapped-ion impulse interferometry](https://doi.org/10.1103/PhysRevLett.126.153604) · [Optical data replay](../supporting/analogue/speedmeter-data.md) · [Operator, rational process and exact finite-count checks](check_dynamical_mechanical_susceptibility.py)
