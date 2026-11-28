# Measuring the direction of a three-state dissipative current

A reservoir can retain a record of **which transition occurred** and a quantum switch can still reveal the current direction. Consider a ring of three levels with independent jumps along each edge, a common private basis and three equal-duration calls. At a mean of 0.20 forward jumps per call and zero backward rate, three cyclic orders distinguish the current from its reversal with **63.7490%** success. A two-route switch reaches **61.9070%**. An ideal receiver using all three calls in a definite order reaches at most **60.8441%**, including arbitrary quantum memory. These are equal-prior, single-triple decisions. At 90% survival and 90% visibility for the full three-route experiment, success is **61.1367%**.

## Which quantity is sensed?

Index the levels by \(j=0,1,2\) modulo three. The native Lindblad operators are \(\sqrt{k_+}|j+1\rangle\langle j|\) and \(\sqrt{k_-}|j-1\rangle\langle j|\), independently for each \(j\). There is no additional evolution in the specified interaction frame. The hypotheses exchange \(k_+\) and \(k_-\). In the uniform stationary state the signed flux through **each** bond is \((k_+-k_-)/3\). For positive rates, the logarithm of the ratio of forward-cycle to reverse-cycle rates is \(3\log(k_+/k_-)\). A sustained bias requires driving or multiple reservoirs. Converting this jump current to heat requires the energies and bath association of the transitions.

Each call evolves for time \(\tau\), then applies a native clock \(Z|j\rangle=\omega^j|j\rangle\), with \(\omega=e^{2\pi i/3}\). A common private \(H\in SU(3)\) conjugates both the clock and the jumps. Each named cell has an independent environment. The definite-order bound uses a Haar-distributed common frame as a hard one-triple prior. Exposing the native basis, a separate clock, the bath output, or widely adjustable dwell times gives the receiver additional information. For instance, with calibrated basis and the one-way rate above, a definite-order receiver that reads the ending level of each call reaches **68.4081%**. [Known-frame and dwell comparisons](poisson-qutrit-noise.md)

## From physical edge jumps to a three-route measurement

Let \(\Lambda=(k_++k_-)\tau\), \(a=e^{-\Lambda}\), and \(p_n\) be the probability that two independent Poisson counts of means \(k_+\tau,k_-\tau\) have difference \(n\bmod3\). A physical edge jump records the incoming level in the environment. Writing \(\Delta\) for dephasing in the native basis and \(X|j\rangle=|j+1\rangle\), the finite-time noise before the clock is

\[
 \mathcal N(\rho)=a\rho+
  \sum_{n=0}^2 (p_n-a\delta_{n0})X^n\Delta(\rho)X^{-n}.
\]

This also distinguishes two physical models with identical population trajectories. For input \(|+\rangle=\sum_j|j\rangle/\sqrt3\), the noise above gives return probability \((1+2a)/3\) before the clock. A Poisson sequence of whole-qutrit \(X\) or \(X^\dagger\) kicks preserves that input with certainty.

Since \(\Delta(\rho)=\sum_{m=0}^2 Z^m\rho Z^{-m}/3\), the whole cell has a mathematically equivalent mixture of \(Z^mX^n\) with weights

\[
 \mu(m,n)=a\,\delta_{m1}\delta_{n0}+(p_n-a\delta_{n0})/3.
\]

For three independent calls in the same hidden frame, the [three-use Weyl orbit reduction](poisson-qutrit-noise.md) gives the ideal three-route trace distance as the absolute value of \(J=3\sum_{u,v}\mu(u)^2\mu(v)\operatorname{sign}_3[\det(u,v)]\), where the residues \(0,1,2\) have signs \(0,+1,-1\). Set \(b_n=(p_n-a\delta_{n0})/3\). Terms involving only \(b_n\) average to zero upon summing the clock exponents. The terms containing the distinguished vector \((1,0)\) give

\[
 J=9a(b_1-b_2)(2b_0+a-b_1-b_2)
  =a(p_1-p_2)(3p_0-1+a).
\]

A Fourier readout of the routes \(123,231,312\) gives probabilities \((0.5753260,0.3498268,0.0748471)\) at the stated operating point. Reversing the current exchanges the last two entries. The trit estimates the direction statistically. For a specified sequence of physical edge records it can have more than one possible value. The two-route distance is \(\sqrt3|J|/2\), and the ordinary distance is at most \(0.788718|J|\). A route-independent erasure probability \(1-\eta\) and uniform attenuation \(V\) of off-diagonal route terms give success \((1+\eta V|J|)/2\). [Ordinary tester certificate](../supporting/response/three-iid-qutrit-certificate/README.md)

## Which environment records can the two routes share?

The physical Kraus list consists of \(K_{\varnothing}=\sqrt a\, Z\) and \(K_{j,n}=\sqrt{p_n-a\delta_{n0}}\,Z|j+n\rangle\langle j|\), in the native frame. For fixed records \(r_1,r_2,r_3\) the unnormalized joint state for pure input \(|\psi\rangle\) is

\[
 \frac{1}{\sqrt3}\sum_{\pi\in\{123,231,312\}}
 |\pi\rangle K_{r_{\pi_3}}K_{r_{\pi_2}}K_{r_{\pi_1}}|\psi\rangle.
\]

Sum the corresponding density matrices over the records to obtain the observed state. The label belongs to the **named cell** across all routes. This expression allows different edges to leave perfectly distinguishable records. If the same edge emits in different absolute time bins depending on the route, the temporal record can also distinguish the routes.

For a quantitative example, give each physical jump an independent temporal marker whose inner product is the same real \(\xi\) for each pair of route times at its cell. A history with \(N\) jumps supplies a factor \(\xi^N\) to its cross-route term. Multiplying a Poisson weight by \(\xi^N\) rescales its mean by \(\xi\) and contributes \(e^{-(1-\xi)\Lambda}\) per cell. Hence \(J_\xi=e^{-3(1-\xi)\Lambda}J(\xi k_+\tau,\xi k_-\tau)\), writing \(J\) as a function of the mean counts. With \(\eta V=0.81\), temporal overlap 0.97 gives **60.8653%** success, and 0.96 gives **60.7741%**. The ideal ordinary ceiling lies between them. At zero overlap the only surviving coherence comes from three empty jump records and carries no directional information. The overlap is a property of the bath modes and requires measurement or physical control.

## Unequal transition rates and laboratory access

There is an exact extension if the **source** can randomly cycle the three state labels before each exposure and undo that relabeling afterward, with independent private choices across cells. Let \(R\) be the physical population generator in column convention, \(u_j=-R_{jj}\), and \(P=e^{\tau R}\). Averaging labels makes the population kernel circulant, with \(p_n=\sum_jP_{j+n,j}/3\). An off-diagonal \(|j\rangle\langle l|\) survives only a no-jump history, with factor \(e^{-(u_j+u_l)\tau/2}\). For three levels the cyclic average is the same for every off-diagonal. The preceding formulas therefore hold with \(a=\sum_j e^{-(u_j+u_{j+1})\tau/2}/3\). If the stationary populations are uniform, time reversal transposes \(R\), exchanges \(p_1,p_2\), and preserves \(a\). For nonuniform populations or additional coherent dynamics, identifying the compared experiments with current reversal requires a separate model.

A candidate trapped-ion implementation would pump each directed Raman transition through a distinguishable reservoir mode or resettable ancilla. It would have to keep the outgoing mode for each named cell coherent across route times. Trapped-ion experiments have demonstrated optical-pumping implementations of engineered dissipative processes and separately used coherent \(X_3\) permutations as spin echoes. A superconducting transmon experiment implemented coherent 35 ns qutrit \(X\) and Hadamard gates with mean benchmark fidelity 99.5%. These are component demonstrations. [Engineered trapped-ion dissipation](https://doi.org/10.1038/nature09801) · [Trapped-ion cyclic permutations](https://doi.org/10.1038/s41467-023-37375-2) · [Superconducting qutrit gates](https://doi.org/10.1103/vwzp-szjp)

Measured qutrit relaxation can be strongly asymmetric. A superconducting experiment extracted \(1\to0,2\to1,2\to0\) rates of **28.3, 180 and 39.1 kHz**, respectively, and modeled each edge with its own Lindblad operator. A separate three-level superconducting refrigerator measured signed heat flow directly from microwave waveguide power in \(4\,\mu{\rm s}\) windows. Such an output is an ordinary current probe when the relevant waveguides are accessible. Neither experiment tested coherent permutations of three opaque dissipative cells. [Measured edge rates, Table S1](https://journals.aps.org/prresearch/supplemental/10.1103/PhysRevResearch.3.L042007/csfq_qutrit_rb_SM.pdf) · [Measured heat currents](https://doi.org/10.1038/s41467-025-67751-z)

The standard-library checker enumerates all \(10^3\) triples of physical Kraus operators, compares their Fourier data with the closed form and cubic Weyl moment, and encloses the benchmark contrast with rational Poisson-tail bounds. It also checks the temporal-marker formula and an example with unequal rates. [Standalone verification](check_resolved_qutrit_edges.py)
