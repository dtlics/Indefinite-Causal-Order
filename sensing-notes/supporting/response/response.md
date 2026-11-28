# Response spectroscopy with a quantum switch and a chronological control experiment

A switched interferometer can give a phase proportional to a commutator. That observation alone does not imply a sensing advantage for the retarded susceptibility. For calibrated spin interactions one chronological pulse sequence reproduces the real-time response exactly, including measurement backaction. For an ordinary class of optical imaging channels the full switched channel even discards the differential phase one wishes to image.

## What a switch reads, and when the two orders exist

In the interaction picture take Hermitian probe couplings \(X=X(t_1)\), \(Y=Y(t_2)\), \(t_1<t_2\), and initial specimen state \(\rho\). For \(A=e^{-igX}\), \(B=e^{-ihY}\), one quadrature of an ideal switch on \(A,B\) is the imaginary part of
\[
 L=\operatorname{Tr}(\rho A^\dagger B^\dagger A B)
   =1-gh\langle[X,Y]\rangle+O(g^2h+gh^2).
\]
The detected quadrature depends on the choice of which branch is labelled zero. The sign convention above fixes it. The leading imaginary part is a real multiple of the real retarded response, with the step function supplied by the chosen positive delay. At finite pulse area this expression is a group-commutator or out-of-time-order correlation, not the full cross spectrum. It does not return the symmetrized fluctuations independent of that response, or all operator orderings of a non-Gaussian polyspectrum.

The switch formula treats \(A(t_1)\) and \(B(t_2)\) as the *same* two operations in both histories. An unrecorded, freely evolving material specimen has just one forward clock. Merely putting the \(Y\) pump first and \(X\) second in the other optical arm couples there to \(Y(t_1),X(t_2)\). Generally these are different operators. A genuine switch of the original Heisenberg-picture operations requires a separately accessible channel implementation, suitable storage and replay, a reversed evolution, or another explicit equivalent. Its cost and coherence have to be included. Pump–probe spectroscopy already supplies the chronological order with no such extra access. Ordered quench sensing of environmental response and ordered measurements of multi-time functions are established. [Wang and Clerk](https://doi.org/10.1038/s41467-021-26868-7) · [Pedernales et al.](https://doi.org/10.1103/PhysRevLett.113.020505) · [Linear-response framework for quantum simulation](https://doi.org/10.1038/s41467-024-47729-z)

## Exact two-contact comparison for signed spin couplings

Assume \(X^2=Y^2=I\), as for Pauli couplings. Each shot uses one signed pump contact of area \(g\) and one readout contact of peak area \(h\). The apparatus must supply a sign-reversible pump and a Ramsey meter that coherently chooses between bypassing the read coupling and applying \(B\). Signs may be set by pulse phase or by a calibrated spin flip for a dispersive interaction. A generic opaque channel does not automatically give coherent bypass, a known phase reference or reversible coupling signs.

In the chronological experiment choose a uniform classical sign \(s=\pm1\), apply \(A_s=e^{-isgX}\) at \(t_1\), then read the Ramsey sine quadrature for \(e^{-ihY}\) at \(t_2\). Choose the ancilla measurement sign so that its binary output \(m\) has conditional mean \(\langle A_s^\dagger\sin(hY)A_s\rangle\). Report \(s m\). One fresh sample per shot suffices; cycling the signs does not double the required shot count. Averaging them gives
\[
 \mu_{\rm ord}= i\sin g\cos g\,\sin h\,\langle[X,Y]\rangle.
\]

To isolate the same response in a switched experiment, draw independent \(s,r=\pm1\), measure the branch quadrature with conditional mean \(\operatorname{Im}\langle A_s^\dagger B_r^\dagger A_sB_r\rangle\) for \(B_r=e^{-irhY}\), and report \(s r m\). In the expansion of the four factors the sign average selects exactly one \(X\) and one \(Y\), since each generator occurs twice and squares to identity. The surviving signed operator is \(-\sin g\cos g\,\sin h\cos h[X,Y]\). Thus **the entire binary likelihood for the isolated response obeys**
\[
   \mu_{\rm sw}=\cos h\,\mu_{\rm ord}.
\]
A fixed-order experimentalist can generate the switched distribution exactly by independently flipping the reported ordinary bit with probability \((1-\cos h)/2\). This result covers an arbitrary initial state and calibrated angles. Consequently this switched phase-cycled readout cannot improve any decision or estimation task based solely on that response statistic. The theorem does not compare every possible joint target-control measurement, or a specified prior that also encodes information about the desired quantity in other observables.

If the read interaction natively has the symmetric form \(e^{-ih Z_{\rm meter}\otimes Y}\), use opposite signs in the two Ramsey arms. The corresponding sine readout is \(\sin(2hY)\). Its chronological signed mean is **twice the switched mean**, exactly, also for angle or pulse-area variation unknown to the observer. In that hardware the ordinary bit is flipped with fixed probability \(1/4\) to simulate the switched statistic, independently of pulse areas. The symmetric interaction is an explicit access assumption; it cannot be inferred from the single opaque gate \(e^{-ihY}\).

For fixed pulse magnitudes the binary Fisher information for an unknown state parameter affecting \(c=i\langle[X,Y]\rangle\) is \(u^2(\partial_\theta c)^2/[1-u^2c^2]\) when the mean is \(uc\). At weak \(g,h\), both the on/off chronological and the switched signed experiment have \(u=gh+O(g^3h+gh^3)\). Their shot-noise rates coincide to leading order, with the additional switched factor \(\cos h\) at finite area. Probe-induced changes at \(t_1\) are retained in the signed measurement identity. A comparison that treats the chronological probe’s backaction as an error would remove the physical response itself.

## Second- and third-order causal response

Let contacts \(X_1(t_1),\ldots,X_k(t_k)\) occur at increasing times, followed by \(Y(t_{k+1})\). In each shot choose independent signs \(s_j\), apply the \(k\) pumps in that chronological order, and read the same binary sine quadrature. Multiplying the readout by \(\prod_j s_j\) gives, for involutive generators,
\[
 \mathbb E[m\prod_j s_j]
 =i^k\,\sin h\,\prod_{j=1}^k\sin g_j\cos g_j
   \left\langle[X_1,[X_2,\ldots,[X_k,Y]\ldots]]\right\rangle .
\]
It follows by taking the odd part of each Heisenberg conjugation, from the innermost operation out. This is the ordered second- or third-order response for \(k=2\) or \(3\), up to the chosen source sign and the conventional factors of \(\hbar\). There is one physical contact per term in each trajectory, and no time reversal. Higher-order interference artifacts do not bias the stated normalized estimator in the involutive model.

For arbitrary bounded \(X_j,Y\) of norm at most one, define
\[
 D_{g,X}(O)=\tfrac12[e^{igX}Oe^{-igX}-e^{-igX}Oe^{igX}].
\]
The same experiment returns \(\langle D_{g_1,X_1}\cdots D_{g_k,X_k}(\sin hY)\rangle\) exactly. As an operator on observables, \(D_{g,X}/g\) has induced operator norm at most 2; its distance to \(i[X,\cdot]\) is at most \(4g^2/3\) by the central-difference remainder and \(\|\operatorname{ad}_X^3\|\le8\). Also \(\|\sin(hY)/h-Y\|\le h^2/6\). Hence dividing by \(h\prod_j g_j\) estimates the stated \(i^k\)-weighted response with absolute bias at most
\[
 \frac{2^k h^2}{6}+\frac{4\,2^{k-1}}{3}\sum_j g_j^2 .
\]
The scaled single-shot variance is at most \(1/(h^2\prod_j g_j^2)\). These bounds expose the familiar bias-versus-averaging tradeoff; pulse area, sample damage, coherence time and bandwidth can dominate in particular implementations. Delays, wavevectors and phase matching also matter in an optical material. Phase-stable pump–probe 2D spectroscopy has experimentally distinguished third- and fifth-order signals. An arbitrary-order weak-measurement proposal characterizes quantum-bath correlations including commutator and anticommutator orderings. [Experimental multidimensional spectra](https://doi.org/10.1063/5.0097019) · [Wang, Chen and Liu](https://doi.org/10.1103/PhysRevLett.123.050603)

## Complex cross spectra and a blind imaging counterexample

A real retarded signal in the time domain gives real and imaginary spectral quadratures through sine and cosine transforms of its measured delays. A cross-noise or optical cross spectrum is a different observable. The symmetric noise spectrum and retarded commutator are generally independent outside equilibrium, and equilibrium fluctuation–dissipation relations have their own assumptions. Ordered sensing of complex spatial cross spectra has explicit proposals and experiments. With known modulation timings, two separated qubits using distinct filter functions can select an imaginary cross-spectrum component. Spin-locking experiments on two superconducting qubits reconstructed quantum-noise auto- and cross-spectra in a shared engineered noise environment. [Two-qubit filter functions](https://doi.org/10.1103/PhysRevA.94.012109) · [Gaussian auto- and cross-spectra](https://doi.org/10.1103/PhysRevA.95.022121) · [Superconducting-qubit experiment](https://doi.org/10.1103/PRXQuantum.1.010305) · [Quantum noise polyspectrum orderings](https://doi.org/10.1103/PhysRevResearch.2.033196)

For a concrete optical case, consider two unknown deterministic linear time-invariant delay channels with transfer functions
\[
  H_A(\omega)=e^{-i\omega(\tau_0+\delta)},\qquad
  H_B(\omega)=e^{-i\omega(\tau_0-\delta)},\qquad |\delta|<\tau_0 .
\]
Their full unwrapped pulse delays are positive. On the spectral target the gates commute and their product is \(e^{-2i\omega\tau_0}\) for every \(\delta\). Thus the **complete raw switched channel on target and control is exactly independent of \(\delta\)**, even for entangled inputs and unlimited repetitions of this raw switch. Yet the desired cross spectrum is \(H_A^*H_B S_{\rm in}=e^{2i\omega\delta} S_{\rm in}\). A conventional two-arm spectral interferometer that sends the same calibrated pulse through each arm separately measures this phase, or independent time-of-arrival measurements on a calibrated broadband pulse recover the signed delay. This excludes an unrestricted imaging advantage for the cascade order of stationary complex filters. At low photon flux the fair comparator includes joint, phase-sensitive direct detection rather than only local heterodyne or intensity methods. [Tsang, weak thermal light interferometry](https://doi.org/10.1103/PhysRevLett.107.270402)

A Choi-style computational front end would have to supply the response as a coherent oracle for superposed filter labels. A binary estimate of the commutator mean gives samples; the specimen and detector records generally retain the filter label, precluding the assumption of a clean unitary phase response. A repeatable harmonic bath with a central Weyl commutator is a genuine special case for which the order phase factors; existing continuous-variable metrology covers that mechanism, and the fixed-order comparator should receive the same coherent drives, stored field and repeat interrogations. None of the chronological constructions above assumes direct access to an otherwise inaccessible black-box control. Their strongest comparison applies when the actual apparatus supplies the stipulated signed pulses and phase reference. [Allen et al., computational sensing](https://arxiv.org/abs/2501.07625) · [Weyl-displacement switch metrology](https://doi.org/10.1103/PhysRevLett.124.190503)

The adjacent NumPy verifier explicitly evolves random states through signed pulses in dimensions 2, 4 and 8, with 60 random instances and response orders one through three. The largest absolute discrepancy between the direct and nested-commutator results was \(1.11\times10^{-16}\); the two switch-to-ordinary likelihood identities agreed within \(9.72\times10^{-17}\).

