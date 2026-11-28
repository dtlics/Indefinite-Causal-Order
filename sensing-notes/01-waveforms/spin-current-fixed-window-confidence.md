# How many fixed windows detect an alternating spin current?

A switch reaches **95% correct sign decisions in 72 pairs of windows** on a sinusoidally driven spin-one ring. Any chronological receiver with the same fixed windows needs **at least 75 pairs**, even with coherent memory and a final collective measurement. At 99% correct, the counts are **143 versus at least 151**. Each pair has the same mean number of jumps and supplies two forward contacts. These are equal-prior theoretical discrimination probabilities.

When the same physical axis persists for two pairs, an ordinary receiver measuring the four chronological contacts together reaches 95% in 32 blocks. The specified routed measurement of the route quadrature and total spin needs 36 such blocks. [Two-pair persistence comparison](../supporting/response/held-spin-axis.md)

| Target accuracy | Ideal switch reaches target by | Switch with 99% survival and 99% visibility reaches target by | Ideal chronological receiver needs at least |
|---:|---:|---:|---:|
| 90% | 44 pairs | 45 attempted pairs | 46 pairs |
| 95% | 72 pairs | 74 attempted pairs | 75 pairs |
| 99% | 143 pairs | 148 attempted pairs | 151 pairs |

## What is held fixed?

Each specimen has three Zeeman levels \(m=-1,0,+1\) on an isotropically distributed magnetic axis. The hidden axis is common to its two windows and independently redrawn for the next specimen. The sign \(h=\pm1\) persists throughout acquisition. On each bond of the cyclic level sequence, the forward and backward jump rates are \(s[1\pm h\cos(\Omega t)]/2\). Jumps leave distinguishable edge records in the reservoir. After each window the material applies a \(120^\circ\) spin rotation about its own axis. The receiver gets two opaque, fixed-duration channels per specimen. An implementation of coherent order must retain each named window's reservoir record across its two possible route times. [Spin and reservoir model](spin-axis-jump-current.md) · [Resolved jump channels](../02-open-systems/resolved-qutrit-edges.md)

Set \(s\tau=0.75\) for each window. Center the windows a half-period apart at opposite drive extrema. The mean signed jump count in the first window is \(h\lambda\beta\) and in the second is \(-h\lambda\beta\), where \(\lambda=s\tau\) and \(\beta=\sin(\Omega\tau/2)/(\Omega\tau/2)=0.999\). This selects a half-width of approximately \(4.439^\circ\) of drive phase, or a full window of 2.466% of a period. A sinusoid with period \(42\tau\) and relative amplitude \(0.999(\pi/42)/\sin(\pi/42)\approx0.999932\) gives the same two channels while keeping both instantaneous rates positive. An alternating square drive with one-way jumps on each plateau gives \(\beta=1\) and also passes the bounds.

The timing, rate amplitude and phase convention are calibrated. Each attempt samples a mean of 1.5 jumps and occupies two contacts, including attempts where the routed sensor returns an erasure. The quoted noisy case assumes independent, flagged pair loss and a route visibility that multiplies the imaginary quadrature. It assumes accurate preparation of a spin singlet and readout of total spin. The ordinary benchmark grants perfect detection. Exposing the magnetic axis, the jump record, or control of the window durations changes the comparison. A chronological receiver has already been shown to beat an equal-window switch in the lower-exposure example when it can shorten one window and use it as a clock reference. [Adjustable-duration comparison](spin-current-confidence.md)

## The readout that reduces acquisition time

Prepare the probe spin and a reference spin in their total-spin-zero singlet. Initialize the route in an equal superposition, use the two stored channels in opposite orders, and read the route's imaginary quadrature \(Y\) together with the final total spin \(j\) of probe and reference. A \(j=0\) outcome carries no sign information. For \(j=1\) and \(j=2\), retain both the sector and the sign of \(Y\). The two sectors have different reliabilities.

Let \(a=e^{-\lambda}\), \(p_c=(1+2e^{-3\lambda})/3\), and \(D=2e^{-5\lambda/2}\sin(\sqrt3\lambda\beta/2)\). The sector probabilities are
\[
s_0=(p_c-a^2)/3,\qquad s_1=1/3+a^2/6,\qquad s_2=1-s_0-s_1.
\]
Choosing the positive calibration of the route quadrature gives
\[
P_h(j,Y=\pm1)=\tfrac12\bigl(s_j\pm h\, jD/3\bigr),\qquad j=1,2.
\]
The receiver accumulates a log likelihood from the two signed sector counts. Observing just \(Y\) erases the distinction between their reliabilities. For example, at the one-way plateau the route-only majority requires 77 pairs for 95%, while the joint readout reaches it in 72. For the sinusoid, the verified ideal success probabilities exceed **90.2003%, 95.0834% and 99.0053%** at 44, 72 and 143 pairs. [Sector probabilities and finite-sample recursion](../supporting/response/spin-current-fixed-confidence/fixed_confidence_route.py)

## Why quantum memory is included in the ordinary bound

The mathematical comparison gives the ordinary receiver direct access to \(N\) qubits carrying the common sign,
\[
\sigma_h=\tfrac12(I+0.7Z+h\,0.171X).
\]
A single fixed causal quantum circuit can consume one such qubit and reproduce **the entire two-contact chronological experiment**, including both outputs on arbitrary inputs and the effect of operations between contacts. Consequently even the optimal collective discrimination of \(\sigma_+^{\otimes N}\) from \(\sigma_-^{\otimes N}\) upper-bounds every ordinary strategy. These qubits are a proof device and require no physical preparation. Each independent pair can have its own simulation memory, so the bound also covers compatible interleaving of multiple pairs. Choosing the second named window first exchanges the sign convention and can be simulated by a known \(Z\) on its program qubit. [Deterministic quantum networks](https://arxiv.org/abs/0904.4483)

Here is the certificate. In real Cartesian coordinates write the unnormalized two-contact Choi matrix as \(C_h=C_0+ihD_0\), with \(C_0\) real symmetric and \(D_0\) real antisymmetric. The physical levels remain eigenstates of the spin component along the hidden axis. A 50-direction quadrature integrates the degree-eight sphere moments exactly. Two fixed real symmetric matrices \(A,K\) from the integer fixture obey the two-contact causal trace equations with final normalization one and zero, respectively. Define \(a_p=17/20,\ b_p=3/20,\ y=171/1000\). The verifier proves positivity of the real block matrix
\[
\begin{pmatrix}
 A & K+D_0/y\\
 K-D_0/y & (C_0-a_p A)/b_p
\end{pmatrix}.
\]
A fixed phase conversion on the program basis multiplies the upper-right block by \(i\) and the lower-left one by \(-i\), preserving positivity and normalization. In this basis contraction with the real program state \(\sigma_h\) gives \(C_0+ihD_0\) exactly. Equivalently the displayed real block can take a phase-rotated program with imaginary off-diagonal entries. Positivity, together with the causal partial traces, certifies a physical ordinary processor. The integer check reserves \(5\times10^{-5}\) in its smallest eigenvalue before allowing for the physical scalar enclosures. [Processor and complete verifier](../supporting/response/check_spin_current_fixed_confidence.py) · [Integer fixture](../supporting/response/spin-current-fixed-confidence.npz) · [Sphere integration](../supporting/response/spin-current-fixed-confidence/fixed_confidence_channels.py)

For \(N=45,74,150\), the program qubits' optimal success probabilities are below **89.942%, 94.906%, and 98.985%**, respectively. The verifier uses the spin sectors of \(N\) qubits to bound the exact Helstrom trace norm. Numerical singular vectors only propose witnesses. Integer inequalities certify their bounds. The finite separation also extends to the asymptotic error exponent. The switched outcomes' classical Chernoff coefficient is below \(0.981244\) for the sinusoid, while the program states' quantum coefficient exceeds \(0.982732\). A smaller coefficient gives a faster exponential decrease of the error with the number of independent pairs. [Product-qubit Helstrom certificate](../supporting/response/spin-current-fixed-confidence/fixed_confidence_qubit.py) · [Quantum Chernoff bound](https://arxiv.org/abs/quant-ph/0610027)
