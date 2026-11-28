# What a detector gains by collecting a thermal idler

A two-port device either amplifies a signal by an intensity factor \(G\), or attenuates it by \(T=1/G\). Prepare the incident signal \(a\) in vacuum and let the second input \(b\), the idler, be in an independent thermal state of mean occupation \(\bar n\). At \(G=1.14,\ \bar n=1\), collecting both output modes raises the optimum one-packet decision probability from **55.47% to 73.56%**. Even the signs of two ordinary homodyne measurements give **67.63%**. These results assume equal prior odds, two specified phase-calibrated optical transformations and ideal detectors. They cost zero incident *signal* photons. The idler carries one photon on average, and the pump and readout references supply additional energy. [One-port gain and loss with inaccessible baths](../../03-models/rotational-superradiance.md) · [Receiver calculations](check_outgoing_idler_receivers.py)

## One packet, six receiver assumptions

In the chosen phases the amplifier outputs are \(a'=\sqrt G\,a+\sqrt{G-1}\,b^\dagger\) and \(b'=\sqrt G\,b+\sqrt{G-1}\,a^\dagger\). For loss take \(a'=\sqrt T\,a+\sqrt{1-T}\,b\) and \(b'=\sqrt T\,b-\sqrt{1-T}\,a\). The signal marginal is thermal in both cases, with mean \((G-1)(1+\bar n)\) under gain and \((1-T)\bar n\) under loss. Signal-only number counting already extracts all information available from that mode. Comparing the transformations of the joint ports additionally requires knowing the physical mode collected as \(b'\), and its phase. The same reduced signal channel admits different environmental realizations.

| Available record | One-packet success |
|---|---:|
| Signal alone, optimum count decision | 55.46875% |
| Both outgoing photon numbers, optimum decision from the counts | 57.25283% |
| Sign of a calibrated phase quadrature at each output | 67.62529% |
| Both outgoing modes, optimum joint quantum measurement | 73.55626% |
| Both outputs and a classical tag of the initial idler number | 75.34547% |
| Both outputs and a coherent reference purifying the initial idler | 77.57713% |

For the homodyne receiver, classify opposite quadrature signs as gain. The readouts have a centered bivariate normal distribution. Their phase-quadrature covariance is \(-\sqrt{G(G-1)}(\bar n+1)\) for gain and \(+\sqrt{T(1-T)}\bar n\) for loss, in units with vacuum variance \(1/2\). Let \(c_G,c_L\) be the corresponding normalized correlations. Integrating a centered normal over a quadrant gives success \(1/2+[\arcsin c_L-\arcsin c_G]/(2\pi)\). Here \(c_G=-0.67809,\ c_L=0.35439\). A switched receiver claiming an advantage with access to the same two modes and phase references must also compare against this ordinary readout. Microwave experiments have measured the signal–idler quadrature covariance and have sent both squeezed outputs through a second mixer. These are examples of physical access to an idler. A warm dissipative body would need its own identified and collectable partner mode. [Two-mode microwave quadrature measurements](https://doi.org/10.1103/PhysRevLett.107.113601) · [A second mixer acting on both outputs](https://doi.org/10.1103/PhysRevLett.109.183901)

## The finite decision calculation

Write \(y=\bar n/(1+\bar n)\), \(p_n=(1-y)y^n\). Starting in \(|0,n\rangle\), let \(|g_n\rangle\) and \(|l_n\rangle\) be the gain and loss outputs. Each family is orthonormal. Gain has support on \(|k,n+k\rangle\) and loss on \(|k,n-k\rangle\). Thus \(\langle g_n|l_m\rangle=C_{nm}\) vanishes except when \(m=n+2k,\ k\ge0\). There the only common number pattern gives

\[
C_{n,n+2k}=\frac{\sqrt{(n+2k)!/n!}}{k!}\,
T^{\,n+(k+1)/2}(1-T)^k.
\]

Counting both modes drops the coherence between number patterns. Its error is half the sum of the smaller of the two probabilities for each pattern. The optimum quantum measurement instead uses the positive and negative eigenspaces of \((\rho_G-\rho_L)/2\). To evaluate it, retain input occupations \(0,\ldots,M\), form the Gram matrix \(H=\left(\begin{smallmatrix}I&C\\C^\dagger&I\end{smallmatrix}\right)\) and put \(W=\operatorname{diag}(p_0,\ldots,p_M,-p_0,\ldots,-p_M)/2\). The nonzero eigenvalues of the truncated difference are those of \(H^{1/2}WH^{1/2}\), by polar decomposition of the matrix of output vectors. The success obtained from \((1+\|H^{1/2}WH^{1/2}\|_1)/2\) is within \(y^{M+1}/2\) of the full answer. The bound follows by summing the trace norms of the discarded input terms. It leaves the possible amplifier output photon numbers unbounded. At \(\bar n=1,\ M=39\) the thermal truncation error is below \(4.55\times10^{-13}\), separate from floating-point error in the eigensolver.

A number tag lets the receiver discriminate two pure states with overlap \(C_{nn}=T^{n+1/2}\) and average their optimal successes over \(p_n\). Giving it a coherent reference initially in \(\sum_n\sqrt{p_n}|n\rangle_b|n\rangle_R\) leaves two globally pure outputs with overlap \(s=\sum_n p_n C_{nn}=\sqrt T(1-y)/(1-yT)\). Their optimal success is \((1+\sqrt{1-s^2})/2\). The thermal density operator alone does not grant access to \(R\). If the idler itself starts in vacuum, the two outgoing fields are already pure and the optimum reduces to \((1+\sqrt{1-T})/2\). [Thermal inputs with matched signal marginals](matched-thermal-idler.md)

## An ordinary herald for a stable scalar phase gate

The receiver may choose one candidate transformation and undo it on the two accessible outputs. Undoing the correct device restores the first mode to vacuum for every initial idler number. A photon detected in that output therefore certifies the opposite hypothesis. The inverse loss transformation is a calibrated beamsplitter. The inverse gain transformation needs a calibrated, pumped two-mode squeezer. In both cases one also needs collection of both modes and a detector with an ideal zero-background null.

If the setting undoes loss, a gain specimen clicks with probability \(q_G=0.23140109\). If it undoes gain, a loss specimen clicks with probability \(q_L=0.27435102\). To compute either number, propagate the incident diagonal quadrature covariance through the actual device and the chosen inverse. If the resulting signal variances are \(v_X,v_P\), its vacuum probability is \(1/\sqrt{(v_X+1/2)(v_P+1/2)}\). This is the overlap of its centered Gaussian state with the vacuum.

Choose to undo loss with probability \(q_L/(q_G+q_L)\). Under either hypothesis the per-packet conclusive rate is then \(q_Gq_L/(q_G+q_L)=0.12552617\). The first click labels a stable bit \(h\) with zero ideal error after **7.96647 packets on average**. A held data qubit, including one entangled with a reference, is untouched throughout the measurement. Apply \(Z^h\) to it after the herald, and reuse the classical label on later qubits while the specimen stays fixed. This is a read-then-apply protocol for a single scalar bit. Resolving \(h(x)\) in this manner on a superposition of addresses can disclose the address class and destroy its coherence. A working addressed oracle requires a separate quantum-instrument construction. [Scalar and addressed phase gates](../../05-oracles/identical-kick-phase-gate.md)
