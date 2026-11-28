# An exact 23-packet threshold for the mechanical rotation fringe

**23 independent packets are necessary and sufficient for 95% success on either sign** when the receiver can prepare and measure the order qubits jointly. With independently prepared balanced qubits, the threshold is 24 for a joint measurement and 25 for separate \(Y\) measurements. The count concerns the extracted order-qubit channel at fixed impulse \(\chi=\pi/4\), unit transmission and interferometer visibility, with a fresh ground-state oscillator per packet. Retaining the mechanical targets, tuning each impulse or changing the local phase-reference memory changes the statistical experiment. [Mechanical rotation and chronological comparisons](../../03-models/dynamical-mechanical-susceptibility.md) · [Persistent local references](mechanical-phase-memory.md)

| Packets | Preparation and readout | Equal-prior error |
|---:|---|---:|
| 22 | Lower bound for every adaptive order-qubit strategy | \(\ge 5.17042\%\) |
| 23 | Balanced product, joint Helstrom measurement | \(5.18222\%\) |
| 24 | Balanced product, joint Helstrom measurement | \(4.86484\%\) |
| 23 | Entangled Gaussian-weighted input, joint measurement | \(4.99021\%\) |
| 23 | Coherent sum of three product inputs, joint measurement | \(4.99070\%\) |
| 25 | Balanced product, individual \(Y\) measurements and majority | \(4.71438\%\) |

Each packet uses both occupied contacts, and its output qubit retains its populations and gains an off-diagonal multiplier \(z_\pm=r e^{\pm i\chi}\), \(r=e^{-\chi}\). Arbitrary ancillary systems and adaptive control between extracted-channel uses are allowed. The construction uses one retained qubit per packet and a joint final measurement. An independent local-\(Y\) analyzer is a simpler experiment with a larger statistical margin.

## Why 22 packets cannot suffice

Represent either channel as a mixture of the same two phase unitaries, with coherence factors \(e^{\pm i\beta}\), where \(\cos\beta=r\cos\chi\). Under the two hypotheses the selector coin has mean \(\pm b\), with \(b=r\sin\chi/\sqrt{1-r^2\cos^2\chi}\). A simulator supplied with the independent coins implements every adaptive protocol exactly, using the selected unitary when requested. Revealing all \(n\) coins therefore gives an upper bound on its success. The optimal equal-prior coin test is majority with a fair tie. At \(n=22\) the resulting error is \(0.05170421486\). The \(Y\)-only line uses the same binomial calculation with bias \(r\sin\chi\), which lies below \(b\). Worst-case error is at least equal-prior error.

## Preparing and reading 23 controls

For a word \(x\) of Hamming weight \(w(x)\), prepare the symmetric state with amplitude \(f_{w(x)}/\sqrt H\), where \(H=\sum_w\binom nw f_w^2\). The Gaussian choice is \(f_w=\exp[0.45(w-n/2)^2/n]\). A second choice for \(n=23\) is

\[
 f_w=\tfrac{15}{2}+(3/2)^{w-11}+(3/2)^{12-w}.
\]

Each of its three terms factorizes over bits. Across any bipartition the Schmidt rank is at most three, so successive Schmidt decompositions give a deterministic sequential preparation with one three-level memory and fresh controls. The retained outputs still require their own joint readout. Both input families satisfy \(f_w=f_{n-w}\), and simultaneous bit flip exchanges the two output hypotheses. Symmetrizing the measurement and decision labels gives identical conditional errors.

For the trace-distance calculation, put \(C=\begin{pmatrix}1&r\\r&1\end{pmatrix}\) and let \(D_f\) multiply word \(x\) by \(f_{w(x)}\). Before the sign-dependent rotations, the output is \(D_f C^{\otimes n}D_f/H\). In the qubit Schur decomposition, sector \(\ell=0,\ldots,\lfloor n/2\rfloor\) has \(m_\ell=\binom n\ell-\binom n{\ell-1}\) identical blocks, with \(\binom n{-1}=0\). Each block acts as \((\det C)^\ell\,\mathrm{Sym}^{L}C\), \(L=n-2\ell\). Its weight-\(u\) vector has total Hamming weight \(\ell+u\). In the normalized Dicke basis the symmetric-power entries follow by counting the \(h\) ones common to two words of weights \(u,v\). [Permutation-sector description of tensor-power states](https://doi.org/10.1103/PhysRevA.64.052311)

\[
 T_{uv}=\sqrt{\frac{\binom Lu}{\binom Lv}}
 \sum_{h=\max(0,u+v-L)}^{\min(u,v)}
 \binom uh\binom{L-u}{v-h}r^{u+v-2h}.
\]

The rotation difference multiplies entry \(uv\) by \(2i\sin[(u-v)\chi]\), up to the choice of sign label. Including the multiplicity, write its block as

\[
 \Delta^\ell_{uv}
 =\frac{2i\,m_\ell(1-r^2)^\ell}{H}\,
 f_{\ell+u}f_{\ell+v}\,T_{uv}\sin[(u-v)\chi].
\]

Measure the positive and negative eigenspaces of the difference. Equal-prior error is \(1/2-\sum_\ell\|\Delta^\ell\|_1/4\). All blocks for 23 packets are at most \(24\times24\). The checker brackets each block's entries with rational bounds. A floating-point singular-value decomposition proposes a measurement, whose norm and expectation are then certified with integers. A separate rational rank-one reconstruction bounds the trace norm in the other direction. For the Gaussian input the resulting upper bound on error is \(0.0499021370\), and for the three-product input it is \(0.0499069782\). These ideal counts leave little room for unmodeled dephasing. [Reproduce all counts and certificates with Python and NumPy](check_optimal_rotation_packets.py) · [Weak-kick scaling with explicit loss and dephasing](weak-mechanical-kicks.md)
