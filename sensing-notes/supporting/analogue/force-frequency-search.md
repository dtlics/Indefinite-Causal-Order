# Finding a tone with four forward force pulses

A chronological oscillator can locate one tone among **64 Fourier bins with at least 96.76% success in 24 sensing windows**, including a tone at either band edge. The probe follows a square in phase space and returns to its initial state. Off-resonant addresses retain a calculable phase. Grover search tolerates this particular pattern and takes \(O(\sqrt M)\) square sequences for \(M\) bins. This gives a fixed-order comparator for a switched frequency sensor with the same coherent mixer, force strength and memory.

## The phase left on the address

The tone occupies an unknown bin \(h\) on an angular-frequency grid with spacing \(2\pi/T\). A protected address \(j\) selects the mixer frequency coherently. During a rectangular window of duration \(T\), the oscillator has displacement velocity \(v_j(t)=w f e^{i\phi}e^{2\pi i(h-j)t/T}\), where \(w\) is a commanded unit complex number. The integrated strength is calibrated to \(x=|fT|^2=\pi/2\). The tone frequency and strength persist across the search. Its unknown phase must persist across each four-window sequence and may refresh between sequences. Loss, finite bin detuning and controls that leave an address record require additional error analysis. The bound counts sensing windows and assumes an available reflection about the uniform address state.

Writing \(D(z)=\exp(za^\dagger-z^*a)\), each window applies \(e^{i\vartheta_k}D(\int v_j)\), with \(k=h-j\). At \(k=0\) the displacement is \(wfT e^{i\phi}\) and \(\vartheta_0=0\). At every other integer \(k\) the displacement vanishes, while the phase is

\[
\vartheta_k=\int_0^T dt\int_0^t ds\,\operatorname{Im}[v_j(t)v_j(s)^*]=\frac{x}{2\pi k}.
\]

Use \(w=1,i,-1,-i\) in chronological order. The four resonant displacements close and their Weyl phase is \(2x=\pi\). The four off-resonant phases add. Thus the actual gate is \(U_h\otimes I_{\rm osc}\), even on an initially excited oscillator, with

\[
U_h|j\rangle=z_j|j\rangle,\qquad z_h=-1,\qquad z_j=\exp[i/(h-j)]\quad(j\ne h).
\]

One sequence takes \(4T\). A uniform reversal of the phase convention conjugates this gate and preserves the search probabilities. The rectangular-pulse phase is the usual driven-oscillator geometric phase. [Forced quantum oscillator](https://arxiv.org/abs/0803.2808)

## Search with the off-resonant phases

Start with \(|s\rangle=M^{-1/2}\sum_j|j\rangle\). Repeat \(G=(2|s\rangle\langle s|-I)U_h\) exactly \(r_M=\lfloor\pi/[4\arcsin(M^{-1/2})]\rfloor\) times, then measure the address. This schedule depends only on \(M\). The table comes from evolving every possible marked address.

| Bins \(M\) | Iterations | Sensing windows | Minimum success | Middle-bin success |
|---:|---:|---:|---:|---:|
| 16 | 3 | 12 | 89.626% | 92.754% |
| 64 | 6 | 24 | 96.760% | 98.534% |
| 256 | 12 | 48 | 98.911% | 99.663% |
| 1,024 | 25 | 100 | 99.535% | 99.854% |

Either band edge attains the minimum in each displayed row. Uniformly in \(h\), the success is \(1-O(\log^2 M/M)\). To see this, write \(z_j=e^{i\varphi_j}\) with \(\varphi_h=\pi\). The rank-one reflection gives the eigenphase equation and unnormalized eigenvectors

\[
-\cot(\lambda/2)+\sum_{j\ne h}\tan[(\lambda-\varphi_j)/2]=0,\qquad
v_j(\lambda)=\frac{1}{e^{i\lambda}+z_j}.
\]

Because \(|\varphi_j|\le1\), the spectator sum at zero has modulus \(O(\log M)\) and its derivative there is \(M/2+O(1)\). These bounds follow from the harmonic sum and \(\sum_{j\ne h}|\varphi_j|^2=O(1)\). The second derivative of that sum is \(O(M)\) on \(|\lambda|\le1/2\). Substitution at \(\lambda=\pm2/\sqrt M\) leaves a residual \(O(\log M)\), while the derivative of the full left side is at least \((M-1)/2\) between its poles. Monotonicity on either side of zero brackets a root at each \(\lambda_\pm=\pm2/\sqrt M+O(\log M/M)\).

For either root the unnormalized spectator entries differ from \(1/2\) by \(O(|\lambda_\pm|+|\varphi_j|)\), with total squared error \(O(1)\). The marked entry is \(\mp i\sqrt M/2+O(\log M)\). With \(|s_{\ne h}\rangle\) uniform on the other addresses, the two normalized eigenvectors therefore differ from \((|s_{\ne h}\rangle\mp i|h\rangle)/\sqrt2\) in norm by \(O(\log M/\sqrt M)\). After \(r_M=\pi\sqrt M/4+O(1)\) iterations their relative phase is \(\pi+O(\log M/\sqrt M)\). The final vector is within \(O(\log M/\sqrt M)\) of the marked ray, giving the squared-error bound. General spectral analyses of imperfect search transformations and other frequency-sensing protocols provide related comparisons. [Tulsi](https://doi.org/10.1103/PhysRevA.86.042331) · [Quantum computing enhanced sensing](https://arxiv.org/abs/2501.07625) · [Single-qubit discrete-frequency search](https://arxiv.org/abs/2611.15057)

## Producing a Boolean gate for arbitrary data

**With coherent force bypass.** Initialize an extra qubit in \(|0\rangle\). In each of \(K\) rounds rotate it by \(R_y(2\pi/K)\), then apply \(\operatorname{diag}(I,-U_h)\) to ancilla and address. The bypass must suppress the entire force, including its off-resonant phase. On the marked address the \(K\) rotations give \(-|0\rangle\) exactly. On each other address let \(w=-z_j\), \(g=2\cos(1/2)\) and \(t=\pi/K\). Then \(|1-w|\ge g\). The single-round matrix is

\[
V=\begin{pmatrix}\cos t&-\sin t\\w\sin t&w\cos t\end{pmatrix}.
\]

For \(K\ge8\), continuity of the two separated eigenvalue clusters places one eigenvalue \(\lambda\) within \(t\) of 1. Its eigenvector's second component has modulus at most \(2t/g\) because \(|\lambda-w\cos t|\ge g/2\). The characteristic equation \((\lambda-\cos t)(\lambda-w\cos t)=-w\sin^2t\) gives \(|\lambda-1|\le t^2(1/2+2/g)\). Resolving \(|0\rangle\) in the two eigenvectors yields

\[
\|V^K|0\rangle-|0\rangle\|\le \frac{\pi^2(1/2+2/g)+4\pi/g}{K}<\frac{24}{K}.
\]

This is an operator-norm bound on the data-and-ancilla isometry, uniform on superpositions and on input entangled with a reference. Discarding the ancilla gives the same upper bound on half-diamond error. The construction uses \(4K\) forward windows and returns a result on every trial. The direct search above avoids this per-gate accuracy cost.

**With a selectable conjugate sideband.** Follow the first square with four windows using the conjugate baseband \(f^*e^{-i\phi'}e^{-2\pi i(h-j)t/T}\) and orientations \(1,-1,1,-1\). This requires hardware access to the reflected complex envelope of the same classical tone. At resonance the second path retraces a line, with zero enclosed area and zero final displacement. Each off-resonant window has phase \(-\vartheta_k\). The eight windows yield the exact Boolean phase gate and restore the oscillator. Each four-window block needs its own internally stable tone phase. Their two phases may be independent. A constant commanded phase rotation of the original baseband preserves \(\vartheta_k\) and cannot implement this sign reversal.

[Numerical checks of square phases, all-bin success, eigenphases and the two gate constructions](check_force_frequency_search.py)
