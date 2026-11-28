# Finding a tone between Fourier bins

A chronological oscillator can find a persistent tone **within one quarter of a Fourier bin** in \(O(TM^{3/4})\) sensing time, using a source coherent for four windows at a time. A longer shaped sequence gives \(O(T\sqrt M\log^5 M)\) time with \(O(T\log^2 M)\) source coherence. Both constructions require a coherent frequency mixer with **selectable ordinary and conjugate sidebands**, vacuum reset and a protected address register. A simpler scan works with a single sideband and one-window coherence. These are achievable times under different control assumptions. No lower bound on ordinary sensing follows from the scan.

Let \(\nu=\omega T/(2\pi)\) denote frequency in bin units, measured from a known origin. There are \(M\) candidate integer centers, with half a bin of coverage past each end. The reported frequency may lie between centers. Rounding a quarter-bin estimate guarantees an integer within three quarters of a bin. A uniform probability above one half of rounding to the *exact* nearest bin at every non-midpoint frequency is impossible in finite time under continuous finite-energy dynamics. Frequencies on opposite sides can approach the same midpoint arbitrarily closely.

## Four-window coherence

Use a shifted grid of centers \(j+s\). Write \(d=\nu-j-s\), \(\operatorname{sinc} y=\sin(y)/y\), and \(x=|fT|^2=\pi/4\) for the calibrated effective force. Apply the four chronological force orientations \(1,i,-1,-i\), reset the oscillator to vacuum, apply the same square on the conjugate sideband, and reset again. On that second sideband the mixed field evolves as \(e^{-2\pi idt/T}\). Its optical phase may differ arbitrarily from the first block. Each sideband must preserve coherence for its own \(4T\), and the strength and frequency must persist throughout the search. [Rectangular pulse model and integer-bin search](force-frequency-search.md)

Up to an address-independent rotation in phase space, the endpoint of one square is

\[
u(d)=\sqrt x\,e^{i\pi d}\operatorname{sinc}(\pi d)\sum_{m=0}^{3}(i e^{2\pi id})^m .
\]

The two squares have opposite intra-window dynamical phases. Their combined deterministic address phase is exactly

\[
\Phi(d)=x\operatorname{sinc}^2(\pi d)\,[6\cos(2\pi d)-2\cos(6\pi d)].
\]

Indeed, the area from ordered pairs of windows in one square contains \(\sum_{m=1}^3(4-m)\sin[m(\pi/2+2\pi d)]\). Adding the expression at \(-d\) gives the bracket. Vacuum resets still attenuate address coherences. For a square with endpoints \(u_j\), its no-excitation Kraus operator, after removing the deterministic phase, is \(\mathrm{diag}(e^{-|u_j|^2/2})\). The remaining positive map has trace at most \(1-e^{-\max |u_j|^2}\). Triangle inequality on reference-entangled inputs bounds the half-diamond error by \(\max_j|u_j|^2\).

Suppose a trial grid places the tone at \(h+s+\delta\), where \(|\delta|\le1/8\). The square sum vanishes at integer detunings and has derivative of modulus at most \(12\pi\). Consequently \(\max_j|u_j|\le12\pi\sqrt x\,|\delta|\). The explicit phase gives \(|\Phi(\delta)-\pi|\le x(48+4/3)\pi^2\delta^2\) and \(|\Phi(k+\delta)|\le8x(8/7)^2\delta^2/k^2\) for nonzero integer \(k\). Combining both resets and the deterministic phase gives a conservative **per-step half-diamond error of at most \(2700\delta^2\)** relative to the Boolean mark.

Try \(K=\lceil100 M^{1/4}\rceil\) equally spaced grid shifts, centered in subintervals of \([-1/2,1/2]\). One shift has \(|\delta|\le1/(2K)\). Use \(r=\lfloor\pi/[4\arcsin(1/\sqrt M)]\rfloor\) Grover steps for each shift. On the favorable grid, telescoping the channel error gives at most \(r\,2700/(4K^2)<0.054\) loss of success probability, uniformly in \(h\). The ideal success is at least \(1-1/M\). Each trial costs \(8rT\), with two resets per step.

A claimed position can be checked by sending fresh vacuum through the ordinary mixer at that frequency. Each shot gives a Poisson count of mean \(x\operatorname{sinc}^2(\pi d)\). For \(|d|\le1/8\) it exceeds \(0.94x\). For \(|d|\ge1/4\) it is at most \(8x/\pi^2<0.82x\). An acceptance threshold of \(0.88x\) on the sample mean, with \(O(\log(K/\varepsilon))\) shots, bounds the chance of accepting any distant candidate by \(\varepsilon\) over all trials. A constant number of repetitions suffices for constant overall error. The protected memory is needed for one Grover trial at a time.

For \(M=64\), the following values come from the full address density matrix, including both vacuum resets. Each row uses six double squares at the stated residual offset and minimizes over all 64 possible marked locations. It describes one trial grid.

| Residual offset in bins | Minimum success after \(48T\) |
|---:|---:|
| 0 | 99.659% |
| 0.010 | 95.829% |
| 0.020 | 85.068% |
| 0.030 | 70.557% |

## A longer coherent pulse sequence

The residual displacement and the marked phase error can both be reduced to high order while keeping the peak force bounded. Take an integer \(p\ge2\). Replace each square by \(p\) consecutive squares. Multiply all four orientations of square \(m\) by the real coefficient

\[
b_m=\frac{(-1)^m{p-1\choose m}}{\sqrt{{2p-2\choose p-1}}},\qquad m=0,\ldots,p-1 .
\]

These coefficients satisfy \(\sum b_m^2=1\) and \(|b_m|\le1\). The endpoint becomes \(u(d)(1-e^{8\pi id})^{p-1}/\sqrt{{2p-2\choose p-1}}\). Reset only after the whole \(4p\)-window block. Pair this block with its conjugate-sideband counterpart. For \(w_{4m+a}=b_m i^a\), \(a=0,1,2,3\), the paired phase divided by \(x\) is

\[
H_p(d)=2\operatorname{sinc}^2(\pi d)
\sum_{r>s}\operatorname{Im}(w_rw_s^*)\cos[2\pi(r-s)d].
\]

It is even, entire, and \(H_p(0)=4\) because each square closes at resonance. Reversing the square winding changes its sign. The sum of absolute coefficients is at most \((4\sum_m |b_m|)^2\le16p\). On the complex disk of radius \(R=1/(10\pi p)\), the cosine and sinc factors therefore give \(\sup|H_p|\le16ep\).

Use window durations \(lT\) for \(l=1,\ldots,p\). For scale \(l\) set the integrated strength to \(x_l=\pi|c_l|/4\) and choose the winding sign \(\mathrm{sgn}(c_l)\), where

\[
c_l=(-1)^{l-1}\frac{2(p!)^2}{(p-l)!(p+l)!}.
\]

Every \(x_l\le\pi/2\). This fits a force of peak magnitude \(\sqrt{\pi/2}/T\) with selectable attenuation. These are interpolation weights for evaluating a polynomial at zero from nodes \(1^2,\ldots,p^2\). Hence \(\sum c_l=1\) and \(\sum_l c_l l^{2m}=0\) for \(1\le m<p\). If \(|\delta|\le1/(20\pi p^2)\), then \(l|\delta|\le R/2\). Expand the combined phase \((\pi/4)\sum_l c_l H_p(l\delta)\) around zero. The surviving constant is \(\pi\). Cauchy's estimate bounds the remaining terms by \(O(p^2 4^{-p})\).

For every nonzero integer \(k\), \(|\operatorname{sinc}[\pi l(k+\delta)]|\le|\delta|/(|k|-|\delta|)\). The combined unmarked phases thus obey \(|\varphi_k|\le C p^2\delta^2/k^2\) for an absolute constant \(C\). For every address, the endpoint of each block has modulus at most \(4\sqrt{x_l}\,(2/(5p))^{p-1}\), by the binomial factor. Summing the vacuum-reset errors over the \(2p\) blocks gives \(O(p(2/(5p))^{2p-2})\). This controls the complete register channel, including input entangled with a reference.

Choose \(p=\max(p_0,\lceil\log_2 M\rceil)\), where a fixed sufficiently large \(p_0\) covers small sizes. There are \(O(p^2)\) trial shifts. On the favorable one the marked-phase and reset errors together are \(o(M^{-1/2})\). The unmarked phases are uniformly small and their absolute sum is bounded. The two-eigenphase argument for the forward search therefore applies, with the same iteration count and success tending to one. One logical call occupies \(8pT\sum_{l=1}^{p}l=4p^2(p+1)T\). Each source phase must persist for at most \(4p^2T\). Trying the shifts with the verification test above costs \(O(T\sqrt M\log^5 M)\) exposure, with \(O(T\sqrt M\log^3 M)\) register coherence per trial. Fixed-duration resets and address gates can be counted separately. Their overhead preserves these asymptotic bounds if each takes \(O(T)\). The growing source coherence and pulse precision are additional demands of this version.

## Single-sideband scan

Scan each of the \(M\) integer centers and one guard center beyond each edge twice. Use a fresh vacuum probe each time and \(x=\pi/2\). Draw one photon uniformly from the pooled counts if any photon was detected and return its frequency label. Clip an outside guard label to the physical band. The Poisson means are \(2x\,s_j\) with \(s_j=\operatorname{sinc}^2[\pi(\nu-j)]\). Parseval's identity gives \(\sum_{j\in\mathbb Z}s_j=1\). The two integer neighbors bracketing \(\nu\) together carry at least \(8/\pi^2\). To see where the minimum occurs, write \(v=\nu-\lfloor\nu\rfloor-1/2\). Each more distant symmetric pair contributes a constant times \(\cos^2(\pi v)(a^2+v^2)/(a^2-v^2)^2\), \(a\ge3/2\). Its logarithmic derivative is negative for \(0<v<1/2\), using \(\tan(\pi v)\ge\pi v\). Thus the distant mass peaks at the midpoint.

If the scanned set contains total mass \(S\le1\), the probability of choosing a bracketing label is at least \((1-e^{-2xS})(8/\pi^2)/S\). Since \((1-e^{-2xS})/S\) decreases with \(S\), **success within one bin is at least \((1-e^{-\pi})8/\pi^2=77.55\%\)** in \(2(M+2)T\), uniformly between bins. This scan uses one-window source coherence and direct photon counting. To compare at quarter-bin precision, verify and refine locally by measuring the known sinc profile at a fixed mesh of nearby centers. With fixed precision and fixed allowed failure probability this adds a constant number of windows. At small \(M\) the explicit scan can be cheaper than the conservative shifted-grid schedules.

Quantum search sensing and qubit frequency-search protocols establish broader benchmarks with different signal Hamiltonians. The comparison here concerns a forced oscillator and the stated mixer controls. [Quantum computing enhanced sensing](https://arxiv.org/abs/2501.07625) · [Discrete-frequency search with a single qubit](https://arxiv.org/abs/2611.15057) · [Physical channel and interpolation checks](check_off_grid_force_search.py)
