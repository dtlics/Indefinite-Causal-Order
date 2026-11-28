# A shaped forward force gives an exact frequency mark

A frequency mixer with programmable amplitude and phase can turn an unknown single tone into a coherent phase gate on its frequency bin. For **64 candidate frequencies**, one explicit forward pulse lasts **\(17T\)**, where \(T\) is the inverse bin spacing. At the calibrated tone strength it flips the sign of the resonant address, gives every other address exactly zero phase, and returns the oscillator to its original state. A second construction corrects the four-window square trajectory using a real amplitude modulation and takes **\(32T\)** in total. Both examples obey the peak drive limit of a single rectangular window. They require the mixer to synthesize many calibrated Fourier components while keeping the address coherent. [Rectangular windows and their ordinary comparator](force-frequency-oracle.md) · [Exact finite coefficients and time-domain check](check_shaped_force_frequency_oracle.py)

## How the pulse cancels phases at the other addresses

Let \(h\) denote the unknown tone bin, \(j\) the selected mixer address, \(k=h-j\), \(g\) the force coupling rate, and \(x=(gT)^2\). The physical force is proportional to \(g e^{i(2\pi k t/T+\phi)}u(t)\). The programmed envelope \(u\) is dimensionless, with \(|u(t)|\le1\) at the reference peak. The same envelope multiplies every address. The rotating-wave oscillator model is lossless. Its exact propagator is a displacement times a scalar phase. The displacement integrates the complex force, and the scalar phase integrates the signed area swept by that displacement.

Over a block of length \(LT\), use the envelope
\[
 u(t)=\sum_{p} a_p e^{-2\pi i p t/T}.
\]
Choose detunings \(p\) so that \(L(k-p)\) is a nonzero integer at every protected \(k\). Each component completes an integer number of cycles, giving zero final displacement. The cross terms in the ordered phase integral vanish too. Integrating the earlier time produces a constant and an exponential at the earlier component's frequency. The constant integrates to zero, and the exponential pairs only with the same component by Fourier orthogonality. The remaining phase is exactly
\[
 \Phi(k)=\frac{x}{2\pi}\sum_p\frac{w_p}{k-p},\qquad w_p=L|a_p|^2.
\]
The phases of \(a_p\) can therefore be chosen to reduce the peak of \(u\) without changing \(\Phi(k)\). All phase weights are positive. Positive weights can cancel at a given \(k\) when the contributing detunings lie on opposite sides of that frequency.

**Correcting the square.** Four ordinary rectangular windows with orientations \(1,i,-1,-i\) close the oscillator. Their resonant phase is \(2x\), while the spectator phase is \(4x/(2\pi k)\) at \(k\ne0\). Let \(H\) be the largest protected absolute frequency offset, and set \(\eta=1/L\). Consider the rational function
\[
 R(z)= C\,\frac{\prod_{\ell=1}^H(z^2-\ell^2)}
 {z\prod_{\ell=1}^H[z^2-(\ell+\eta)^2]},\qquad
 C=4\prod_{\ell=1}^H(1+\eta/\ell)^2 .
\]
Its poles lie at \(0\) and \(p=\pm(\ell+\eta)\). The roots \(-H,\ldots,-1,1,\ldots,H\) strictly interlace those poles. In the partial-fraction expansion \(R(z)=\sum_p w_p/(z-p)\), every residue is positive. At each pole, the number of negative factors above it is the same in the numerator and the derivative of the denominator. The central residue is exactly four, and the sum of all residues is \(C\), as follows from the coefficient of \(1/z\) at infinity.

The square already supplies the \(4/k\) term at nonzero offsets. Append the \(LT\) pulse with the **other** residues, choosing \(|a_p|=\sqrt{w_p/L}\). Its phase cancels the square's at every nonzero integer \(|k|\le H\). The correction's phase vanishes at \(k=0\) because \(w_p=w_{-p}\). The coefficients can be chosen real and equal in each pair to make \(u(t)\) real. In this implementation the additional hardware control is signed amplitude modulation of the addressed mixer.

**One self-contained pulse.** If complex in-phase and quadrature modulation is available, shift the central pole from zero to \(-\eta\) and use
\[
 R_{\rm one}(z)=
 \pi\eta C\,\frac{\prod_{\ell=1}^H(z^2-\ell^2)}
 {(z+\eta)\prod_{\ell=1}^H[z^2-(\ell+\eta)^2]}.
\]
Interlacing still makes every residue positive. Now every pole is noninteger, so every displacement closes, including at the true frequency. The function vanishes at the same nonzero offsets and \(R_{\rm one}(0)=4\pi\). Driving all its residues during the single block gives the same exact resonant phase \(2x\) as the corrected square. In either construction the full unitary on address and oscillator is
\[
 \left[I+(e^{2ix}-1)|h\rangle\langle h|\right]\otimes I_{\rm osc}.
\]
This works for an unknown input on the address and any initial oscillator state. The unknown constant tone phase \(\phi\) cancels. The phase equals the Boolean sign flip when \(x=\pi/2\); an unknown tone amplitude remains an unknown gate angle.

## A finite design at the original peak force

For 64 bins numbered 0 through 63 it suffices to protect \(|k|\le63\). The witness below protects the slightly larger set through \(H=64\). For both pulses choose the sign of the coefficient at \(p\) as \((-1)^{b(\ell)}\), where \(\ell=\lfloor|Lp|/L\rfloor\) and \(b(\ell)\) counts adjacent pairs of ones in the binary expansion of \(\ell\). The magnitudes follow from the residues. Power below means \(\int |u(t)|^2dt/T\), the integrated squared coupling in units of one full rectangular window. The actual integrated squared force is \(g^2T\) times this number.

| Forward implementation | Mixer tones in shaped block | Total duration | Total integrated squared coupling | Certified peak \(\max |u|\) |
|---|---:|---:|---:|---:|
| Square followed by real correction, \(L=28\) | 128 | \(32T\) | 5.601873 | 1 for the square, below 0.9683 in the correction |
| Single complex pulse, \(L=17\) | 129 | \(17T\) | 1.284583 | Below 0.9379 |

The checker constructs rational residues exactly, with a common factor of \(\pi\) applied at the end for the single pulse. It verifies closure and every spectator cancellation with rational arithmetic. To certify the peak between sample times, it encloses each square root, expands the squared envelope in Fourier coefficients, and bounds its maximum by the sum of their absolute values. It also integrates a smaller example directly in time, using the accumulated displacement to evaluate the geometric phase. [Reproduce the designs](check_shaped_force_frequency_oracle.py)

The longest programmed detuning relative to the selected mixer address is \((H+1/L)/T\) in cycles per unit time. Turning the finite pulse on and off also requires a switching response. Its rectangular gate has spectral tails even though the in-window control is a finite Fourier sum. Finite rise time, source linewidth, grid mismatch and oscillator damping spoil exact closure or phase cancellation. The correction needs the tone coherent within its long block, and the square needs a common phase over its four windows. The absolute phase may reset between the closed square and its correction, provided the tone strength is the same. The single-pulse design needs coherence across its own \(17T\). Trapped-ion experiments have used phase modulation to close multiple motional trajectories. Constructing the specified frequency-address mixer and resolving these subtones are additional requirements for this model. [Milne et al., phase-modulated motional control](https://doi.org/10.1103/PhysRevApplied.13.024022)

## Why the pulse cannot be made arbitrarily short at fixed power

These designs minimize the integrated squared coupling for their respective durations when the required spectator phase is zero. The comparison allows any square-integrable envelope over \(LT\), with unlimited mixer bandwidth. Expand that envelope on the Fourier grid \(p=m/L\). Exact displacement closure requires its coefficients at the protected integers to vanish. The phase formula above extends by continuity from finite Fourier sums; the remaining weights are nonnegative and summable. A shorter waveform also fits this argument by padding it with zeros.

For the square correction, include the supplied weight four at \(p=0\). At every protected nonzero integer \(k\) the combined weights satisfy \(\sum_p w_p/(k-p)=0\). Define
\[
 Q(p)=\prod_{\ell=1}^H\frac{p^2-(\ell+\eta)^2}{p^2-\ell^2}.
\]
Every factor is nonnegative at the allowed Fourier lines. The intervals where a factor could be negative lie strictly between adjacent grid points. Expanding \(Q(p)=1+\sum_k b_k/(p-k)\) and using the cancellation constraints gives \(\sum_p w_pQ(p)=\sum_p w_p\). Positivity now requires \(\sum_p w_p\ge4Q(0)=C\). The real correction attains equality because all its added frequencies are zeros of \(Q\). The same certificate covers a common spectator phase because \(Q\) is even and \(\sum_k b_k=0\).

For the standalone pulse use \(Q_1(p)=(1+\eta/p)Q(p)\), again nonnegative at all allowed lines. Its residue at zero is \(\eta Q(0)\). With \(\sum_p w_p/(0-p)=4\pi\) and zero spectator phases, \(\sum_p w_pQ_1(p)=\sum_p w_p-4\pi\eta Q(0)\). Thus the exact least integrated squared coupling is \(4\pi Q(0)/L\), attained by the complex pulse. Allowing an arbitrary common spectator phase can lower this bound by at most a factor \(1+\eta/H\): multiply \(Q_1(p)\) by \((p+H)/(p+H+\eta)\), removing the leftmost shifted factor. The modified nonnegative rational function has zero sum of residues, so the common phase drops out, while its central residue becomes \(\eta Q(0)/(1+\eta/H)\). These bounds concern a common programmed envelope and a specified response over a continuous range of source strengths. An isolated calibrated value at which phases wrap through multiples of \(2\pi\) is a different interpolation problem.

Since \(\log Q(0)=2\log(H)/L+O(1/L)\), a fixed total squared coupling requires \(L\) of order at least \(\log H\) for the square correction and \(\log H/\log\log H\) for the standalone pulse. Both orders are attainable with bounded peak. For the square take \(L\) a sufficiently large multiple of \(\log H\). For the standalone pulse take \(L=d\log H/\log\log H\), rounded up, for any fixed \(d>2\). To see peak control, let \(E\) be the integrated shaped-block power in the table's units. Choose independent random coefficient signs, mirrored in the real case. Each fixed time has a Gaussian tail bound for the sign sum with variance proxy at most \(2E/L\) per quadrature. The derivative with respect to \(2\pi t/(LT)\) is bounded by \((LH+1)\sqrt{(2H+1)E/L}\). A polynomial-sized grid consequently controls the peak between samples. A union bound gives peak at most one for sufficiently large scale constants in the square case; in the standalone case \((E/L)\log(HL)\) tends to zero. The finite designs above use explicit signs and a direct certificate.

Repeating full monochromatic windows with different constant phases cannot perform this cancellation at unknown strength. At \(k\ne0\), every such window closes and contributes a phase proportional to its positive integrated squared coupling divided by \(k\). A parity reversal of the oscillator leaves that scalar intact. The shaped receiver introduces resolved frequencies between adjacent spectator bins and a longer coherent exposure. Those controls are the physical resource that allows an ordinary forward force to write a clean gate. The four-window receiver can already locate a calibrated tone using its imperfect phase profile, which is a different end result from delivering this reusable phase gate. [Finite location results](../supporting/analogue/force-frequency-search.md)
