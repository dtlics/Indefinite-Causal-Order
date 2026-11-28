# Resolving nearby precession frequencies within a finite sampling window

A magnetic-noise axis precesses at one of two frequencies about 4% apart. Each specimen yields two held spin interactions, separated by at most \(D\). With **150 pairs**, a switched receiver selects the correct frequency **72.343%** of the time on the lower line and **72.554%** on the upper. It must guess on every trial. The best ideal chronological receiver has **at most 71.650% average success** with equal priors, and it needs at least **161 pairs** to match the switch's worst-case accuracy. Both possible lines move the director by a nonzero angle at the switch's chosen delay. A single ideal pair would give equal-prior frequency discrimination at the same accuracy for both types of receiver. [Single-pair result, split error budgets and underlying magnetic model](locating-director-lines.md)

## A finite binary test

Use a fixed forward interaction strength \(q=3/4\), a known precession cone with \(s=\sin^2\beta=1/16\), independently fair polarities at the two contacts, and independent unknown physical orientations across specimens. For the calculations below, imposing independent uniform rotations gives an upper bound on worst-case ordinary performance. Each held interaction is available once; the ordinary receiver has ideal readout, phase-stable vacuum bypass, arbitrary ancillas, inter-pair quantum memory and the option to choose its second sample time after the first measurement. The maximum delay applies to both receivers. A 1 ms limit, for example, would place the first pair of candidates at approximately 1.038 and 1.080 kHz. This numerical scaling specifies the window and frequencies without assuming a particular material can hold the samples for that time.

Choose \(\omega_0D=2\pi+0.24\) and \(\omega_1D=2\pi+0.50\). The switch takes the full allowed delay on every pair. With \(\eta=.98\) survival and \(V=.999\) path visibility, its per-pair probability of a changed-Bell, minus-order event is
\[
 p(\omega)=\eta(1-V)q(1-q)+\frac{\eta(1+V)q^2}{2}\,4sz(1-sz),\qquad
 z=\sin^2(\omega D/2).
\]
Report \(\omega_1\) when one or more events occur and \(\omega_0\) otherwise. The respective conditional successes are \((1-p(\omega_0))^N\) and \(1-(1-p(\omega_1))^N\). The second row illustrates a design emphasizing average accuracy.

| Candidates, in radians beyond \(2\pi\) at lag \(D\) | Pairs | Switch correct, lower line | Switch correct, upper line | Switch equal-prior average | Ideal ordered average ceiling |
|---|---:|---:|---:|---:|---:|
| .24 and .50 | 150 | 72.343% | 72.554% | 72.449% | 71.650% |
| .22 and .56 | 100 | 83.159% | 65.735% | 74.447% | 73.006% |

For the second row at least **115** ordered pairs are needed to match the average accuracy. The theorem counts completed specimen pairs and allows every classical sampling delay in \([0,D]\). [Rational trigonometric and risk bounds](check_director_frequency_precision.py)

## A uniform ordinary frequency-information bound

For a selectable lag \(\Delta\), put \(z=\sin^2(\omega\Delta/2)\), \(t=4sz(1-sz)\), \(T=4s(1-s)\), and \(d=q/[16(1-q)]\). The [ordinary bound on information about \(t\)](../02-open-systems/rotational-linewidth.md) is \(B(t)=q^2[9/(16t)+1/(1-t)+d]\), including coherent bypass at the specified fixed strength. The director waveform gives
\[
 \frac{(\partial_\omega t)^2}{4s\Delta^2t}
 =\frac{(1-2sz)^2(1-z)}{1-sz}\le1-z .
\]
This follows from \(0\le sz\le1/2\). Also \(t\le4sz\). Whenever \(4s[(1-T)^{-1}+d]\le9/16\), multiplication yields
\[
 (\partial_\omega t)^2 B(t)
 \le 4sq^2\Delta^2(1-z)\big[9/16+4sz((1-T)^{-1}+d)\big]
 \le \frac94\,q^2sD^2=:I_{\max}.
\]
The parameters above satisfy the condition. The causal derivative certificate has zero last-output trace, and its quadratic bound before the first output trace is proportional to the first active-triplet projector. Applying it blockwise to every classical lag input bounds the \(N\)-pair information by \(NI_{\max}\), even if the receiver measures its memory before choosing the second sampling time. Isolated exact returns follow by continuous extension of the Bures length bound. [Adaptive classical lag proof](locating-director-lines.md)

The Bures angle between the two terminal ordinary states is at most \(|\omega_1-\omega_0|\sqrt{NI_{\max}}/2\). Their trace distance is bounded by the sine of this angle when the upper bound is less than \(\pi/2\). With equal priors the best success is half of one plus the trace distance. This proves both ceilings in the table. The minimum of the two conditional successes is at most their average, giving the first row's worst-case sample bound as well.

**Coherent control of all forward pulse strengths.** The ordinary receiver may also program each half-angle in superposition over \([0,\arcsin\sqrt q]\). Its frequency-information ceiling becomes \(4s q^2 M D^2\), where \(M=7/12\) at \(q=.75\). This more capable ordinary receiver obtains at most **72.0187%** and **73.3944%** average success, respectively, in the table. It requires **at least 155 pairs** to match the first row's worst-case accuracy. At \(\eta=.90,V=.99\) and \(z=.1\) the local switch information exceeds this strengthened ceiling by **21.18%**.

Here is the extension of the derivative certificate. Write its fixed-strength quadratic cost as \(H=4QJ_t^+Q^\dagger=(k/t)RR^\dagger+\sum_{j=0}^2 c_jP_j\), with \(k=2q^2/3,\ R=P_1+U\), and \(c_j\ge0\) as in the rotational-linewidth derivation. Apply the [forward-strength program embedding](precessing-noise-director.md) \(D_1\otimes D_2\) to the two Choi spaces. In program mode \(j\) this multiplies the spin triplet by \(\lambda_j=\sin\vartheta_j/\sqrt q\) and the spin scalar by \(\mu_j=\cos\vartheta_j/\sqrt{1-q}\). The lifted gauge's quadratic cost is bounded by the same congruence applied to \(H\), by positivity of its Schur-complement block. On tracing the last output, off-diagonal second program modes vanish. The contrast part of \(Q\) has zero partial trace independently in each remaining mode and is weighted by \(\lambda_j^2\). Its antisymmetric gauge correction \(U-U^\dagger\) also has zero partial trace, now weighted by \(\lambda_j\mu_j\). Thus the lifted gauge retains the cancellation between pairs.

For the \(RR^\dagger\) term, the two spin eigenvalues in the partial trace are \((\lambda_j/2+\mu_j/4)^2\) and \((\lambda_j-\mu_j/4)^2\), both at most \(M\). Each positive \(c_jP_j\) term is in the double-triplet sector, so multiplying its traced second mode by \(\lambda_j^2\le1\) preserves its previous upper bound. The remaining first-triplet trace costs at most \(3/2\). Consequently \(B(t)\) above holds with \(M/t\) in place of \(9/(16t)\). The same waveform inequality yields the stated coherent-program ceiling since \(4s[(1-T)^{-1}+d]\le M\). This includes a coherent bypass and coherently entangled forward-strength programs. A native inverse interaction or noncommuting control inside the captured pulse requires a different model. [Exact lifted spin identities and finite bounds](check_director_frequency_precision.py)

The same result applies to **local estimation of a continuous frequency**. Set the operating point so that \(z=0.1\) on a known monotone fringe. Even at \(\eta=.90,V=.99\), its observed Bernoulli frequency information is \(0.0994129D^2\) versus the ideal ordinary ceiling \(0.0791016D^2\), a **25.67%** increase. This local comparison assumes a calibrated strength and cone opening. Identifying the correct fringe from a broad prior is a separate inference step. Direct NV spectroscopy has already demonstrated fast discrimination of nearby drive frequencies when phase-referenced driving is available. [Direct microwave spectroscopy experiment](https://www.nature.com/articles/s41534-021-00391-5)

## Estimating a frequency anywhere in one band

Let the continuous unknown \(x=\omega D-2\pi\) lie in \([0.50,0.80]\), keep \(\eta=.98,V=.999\), and use \(N=50{,}000\) fresh pairs. The estimator takes the observed dark fraction, clips it to the interval of possible probabilities, and inverts the monotone curve \(p(x)\). Its **worst-case squared error for \(x\) is below 0.00020200**. The minimax squared error of every ideal chronological protocol exceeds **0.00022759**. For \(D=1\) ms, the allowed band is about 47.75 Hz wide and the corresponding root-mean-square errors for ordinary frequency are at most **2.263 Hz** and at least **2.400 Hz**, respectively, for the switched and chronological receivers. These finite bounds allow bias in both estimators and use the same single-fringe prior information.

For the ordinary converse, the density \((2/W)\sin^2(\pi(x-.50)/W)\), \(W=.30\), vanishes at the band's endpoints and has prior information \(4\pi^2/W^2\). The Bayesian Cramér–Rao inequality bounds the worst-case risk below by \([N I_{\max}/D^2+4\pi^2/W^2]^{-1}\).

For the switched estimator, write \(z_-=\sin^2(.50/2),z_+=\sin^2(.80/2)\), \(p=a+4csz(1-sz)\) with the dark offset \(a\) and coefficient \(c\) above, and \(p_+=p(.80)\). On this increasing branch the Fisher information for \(x\) is at least
\[
 I_- = 4cs(1-2sz_+)^2(1-z_+)\frac{4cs z_-}{a+4cs z_-}.
\]
The inverse \(g=p^{-1}\) has \(|g''|\le M=2cs/[2cs\sin(.50)(1-2sz_+)]^3\), since the denominator bounds \(p'(x)^3\) below and \(|p''(x)|\le2cs\). Clipping never increases distance to the true probability. Taylor expansion of \(g\) and the exact fourth-moment formula for a binomial sample proportion therefore bound the worst-case root-mean-square error by
\[
 (NI_-)^{-1/2}+\frac M2\sqrt{3p_+^2/N^2+p_+/N^3}.
\]
Both sides of the finite comparison are evaluated with outward rounding. [Continuous-band estimator check](check_director_frequency_precision.py)

When the ordinary protocol can coherently choose the forward pulse strengths, substituting \(4sq^2M\) for \(I_{\max}/D^2\) still gives worst-case squared error above **0.00022025**, compared with the same switched upper bound of **0.00020200**.

## What a longer-lived ordinary specimen can do

If the laboratory only limits **total waiting time**, the particular switched schedules above lose their certified comparison. For the first row, take an ordinary delay equal to nine full periods of the slower line, about \(8.669D\). A known chronological dark effect reports a distinguishing event with probability \((9/16)q^2t\), which is zero for the lower line and exceeds 6.12% for the upper. In **17 pairs and \(147.38D\)** of total waiting, this receiver achieves **82.919%** average success. It may instead randomize its answer after no events so that both frequencies are identified correctly more than **74.537%** of the time. In formulas, if \(m\) is the no-event probability on the upper line, the equalized success is \(1/(1+m)\). This comparator already beats the displayed switch's 150-pair result on both metrics. A physical maximum on the time between captures, such as a per-specimen lifetime, is therefore central to the result. [Exact ordinary dark effect](../02-open-systems/rotational-linewidth.md)

There is also an equal-prior positive result with **unrestricted** ordinary delays for the distinct \(\omega,2\omega\) menu at a stronger fixed pulse area. Eight switched pairs exceed 95% accuracy there; eight ordinary pairs fall below it. [Multiplicative two-line affinity certificate](../supporting/spin-noise/two-tone-affinity.md)
