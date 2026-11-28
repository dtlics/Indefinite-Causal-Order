# Detecting changes in noise from one unrepeated record

**Three noisy switch measurements distinguish a fluctuating sign with memory from independent signs.** At 64 modes and 90% visibility, the switched test succeeds with at least 70.36% probability under either hypothesis. An ordinary receiver processing the same three samples achieves at most 63.42% average success for equal priors. A distinct six-sample experiment finds a third-order correlation even when all one- and two-time statistics agree. These are tests of specified noise models from one chronological record. [Telegraph-noise calculation](../supporting/broadband/broadband.tex) · [Third-order calculation](../supporting/broadband/higher_order.tex)

## What each sample measures

At time $t$ a signal sets the mean $x_t\in[-1,1]$ of a hidden sign. Two gates share a fresh private basis and a common sign, which determines whether their two possible orders differ by $+i$ or $-i$. In a switch the sign becomes measurable on a control qubit. Visibility $v$ gives a bit $Y_t\in\{-1,+1\}$ with

$$
\mathbb E[Y_t\mid x_t]=v x_t.
$$

Each clock sample allows one encounter with each gate, in either order, before the next sample. Only the physical signal evolves continuously between samples. The independent hidden bases and any conditional sign draws refresh each time. Fixed-order receivers may keep arbitrary quantum memory, process it between encounters and select their next order using their measurement record. The switch in these examples can measure and discard its control after every sample. [Signal interface and ordinary comparison](../supporting/broadband/broadband.tex)

## Three finite comparisons

| Task and resource | Switched result | Ordinary bound for equal priors |
| --- | --- | --- |
| Telegraph memory, $d=64$, three samples | Conditional success 75.00% on independent signs and 70.36% on the correlated source | Below 63.42% |
| Third-order correlation, $d=64$, six samples in two aligned triples | Conditional success 75.00% on independent signs and 74.736% on the correlated source | Below 55.866% |
| Feature of unknown frequency, $d=8192$, 16,000 samples | At least 72.596% success under either hypothesis, uniformly over the specified band | At most 55.267%, even with the frequency announced |

**Telegraph noise.** Write the hidden sign as $S_t=S_{t-1}J_t$ with independent sign increments of mean $\rho$. Independent fair signs have $\rho=0$. The alternative takes $\rho=0.8$. At $v=0.9$, classify the source as correlated if the three observed signs all agree. The lag-$h$ correlation is $v^2\rho^h$. The alternative success is $[1+v^2(2\rho+\rho^2)]/4$. In an underlying continuous telegraph process with sample separation $\Delta t$, this value of $\rho$ corresponds to a flip rate $-\log(\rho)/(2\Delta t)$. [Model and decision rule](../supporting/broadband/broadband.tex)

**A source with the same power spectrum.** In each independent block of $r$ chips, draw signs from $\Pr_\beta(s_1,\ldots,s_r)=2^{-r}(1+\beta\prod_i s_i)$. Every proper subset is uniform. For $r=3$ the alternative $\beta=1$ and the null $\beta=0$ therefore match in every mean and pairwise correlation. The measured triple product has mean $\beta v^3$. Given a known block start, two independent positive triple products trigger the detection in the table. At $v=0.9$ the signal success is $[(1+0.9^3)/2]^2$. For any fixed correlation order $r$ and fixed nonzero $\beta,v$, the proved ordinary sample requirement grows at least as $d^r$, whereas the switched requirement is independent of $d$. Increasing $r$ changes the signal family and suppresses the measured moment by $v^r$. Establishing this separation in a source would require a check that lower-order statistics agree. [Higher-order model and bound](../supporting/broadband/higher_order.tex)

**A broadened feature between Fourier bins.** Let $x_t=aS_t\cos(\omega t+\phi)$ with the same telegraph process. The feature center $\omega$ and initial phase $\phi$ may be unknown. Averaging over a uniform initial phase gives two shifted Lorentzian-like peaks in the sampled spectrum. The positive-lag output covariance is

$$
C_h=\frac{v^2a^2}{2}\rho^h\cos(h\omega).
$$

In the table, $v=0.8$, $a=0.5$, $\rho=0.9$ and $\pi/6\le\omega\le\pi/3$. Average 8,000 disjoint adjacent products and test at 0.018. The guarantee holds for every initial phase. The decision detects a feature in the specified band. Estimating its line center and width requires additional precision. Within this spectral model, lags one through five identify the center and width away from degeneracies. The errors grow when amplitude, coherence, or distance from the band edges becomes small. [Finite-band calculation and identifiability](../supporting/broadband/broadband.tex) · [Reproduce the numerical comparisons](../supporting/broadband/check_broadband.py)

## Why a fixed-order memory cannot reconstruct the record cheaply

For a given ordinary strategy, let $K_+$ and $K_-$ propagate its complete quantum memory across one pair conditional on its sign. Its sign-sensitive part $\Delta=(K_+-K_-)/2$ satisfies the trace-norm bound $\|\Delta(H)\|_1\le q_d\|H\|_1$, where $q_d=O(1/d)$. If the signal has zero mean, a single such factor averages away. Two factors are needed to distinguish a temporal covariance. For an isolated $r$-point moment every lower-order term cancels, and the surviving contribution contains $r$ such factors. This argument acts on the receiver's full memory, so a collective final measurement is included. [Chronological memory bound](../supporting/broadband/broadband.tex) · [Extension to higher moments](../supporting/broadband/higher_order.tex)

## Physical scope

At cadence $\Delta t$, $T$ samples require $T\Delta t$ elapsed acquisition time and $2T$ port encounters. In the off-grid example the field coherence time is only $9.49\Delta t$. The analysis needs one fresh hidden basis per sample and a stable signal-dependent phase throughout the two paths of that sample. An ordinary Ramsey spin coupled directly to the sign at angle $\pi/2$ gives the same observation law. An ordinary spin coupled directly to a sufficiently weak analog field can also detect the modulated feature with the same amplitude scaling. The proved advantage therefore depends on a physical reason that the field is accessible through the two ports. Bandwidth, dwell time, fringe visibility, independent mode count and direct measurement channels all enter an experimental comparison. [Direct-spin comparator and physical precedents](../supporting/broadband/broadband.tex)
