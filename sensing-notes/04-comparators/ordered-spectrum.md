# How well can an ordinary receiver recover a signed spectrum?

A strong baseline for switched waveform sensing can store ordinary outputs coherently and identify their common pattern at the end. In a finite example with **65,536 possible Walsh patterns**, a definite-order receiver identifies both the pattern and its sign with at least **99.8929%** success in one full sweep. At another operating point with 16 candidate patterns, a switched receiver needs at most **352 two-port packets**, while every ordinary receiver needs at least **7,292** for the same two-thirds success target. The distinction is whether the time needed to encounter the pattern, or the information per encounter, controls the experiment.

## A signed waveform in ordinary chronological order

At time $t$, a packet provides one visit each to two unknown $d$-dimensional gates. Their commutation phase is $i\epsilon_t$, with $\epsilon_t=\pm1$. The orientation of the pair refreshes for each packet. Its mean $\mathbb E\epsilon_t=\sigma a\chi_\nu(t)$ follows one of $M$ Walsh rows, orthogonal repeating sequences of $+1$ and $-1$. The unknowns are the row $\nu$ and sign $\sigma$. The magnitude $a$ and bin times are known. The random kicks are independent across packets. Both a failure to declare a row and an incorrect sign count as errors.

A circuit that always calls the first gate before the second uses a Bell pair to interfere two routings of its registers. Resetting the local receiver qubit on an unsuccessful projection gives one qubit for **every** packet. Its excited population is $q=\beta/d^2$ and its off-diagonal element is $c\,\mathbb E\epsilon_t$, where $c=\sqrt{\beta(1-\beta)}/d$ and $\beta$ is the weight of one routing arm. If each qubit were immediately counted, the common phase pattern would disappear. Keeping their coherences lets the receiver combine many small amplitudes.

Encode each stored qubit into the zero- and one-particle levels of a mode, then perform a passive Walsh transform on all $N$ modes. For $N$ a multiple of $M$, the matching output has mean field $\sigma\sqrt{N}\,ca$ and the other Walsh outputs have mean zero. Split the outputs between number-resolving detectors and phase-referenced homodyne detection. The count identifies the bright output and the homodyne result gives its sign. An optical joint receiver of this general type has been demonstrated for communication codewords. This sensing protocol additionally requires generating, retaining and converting the weak mixed outputs of the ordinary gate circuit. [Ordinary circuit and measurement](../supporting/ordered-spectrum/ordered-spectrum.tex) · [Cui et al., Nature Communications](https://www.nature.com/articles/s41467-025-59107-4)

## The one-sweep result

Take $d=16$, $M=N=65{,}536$, $a=\beta=1/2$. Send three quarters of each output to the count arm and require **three or more particles at exactly one port**. The exponentially many possible kick sequences are averaged exactly through the output’s finite number moments. The conservative bounds on the three ways to err are

| Event | Probability at most |
|---|---:|
| Any wrong port reaches threshold | 0.00020600 |
| The correct port misses threshold | 0.00052657 |
| The retained quadrature gives the wrong sign | 0.00033810 |

Using the unrounded terms gives **99.89293539%** success. This costs 65,536 fresh packets or **131,072 individual port calls**, including the failed Bell projections. The receiver needs phase-stable storage over an entire sweep, a coherent mode transform, resolved counts and a local oscillator. Its memory and optical losses would enter a laboratory comparison. [Exact finite-count derivation](../supporting/ordered-spectrum/finite-ordered-counts.md) · [Reproduce the rational-arithmetic bound](../supporting/ordered-spectrum/check_finite_counts.py)

## Where a switch saves encounters

If switch visibility is $v$, its per-packet outcome has mean $v\sigma a\chi_\nu(t)$. Distinct Walsh rows disagree in half the time bins. This lets maximum-likelihood decoding bound the worst-case probability of a mistaken signed row over $N$ observations by

$$
(2M-2)(1-v^2a^2)^{N/4}+(1-v^2a^2)^{N/2}.
$$

Under the fresh-frame model, an ordinary receiver faces an information bound even when given the true row and asked for its sign only. The following counts guarantee or require at least two-thirds worst-case success. The two columns are certified bounds and leave room for tighter constants. [Operating points](../supporting/ordered-spectrum/operating-regimes.md) · [All-ordinary sign bound](../supporting/phase-precision/walsh_waveform.tex)

| Target dimension $d$ | Candidate rows $M$ | Magnitude $a$ | Switch visibility $v$ | Packets sufficient for the switch | Packets necessary for any ordinary receiver |
|---:|---:|---:|---:|---:|---:|
| 64 | 64 | 1/8 | 0.9 | 1,920 | 7,289 |
| 128 | 16 | 1/4 | 0.9 | 352 | 7,292 |

At fixed confidence with one tone and $M$ polynomial in $d$, the ordinary specimen count in the natural, contiguous sampling schedule scales as $\Theta(M+d^2/a^2)$. Two candidate rows can agree throughout the first half-period, so elapsed time alone can determine the cost. Giving the receiver freely selectable times, a persistent gate frame, or direct measurements of the kick signs changes this comparison. Extending the information converse for very large alphabets from this qubit-producing circuit to all ordinary circuits remains open. [Proof and scope of the receiver bound](../supporting/ordered-spectrum/ordered-spectrum.tex)
