# Learning a waveform through a pair of hidden gates

**Four waveform coefficients can be estimated with 1,024 switched packets at 80% visibility.** Every fixed-order receiver needs at least 40,214 packets to guarantee the same accuracy in the stated 64-mode experiment. A second experiment learns all eight coefficients of a deterministic waveform in 64 coherent packets. The first result tolerates measurement after every packet. The second relies on quantum memory across the acquisition.

## Sampling a stochastic field

A packet supplies one encounter with each of two devices, $A_t$ and $B_t$. Their two orders differ by a phase $+i$ or $-i$. Both devices share the same hidden random basis for that packet. The basis is drawn independently for the next packet. The field sets the sign probability, and the same hidden sign must act on both interferometer paths. With an $M$-bin repeating waveform and $K$ known Walsh functions $\psi_j$, the model is

$$
\Pr(s_t=+1)=\frac{1+\mu_t}{2},\qquad
\mu_t=\sum_{j=1}^K\theta_j\psi_j(t),\qquad |\mu_t|\le r<1.
$$

A quadrature measurement of the order qubit produces $Y_t=\pm1$ with mean $v\mu_t$, where $v$ is calibrated fringe visibility. To estimate coefficient $j$, multiply each observation by its known Walsh sign and average over complete periods, then divide by $v$. The resulting variance is at most $1/(Nv^2)$ after $N$ packets. An example physical encoding gives $\mu_t=\sin(\gamma\tau B_t)$, with gyromagnetic ratio $\gamma$ and interaction duration $\tau$. Converting the estimate to field units requires calibration and an interval where this response is invertible. Direct access to the sign register would supply the same observations as the ideal switch. [Statistical model and transduction](../supporting/learning/stochastic-learning.tex)

Over $|\theta_j|\le a_0$ with $Ka_0\le r$, the worst-case expected sum of squared coefficient errors scales as

$$
R_{\rm sw}\asymp K\min\{a_0^2,1/(Nv^2)\},\qquad
R_{\rm ord}\asymp K\min\{a_0^2,d^2/N\}.
$$

Here $d$ is the dimension of the common hidden basis. The ordinary bound allows arbitrary quantum memory, adaptive classical order choice, processing between visits and interleaved contacts. The fixed-order upper rate is achievable by an ordinary receiver with effective visibility $1/d$. At fixed positive $v$, the ratio of sample budgets therefore grows as $d^2$ in the region where more data improves both estimates. The ordinary bound depends on the field being accessible through the specified two gates. [Risk proof and receiver assumptions](../supporting/learning/stochastic-learning.tex)

| Finite stochastic example | Value |
| --- | --- |
| Dimension and clock period | 64 modes and 256 bins |
| Unknowns | Four known Walsh components, each with magnitude at most 1/8 |
| Switch | 1,024 packets at $v=0.8$, RMS error at most 0.0390625 per coefficient |
| Adaptive fixed order | At least 40,214 packets for uniform mean summed squared error at most $4(0.04)^2$ |

The argument also covers sampled smooth pulse envelopes. Fitting the first $K$ Fourier terms of a Sobolev-smooth profile incurs a variance proportional to $K/N$ and a tail error proportional to $K^{-2s}$ for smoothness $s$. The hidden-gate comparison multiplies the required number of samples by order $d^2$ at fixed target accuracy and visibility in the resolved regime. Fewer measured bins can save specimens for a sparse waveform, while the distinguishing portion of a waveform can occur near the end of the period. [Smooth envelopes and time costs](../supporting/learning/stochastic-learning.tex) · [Reproduce the stochastic example](../supporting/learning/check_learning.py)

## Reading all the signed amplitudes of a deterministic waveform

In the second experiment the field sets a deterministic commutator phase in each slot,

$$
\phi_t=\frac{2\pi}{d}\sum_{a\in A}h_a\chi_a(t),\qquad
d=MQ,\qquad \chi_a(t)=(-1)^{a\cdot t}.
$$

There are $M$ slots per period, $K$ known Walsh labels in $A$, and $Q$ possible signed integer amplitudes per label. A private random basis refreshes every slot. A register in a superposition of candidate addresses controls how often each time-bin phase accumulates across successive full periods. Walsh orthogonality then gives a phase proportional to the dot product of the address and the unknown amplitude vector. An inverse Fourier transform of the address registers reads out all coefficients together.

For $M=K=8$, $Q=3$ and $d=24$, each amplitude is $-1$, $0$ or $+1$. All 6,561 waveforms were checked. The 64-packet protocol identifies the entire correct vector with probability at least **71.32%** for every waveform. At 80 packets the ideal guarantee exceeds **92.34%**. Independent order faults of probability 0.003 per packet leave a lower bound above 72% in the 80-packet protocol. A fixed-order receiver requires at least **879 packets** for two-thirds success even when told the two possible vectors in advance and they differ by one amplitude unit. Each packet uses two gate encounters. The switched protocol maintains eight three-level addresses and processes the slots chronologically. [Algorithm and ordinary bound](../supporting/learning/coherent/grid.tex) · [Finite enumeration and error checks](../supporting/learning/coherent/check_grid.py)

## An ordinary receiver for sparse spectra

Identifying occupied modes can be easier than estimating every signed coefficient. An ordinary circuit extracts a weak qubit from each packet and stores a full period. A collective Walsh measurement yields a mode with probability proportional to that mode's power plus a common background. At fixed minimum amplitude and confidence, this locates the support in $O(d^2+M)$ attempted packets when at least one mode is absent. The calculation charges failed projections. In a separate ideal counting example with $d=16$, one tone of magnitude 1/2 and a 65,536-bin period, one complete sweep suffices to recover the tone's position and sign with at least 99.8929% success. This latter receiver uses a phase-locked reference, quantum storage and a collective mode measurement. Hardware cost and the elapsed aperture matter when choosing between waveform experiments. [Ordinary construction](../supporting/learning/ordinary-power.tex) · [Finite counting example](../supporting/ordered-spectrum/finite-ordered-counts.md) · [Counting verifier](../supporting/ordered-spectrum/check_finite_counts.py)
