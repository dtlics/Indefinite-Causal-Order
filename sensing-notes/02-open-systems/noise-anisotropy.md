# Measuring the directional concentration of magnetic noise

Two uses of the **same noisy qubit channel** can reveal how strongly its fluctuations favor a common direction. At a 5% nonidentity probability and noise-tensor purity of $3/4$, a quantum switch gives **at least 29.67% more Fisher information per pair** than an ideal fixed-order receiver. The switch estimates the noise strength from its own data. The comparison gives the ordinary receiver the true strength. At this operating point the informative minus port clicks only once per 1,600 pairs on average, which makes control-readout errors especially important.

## What the experiment measures

Imagine a small source that produces short magnetic pulses with either sign equally likely. In its principal frame, one exposure applies the identity with probability $1-q$ and a Pauli kick along axis $i$ with probability $qw_i$, where $\sum_i w_i=1$. The directional tensor $M$ has eigenvalues $w_i$. The sensor measures

$$
t=1-\operatorname{Tr}M^2=1-\sum_i w_i^2.
$$

An exactly axial noise distribution has $t=0$, and equally weighted axes give $t=2/3$. For pulses of fixed magnitude, $M$ is the normalized field covariance. For variable magnitudes it weights each direction by $\sin^2(\gamma\tau |B|/2)$, where $\gamma$ is the gyromagnetic ratio and $\tau$ the pulse duration. In the weak-pulse limit this recovers covariance weighting to leading order.

Both switch slots implement this same channel. **The source frame is shared, and the pulse draws are independent** within each pair. The unobserved common frame is redrawn uniformly over orientations before the next pair. Two coherently routable exposures, or two matched noise emulators, would supply this interface. A spin sampling a freely evolving field encounters its pulses in chronological order. For stable, accessible frames, ordinary relaxometry and calibrated multiaxis spectroscopy are relevant comparisons. [Nanoparticle relaxometry](https://doi.org/10.1021/acs.nanolett.5b00679) · [Multiaxis noise spectroscopy](https://doi.org/10.1103/PhysRevA.100.042334)

## Why the rare clicks give information

Send half a Bell pair through the balanced switch and retain the other half as a reference. A Bell measurement and the order-control readout distinguish three outcomes.

| Outcome | Probability | Physical origin in the Pauli-channel description |
|---|---:|---|
| Return to the original Bell state | $(1-q)^2+q^2(1-t)$ | Both calls act as the identity, or both kicks use the same axis |
| Changed Bell state, plus control | $2q(1-q)$ | Exactly one kick |
| Changed Bell state, minus control | $q^2t$ | Kicks about different principal axes anticommute, reversing the sign between the two orders |

On the weak branch $q<1/2$, the middle count determines $q$, and the minus-port fraction divided by $q^2$ estimates $t$. This resolves the ambiguity between $q$ and $1-q$ in the middle count. Fitting both parameters gives effective information

$$
F^{\rm sw}_{t\mid q}=\frac{q^2}{t+t^2q(2-3q)/(1-2q)^2}.
$$

## Certified finite comparisons

Each row gives information per pair at $(q,t)=(q_0,1/4)$. The final column is a conservative ratio that holds throughout $0<q\le q_0$, $0<t\le1/4$. The fixed-order upper bounds allow arbitrary ancillas and intermediate controls, and coherent memory across consecutively supplied independent pairs in a predetermined slot order. The switch values use the three-outcome measurement above. [Derivation and exact certificates](../supporting/aa-noise/sdp/identical-noise.md) · [Standard-library Python verifier](../supporting/aa-noise/sdp/verify_weak_noise.py)

| Upper noise strength $q_0$ | Fixed-order information ceiling, $q$ known | Achieved switch information, $q$ fitted | Guaranteed information ratio |
|---:|---:|---:|---:|
| 0.05 | $937219/125000000$ | $324/33325$ | ≥1.29671 |
| 0.10 | $1877597/62500000$ | $256/6825$ | ≥1.24857 |
| 0.20 | $60325501/500000000$ | $144/1075$ | ≥1.11025 |
| 0.25 | $94488001/500000000$ | $4/21$ | ≥1.00793 |

At $q=0.05$, $t=0.25$, an asymptotically efficient local estimate with standard deviation 0.05 corresponds to about **41,142 switch pairs**, including roughly 26 minus clicks. The ordinary information ceiling gives a lower bound of **53,350 pairs** under the same local precision criterion. Absolute information falls as $q^2$ at fixed $t$, even where the relative gain persists.

With a perfect Bell classifier, equal throughput and independently calibrated control flips of probability $(1-V)/2$, the switch beats the ideal ordinary ceiling at this point for visibility $V>0.996142$. At $V=0.997$ the certified ratio is still 1.05388. Plus-port single-kick events are much more abundant than minus-port double kicks, so even occasional misclassification changes the comparison.

## Which properties are identifiable?

The entire two-call experiment depends on the unordered directional weights only through $t$. For example, $(1/2,1/2,0)$ and $(2/3,1/6,1/6)$ give identical pair statistics for every receiver. Independent frame redraws *between the two calls* erase the directional correlation. With three calls in one frame, an ordinary receiver can also measure an antisymmetric three-kick event of probability $q^3\det M$. Together with $t$ and the unit trace, this determines all three unordered eigenvalues. The two-call comparison applies when the experiment supplies exactly two exposures before the frame changes.
