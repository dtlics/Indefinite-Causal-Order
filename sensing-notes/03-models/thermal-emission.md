# Using thermal emission to measure correlated phase noise

Thermal radiation from a warm cell can probe a fluctuating phase in a second cell. In the model below, each cell emits photons into a common, initially unknown frequency band. A quantum switch lets the emission of either cell probe the other cell’s phase. With **100 fresh cell pairs**, a measurement of the switch control distinguishes equal from opposite phase kicks with **71.898%** average success for equally likely alternatives. Every definite-order receiver with the same incident photon budget has success at most **66.929%**. These are theoretical probabilities for specified reservoirs and timing. [Derivation](../supporting/thermal-emission/thermal-emission.md) · [Numerical check](../supporting/thermal-emission/check_thermal.py)

## The signal and the readout

One specimen presents two indivisible cells, each available for one visit. Both act in the same band, chosen uniformly from $d$ orthogonal modes and independently redrawn for each specimen. In the active band each cell applies a phase $\delta X$ or $\delta Y$ and then mixes the field with its own thermal oscillator on a beamsplitter of power transmission $\eta$. The two oscillators are independent and have mean occupation $h$. The signs have fair marginals and correlation $\theta=\mathbb E[XY]$. Thus $\theta=+1$ gives equal kicks and $\theta=-1$ gives opposite kicks.

The early and late visits to a given cell couple to the same stored oscillator. The control interferes the two visit orders, and an $X$ measurement gives a single bit. For vacuum input, define $n=(1-\eta)h$, the mean photon number emitted by the first cell. After tracing over the baths the normalized control coherence is

$$
\nu(x,y)=\frac{1}{(1+n)^2-\sqrt{\eta}\,n(e^{i\delta y}+e^{-i\delta x})}.
$$

The meter reads $\operatorname{Re}\nu$. Let $s$ and $o$ be its means for equal and opposite signs, averaged over their two possible orientations. Its mean at intermediate $\theta$ is $v_\theta=[s+o+\theta(s-o)]/2$. The local Fisher information per attempted pair is $F_{\rm sw}=(s-o)^2/[4(1-v_\theta^2)]$. The accompanying derivation also gives the exact coherence for a nonzero external thermal occupation $b$ per band.

## What the ordinary receiver can do

The budget charges photons incident across **all** modes on both visits, including radiation from the first cell that reaches the second. For this input the mean dose is $D=2db+(1-\eta)(h-b)$. The ordinary receiver may use quantum memories, non-Gaussian states, adaptive actions and interleaved specimens. To upper-bound its information, one can even reveal the active band and second phase sign immediately after its first input enters. Its illumination of the first cell has already been chosen. At $\theta=0$, its Fisher information over $N$ specimens satisfies

$$
F_{\rm ord}^{(N)}(0)\le N\min\{1,4\kappa_\delta D/d\},
\qquad \kappa_\delta=\sup_{m\ge1}\frac{\sin^2(m\delta)}{m}.
$$

At $\eta=0.9$, $h=4$, $\delta=\pi/4$, $d=1024$, and $b=0.0001$, the dose is **0.60479 photon visits per pair**. The switch attains **0.003377** local Fisher information per pair, about **2.86 times** the ordinary upper bound of **0.001181**. The 100-specimen success probabilities above use the exact binomial decision rule for the switch and a separate endpoint bound for the ordinary receiver. The local information ratio and the success-probability difference describe different experiments. [Finite binary and precision calculations](../supporting/thermal-emission/thermal-emission.md)

## Conditions that decide the experimental outcome

- **Bath timing.** If the two visits couple to orthogonal early and late thermal wavepackets, the baths retain information about the order and the control loses all sensitivity to these phases. In a model with equal, real early–late overlap in both cells, the local precision advantage requires overlap above **0.8697** at the stated operating point.
- **Advance radiation.** An ungated warm cell can reveal the active band before the first phase interrogation. Its probability of emitting at least one detectable photon over $m$ independent vacuum-input packets is $1-(1+n)^{-m}$ for ideal detection. Such a location measurement changes the ordinary comparison.
- **Background and heat.** Raising the external occupation to $b=0.001$ raises the equal incident dose to 2.44790, enough that the bound no longer certifies an advantage. At thermal equilibrium the centered binary model loses the control signal entirely. Heating and resetting the reservoirs, cooling all accessible bands and operating the router are additional costs. Experiments on propagating 5 GHz lines have measured occupations down to 0.001. The proposed 0.0001 background remains a calibration target. [Scigliuzzo et al., Physical Review X](https://doi.org/10.1103/PhysRevX.10.041054)
