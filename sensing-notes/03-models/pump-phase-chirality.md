# Which side of cancellation are the two pair sources on?

Two phase-coherent pair converters can almost undo each other. Their residual intensity records the size of a phase displacement from cancellation equally for either sign. Sending the same signal and thermal partner through both orders writes the sign onto a control qubit. In the example below, seven switched packets distinguish a relative phase of $\pi+0.001$ from $\pi-0.001$ rad at 95% success. Every chronological receiver with the specified compulsory vacuum-signal and thermal-idler input needs at least 209 packets, even with both outputs and adaptive quantum memory. An ordinary interferometer with coherent access to the incoming idler can eliminate this separation. This is a resource-dependent theoretical prediction.

## Device and access

The signal $a$ arrives in vacuum. The idler $b$ arrives with thermal mean photon number $N$, independent of the laboratory and of other packets. Two named, equal-gain devices couple the **same two modes** by

$$
S_\phi(r)=\exp[r(e^{i\phi}a^\dagger b^\dagger-e^{-i\phi}ab)],\qquad G=\cosh^2 r,\quad s=G-1.
$$

Their phases are $\Phi$ and $\Phi+\delta$, where $\Phi$ is uniform and fresh for each packet. The unknown displacement $\delta=\pi\pm\epsilon$ has a stable sign. The two branches of one packet see the same phases and physical idler. A switch coherently sends both modes through both devices once, with indistinguishable pump and environmental records. A chronological reader may choose either first device classically, retain arbitrary quantum memory, intervene freely after the first visit and interrogate both final modes. Its first visit must use the supplied pair. A classical record of the initial idler number is allowed in the lower bound. A coherently routed or purified input, a phase meter on the pump before the first visit, and regeneration of the specimen on demand change the experiment.

These conditions model a hidden phase in two supplied conversion interactions. If the experimenter dials in both pump phases, the calibrated settings already give the answer. A specimen implementation needs a mechanism that imprints the phase on the conversion and a reason why an independent reference cannot read it more cheaply. Standard nonlinear interferometers and optical measurements of rotational superradiance supply precedents for pair production and partner readout. Those experiments do not establish this access model. [Hudelist et al., nonlinear interferometer](https://doi.org/10.1038/ncomms4049) · [Braidotti et al., optical Penrose amplification](https://doi.org/10.1103/PhysRevLett.128.013901) · [What the optical data record](../supporting/analogue/penrose-partner-data.md)

## What the order qubit measures

For one order the Bogoliubov coefficients are $u=G+s e^{i\delta}$ and $v=\sqrt{Gs}(e^{i\Phi}+e^{i(\Phi+\delta)})$. The opposite order has the same $v$ and conjugate $u$. Starting from $|0,n\rangle$, the amplitude for $|k,n+k\rangle$ is

$$
\sqrt{\binom{n+k}{k}}\,\frac{v^k}{(u^*)^{n+k+1}}.
$$

The order contrast retains the phase of the vacuum amplitude as well as the generated photons. Write $u_+=G-s\cos\epsilon+i s\sin\epsilon$, $\gamma=2\arg u_+$, and $D=|u_+|^2=1+4Gs\sin^2(\epsilon/2)$. Label the two hypotheses by the sign of this imaginary part. Counting $m$ photons in the outgoing idler leaves the control in an equatorial pure state of angle $\pm(m+1)\gamma$, up to a fixed choice of the control axes. This holds after averaging over the initial idler number, the generated pair number, and the common phase. The count distribution is the same for both hypotheses,

$$
P(m)=(1-p)p^m,\qquad 1-p=\frac{1}{(N+1)D}.
$$

A $Y$ measurement followed by reversing its sign when $\sin[(m+1)\gamma]<0$ achieves the single-packet trace distance $d_{\rm tag}$ below. Common-phase averaging removes coherences between different $k$, and the thermal mixture removes those between different initial $n$. Within each resulting block the signal and idler carry no further sign information beyond the control and $m$. Balanced control maximizes the branch coherence.

$$
\begin{split}
d_{\rm tag}&=(1-p)\sum_{m\ge0}p^m|\sin[(m+1)\gamma]|,\\
d_{\rm plain}&=\frac{(1-p)|\sin\gamma|}{(1-p)^2+4p\sin^2(\gamma/2)}.
\end{split}
$$

The second receiver measures only $Y$ on the control. Success for either sign is $(1+d)/2$. Let $\epsilon=\kappa/N$ and hold $G>1,\kappa>0$ fixed. The scaled idler number tends to a unit-mean exponential variable. With $a=2s\kappa$, the respective contrast limits are $[a/(1+a^2)]\coth[\pi/(2a)]$ and $a/(1+a^2)$. Thus even a receiver without a photon counter has constant packet cost. Locally, measuring the control at quadrature and recording $m$ supplies classical Fisher information $4s^2(N+1)(2N+1)$ at inversion.

## The chronological lower bound

Give the reader an extra measurement record. For each first visit disclose $n$ and, **after** that visit, the phase of the second pump. Its uniform distribution is independent of the hypothesis. Conditional on both disclosures the two possible first outputs are pure states $S_{\phi_2-\delta_h}|0,n\rangle$ or the corresponding pair for the other choice of first port. The absolute inner product is

$$
f_n=H^{-(n+1)/2},\qquad H=1+z,\qquad z=4Gs\sin^2\epsilon .
$$

Any two labeled pairs of rays with this overlap are related by a known unitary and irrelevant phases. A source of canonical first-output programs, together with the known second phase and $n$, therefore simulates either ordering, its controlled interstage operations, and arbitrary adaptive memory. Giving the simulator all the classical labels early only enlarges its power. Independent packets give independent programs. The genie argument exploits the compulsory first input, where the accessible memory has no entangled optical input to protect.

For $T$ packets, let $K$ be the sum of $T$ independent geometric numbers with mean $N$ each. The optimal discrimination probability even with this extra record is

$$
P^{\rm genie}_T=\tfrac12\{1+\mathbb{E}\sqrt{1-H^{-(T+K)}}\}.
$$

The checker bounds the expectation above and below by a convergent binomial series. At $N=1000$, 208 packets give at most 94.9869%. The simpler root fidelity $F=\mathbb{E}f_n=1/\{1+(N+1)(\sqrt{1+z}-1)\}$ gives $d_T\le\sqrt{1-F^{2T}}$. It also bounds the chronological local Fisher information by $4Gs(N+1)$ per compulsory vacuum-seeded packet.

An attainable chronological receiver inserts a known phase shift between the pumps so that one candidate exactly cancels. Under the other candidate the outgoing signal has thermal mean $\mu=(N+1)z$. A click uniquely identifies that alternative. Choose which sign to null uniformly once for the whole run and guess the nulled sign when no click occurs. The error under either hypothesis is $1/[2(1+\mu)^T]$. Consequently the optimal chronological packet complexity is $\Theta(N)$ for $\epsilon=\kappa/N$. The switch uses $O(1)$ packets in that regime.

## Finite costs

Here $G=2$, $\epsilon=1/N$. The switched columns give attainable odd-sample majority budgets for at least 95% success under each sign. The third switched column assumes independent 90% control visibility and 80% all-or-nothing final readout efficiency. Every erased packet counts and receives a fair random guess. This noise calculation assumes lossless transfer between the sources.

| Thermal mean $N$ | Switch with count | Control only | Switch with count, visibility and erasures | Chronological lower bound | Chronological nuller |
|---:|---:|---:|---:|---:|---:|
| 10 | 5 | 15 | 11 | 3 | 4 |
| 32 | 7 | 15 | 13 | 8 | 11 |
| 100 | 7 | 15 | 13 | 22 | 30 |
| 1,000 | 7 | 15 | 13 | 209 | 289 |

The low-occupation row matters. The ordinary nuller already beats the illustrated switched decision at $N=10$. At $N=1000$ the result gives at least a 29-fold reduction in ideal packet count, or 16-fold with the stated readout noise. Each packet activates both supplied devices once. The first squeezer generates $s(N+1)$ signal photons on average. The sum of mean input populations over the two visits is $2N+2s(N+1)$, with $s(N+1)$ of these in the signal. The bright idler and the pumps are real resources.

## An exact operation from a noisy specimen

Encode $\pi-\epsilon$ as $h=0$ and $\pi+\epsilon$ as $h=1$. First use pilot packets to learn the stable bit unambiguously. Conditional on $m$, equal-success unambiguous discrimination of the two order qubits succeeds with probability $1-|\cos[(m+1)\gamma]|$. An unsuccessful pilot costs one complete packet and leaves the user's data in storage. On success apply the known $Z^h$ to those data, including when entangled with an untouched system. The expected number of packets is the reciprocal of the mean success probability. At $N=1000$ this is **2.94361** in the ideal model.

Chronologically, every exact stopping scheme satisfies $\mathbb E T\ge 1/(1-F)$ under the uniform prior. Truncate the scheme after $t$ packets. Only the inconclusive outcome can have support under both hypotheses, so its prior-average probability is at least the root fidelity $F^t$ of the supplied programs. Sum over $t\ge0$. In the opposite direction, choose a fresh random candidate to null for each pilot, waiting for the first click. This uses $2(1+\mu)/\mu$ packets on average. At the same benchmark the chronological optimum lies between **250.75083 and 251.75033**. A noisy control with visibility below one makes the two conditional qubit states full rank and removes this exact unambiguous order-qubit readout. The finite-error decision above survives the specified noise. A sign that depends coherently on an address requires a different construction.

## What removes the advantage?

- **Coherent bypass.** Route a protected branch around the entire ordered pair, while the other branch undergoes the ordinary product. The overlap with the undisturbed thermal input is $1/[(N+1)u^*-N]$. Its imaginary part tends in magnitude to $s\kappa/[1+(s\kappa)^2]$. This ordinary interferometer recovers constant cost whenever bypassing both activations leaves indistinguishable records. Routing the incoming thermal idler to a vacuum storage mode conditionally also works while both devices remain active.
- **Redistributing the idler.** A conventional receiver may passively mix half the incoming thermal photons into the signal, record its initial parity nondestructively, set a known nulling phase and read out its final parity. At $N=1000$ it exceeds 96.5% in five packets at the same mean total illumination. Bounding only the mean first signal seed to one photon still gives a chronological lower bound of 52 packets with adaptive memory. [Seed limits, parity and storage constructions](../supporting/analogue/squeezer-seed-bound.md)
- **Quantum side information.** A retained number-correlated quantum purification of the incoming thermal state lets an ordinary final measurement read the number-dependent phase across different $n$. A classical number label, already allowed in the converse, has no such coherence. Distinct private idlers discarded after each stage instead produce phase-insensitive reduced amplifier channels. They cannot instantiate the shared-idler model.
- **Relative drift.** If the actual offset in each independent packet is Gaussian with mean $\pm\epsilon$ and standard deviation $\sigma$, even a reader told every realized offset succeeds with probability only $\Phi_{\rm normal}(\epsilon\sqrt{T}/\sigma)$. Fixed relative jitter therefore costs $\Omega((\sigma/\epsilon)^2)$ packets. Arbitrarily wandering *common* phase from one packet to the next is compatible with the single-packet switch.
- **Transfer loss.** At $N=1000$ and 0.1% interstage loss, 109 switched packets still reach 95% when the escaping modes are matched between routes. The same majority rule takes 267 when the escaped photons identify the route. [Physical loss modes and finite budgets](../supporting/analogue/squeezer-path-loss.md)

The experimentally decisive comparison is between coherent order control over two compulsory sample interactions and the cheapest available reference for that sample. A programmable laboratory pump or an accessible thermal input gives the ordinary receiver concrete ways to measure the same sign. The raw optical Penrose measurements already resolve a partner field; using those data as evidence of an order advantage would overstate what was measured. [Ordinary partner measurements](../supporting/analogue/outgoing-idler-receivers.md) · [Reciprocal amplification and absorption](thermal-superradiance.md) · [Reproducible finite calculation and independent Fock check](check_pump_phase_chirality.py)
