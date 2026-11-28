# Differential phase and fluctuating correlations in a passive optical router

One photon can read the phase difference between two devices even when their active optical mode changes unpredictably between specimens. Each device exchanges a known input mode with the same hidden side mode. A coherent superposition of the two passage orders returns the photon to the known mode and puts the phase difference on the order qubit. All transformations preserve photon number.

There are two sensing tasks. A static phase difference can be accumulated coherently. A fluctuating phase difference can instead be measured once per specimen to estimate a correlation. The advantage below is over **any adaptive receiver choosing a definite order**, including one with coherent quantum memory. It depends on how the receiver can access the devices. It is a theoretical separation for a proposed optical experiment.

| Measurement task and conditions | Switched receiver | Bound on any ordinary receiver |
|---|---:|---:|
| Static phase gap $\pi/32$, 64 hidden side modes, target success 90% | 32 ideal pairs give certainty | At least 261 ideal pairs |
| Static phase gap $\pi/16$, 64 side modes, target success $2/3$ | 4 pairs at 97% visibility give 66.9393% | At least 19 ideal pairs |
| Correlation $\theta=\pm 1/2$, 256 side modes, target success 80% | 5 pairs at 80% visibility give 83.692% | At least 103 ideal pairs |
| Perfectly correlated versus anticorrelated signs, 8 side modes plus one hub | One pair at 70% visibility gives 85% | At most 83.0719% with one ideal pair |

All decisions have equal priors. One pair contains one forward encounter with each device. The table charges one incident photon per encounter, with the same allowance on both sides. The quoted visibilities describe independent order-qubit dephasing. Unheralded photon loss requires its own model.

## Optical transformation and access

Let $|0\rangle$ be the hub and $|1\rangle,\ldots,|d\rangle$ the side modes. One specimen privately selects $J$ with probabilities $\pi_j$. Both devices and both interferometer branches share that selection. Put $P_j=|j\rangle\langle j|$ and let $S_j$ exchange the hub and $j$ while fixing all other modes. For sample phases $x$ and $y$, the forward transformations are

$$
T_x=S_J e^{ixP_J},\qquad T_y=S_J e^{iyP_J}.
$$

A photon entering through the hub acquires no sample phase on its first encounter. It reaches $J$, where it samples the phase of the second device on entry. Thus

$$
T_yT_x|0\rangle=e^{iy}|0\rangle,\qquad
T_xT_y|0\rangle=e^{ix}|0\rangle.
$$

Taking the first expression as logical branch zero, the order qubit receives $\operatorname{diag}(1,e^{-i(y-x)})$ up to a common phase. The target factors out even when the logical input is entangled with a reference. Continuous differential phases are possible because the two products need agree up to phase only on the hub input. No projective commutation relation is required over the whole mode space.

The identity above holds for every realization. The lower bounds additionally assume that the hidden selection is independent between specimens and unavailable before first contact. A specimen permits one indivisible forward call per device. An ordinary receiver may choose its first device adaptively, interleave active specimens, retain ancillas and make a final collective measurement.

## Static phase difference

Set $x=\alpha$, $y=\alpha+\theta$ modulo $2\pi$, with a fresh uniform common phase $\alpha$ independent of $J$. Marginally, each device has the same distribution at every $\theta$. For two announced hypotheses with shorter angular separation $\Delta\in(0,\pi]$, write $s=2\sin(\Delta/2)$ and $q=\max_j\pi_j$. At fixed error below $1/2$, the switched and ordinary specimen counts scale as

$$
N_{\rm sw}=\Theta(1/s),\qquad N_{\rm ord}=\Theta\!\left(1/(qs)\right).
$$

For uniform hidden modes $q=1/d$. A skewed distribution gives the smaller factor $1/q$. The switch upper bound follows by accumulating the phase on an equatorial control. Changing the phase in one query can move the output trace distance by at most order $s$, yielding the matching switched scaling. Under independent visibility $v$, $m$ accumulated pairs give equal-prior success $(1+v^m|\sin(m\Delta/2)|)/2$ for the optimal final measurement. Fixed dephasing therefore matters when a small gap requires a long sequence.

### Why adaptive ordinary receivers need more pairs

Give an ordinary receiver $J$ and the phase of the **second** device immediately after the first input enters. The receiver can now simulate its remaining encounter. Conditional on this parameter-independent disclosure, the only unknown operation on the first input is $e^{\pm i\theta P_J}$ after known corrections. The sign records which device came first.

Let $V_0,V_1$ purify one strengthened query at the two hypotheses, retaining a copy of the classical disclosure in the environment. Within each first-order choice,

$$
V_0^\dagger V_1=I+(e^{\pm i\Delta}-1)\sum_j\pi_j P_j,
\qquad \|V_0^\dagger V_1-I\|_\infty=sq.
$$

A new first visit can change the overlap of the two full purifications by at most $sq$. Between visits, common controls preserve it. A classical first-port choice puts the two orientations in orthogonal blocks. After $N$ fresh first visits, the trace distance is at most $\sqrt{1-\max(0,1-Nsq)^2}$. Equal-prior error at most $\epsilon$ therefore requires

$$
N\ \ge\ \frac{1-2\sqrt{\epsilon(1-\epsilon)}}{sq}.
$$

The static bound also extends to passive linear optical devices acting on general bosonic probes. Let $E_h$ be the total expected first-visit side-mode photon number under hypothesis $h$. The number-state inequality $|e^{im\Delta}-1|\le ms$ and Cauchy–Schwarz give an overlap change at most $sq\sqrt{E_0E_1}$ over the run. This version bounds incident photon dose even if the receiver occasionally sends a bright pulse.

### A definite-order circuit attains the scaling

Choose a most likely mode $k$. Keep a protected register initialized to $k$. Conditional on an unknown logical bit $b$, send the hub for $b=0$ and $k$ for $b=1$ through the first device. Read only the joint yes/no event “branch zero returned $k$ or branch one returned the hub.” This event is precisely $J=k$ for either value of $b$, so it preserves their coherence.

* **Hit, probability $q$.** Send the first output through the second device. The two logical branches now contain $e^{iy}|0\rangle$ and $e^{ix}|k\rangle$. A known controlled permutation resets the second output to the hub. The logical bit receives the same gate as the switch.
* **Miss, probability $1-q$.** Branch zero stores the unknown output $J$ in the protected register and sends $k$ through the second device. Branch one stores $k$ and sends the hub through the second device, obtaining $J$. A controlled swap leaves the registers in $(k,J)$ in both branches. Both amplitudes have phase one. Failure preserves any logical input, including its entanglement with a reference.

Collecting order $1/s$ heralded hits at fixed confidence takes order $1/(qs)$ fresh specimens. This construction closes the ordinary upper bound for a static or reproducibly replayed phase. A missed sample of an unrepeated transient cannot be replaced by a later phase value.

## Fluctuating phases and one-pair readout

Let $x=\delta X$ and $y=\delta Y$, where $X,Y\in\{-1,1\}$ are fair signs with joint probabilities $(1+\theta XY)/4$, drawn independently between specimens. The parameter is now their correlation $\mathbb E[XY]=\theta$. The switched fringe is $\mathbb E e^{i\delta(Y-X)}$. At $\delta=\pi/2$ it equals $\theta$, and a single ideal order measurement reads the realized parity $XY$. With visibility $v$, the measured bit has mean $v\theta$ and Fisher information

$$
F_{\rm sw}(\theta)=\frac{v^2}{1-v^2\theta^2}.
$$

The five-pair example uses no interspecimen quantum memory. Under each hypothesis the individual bit votes correctly with probability $0.7$. Majority on five pairs succeeds with $\sum_{k=3}^5\binom{5}{k}(0.7)^k(0.3)^{5-k}=0.83692$.

For the ordinary converse, reveal $J$ and the second sign $Y=y'$ after the first input enters. With $C_j=\cos(\delta P_j)$ and $H_j=\sin(\delta P_j)$, the first phase conditioned on the disclosure has Kraus operators $C_j+i y'\theta H_j$ and $\sqrt{1-\theta^2}\,H_j$. Let $R=\sum_j\pi_jH_j^2$. The purified derivative has zero overlap with its isometry after averaging $y'$. Derivative cross terms from distinct fresh visits vanish, giving

$$
F_{\rm ord}^{(N)}(\theta)\le\frac{4N\|R\|}{1-\theta^2}.
$$

For $\delta=\pi/2$ and uniform $J$, $\|R\|=1/d$. The ordinary hit circuit measures parity exactly on its flagged $1/d$ fraction of samples, attaining $N/[d(1-\theta^2)]$. The ordinary information scaling is therefore tight up to a constant.

The finite decisions in the table use a two-point argument that also holds at $\theta=\pm1$. For hypotheses $\theta_0,\theta_1$ the one-query purification overlap is $I-kR$, where

$$
k=1-\theta_0\theta_1-\sqrt{(1-\theta_0^2)(1-\theta_1^2)}.
$$

After $N$ pairs the purified overlap magnitude is at least $\max(0,1-Nk\|R\|)$. For $\theta=\pm1/2$ one has $k=1/2$. Success 80% requires trace distance at least $0.6$ and hence overlap at most $0.8$, giving $N\ge\lceil 0.4d\rceil=103$ at $d=256$. For $\theta=\pm1$ and $d=8$, $k=2$ gives one-pair success at most $1/2+\sqrt{7}/8$. Order visibility $v=0.70$ gives $(1+v)/2=0.85$ on the same task.

## Which optical imperfections change the comparison?

**Phase placement.** Suppose the hub input sees fraction $f$ of the sample phase and the selected side input sees $1-f$. With complete transfer, the switched phase is $(1-2f)(y-x)$ and vanishes at $f=1/2$. An ordinary receiver prepares each probe in an equal superposition of hub and inert reference rail. Comparing the outputs in their antisymmetric subspace has click probability $(1-\theta)[1-\cos(2f\delta)]/8$, independent of $d$. Under a hard one-photon limit the ordinary information is at most

$$
\frac{4N}{1-\theta^2}\max\!\left\{\sin^2(f\delta),\frac{\sin^2((1-f)\delta)}{d}\right\}.
$$

Using the better of the hub probe and a guessed side probe gives the same scaling. At fixed $\sin\delta\ne0$ and small $f$, retaining a dimension-linear advantage requires $f=O(d^{-1/2})$. With only mean photon dose constrained, rare high-photon-number probes tighten this condition to $f=O(d^{-1})$. A finite benchmark is $d=64$, $f=0.1$, $\delta=\pi/2$, $\theta=0$. The ideal switched information is $0.825665$, compared with an ordinary one-photon upper bound of $0.097887$, a factor of at least $8.43$.

**Conversion and pilots.** With all phase on side entry and an identical imperfect converter in the two cells, let $p$ be the transfer probability from the hub to $J$. The fringe is $1-p+pe^{i(y-x)}$ because the common final converter cancels in the branch overlap. At $\theta=0,\delta=\pi/2$, the resulting ideal information is $p/(2-p)$. If a readable pump, leaked pilot, stable side-mode label, or extra precontact discloses $J$, the matched ordinary circuit succeeds on every sample under complete transfer. Independent reselection of $J$ at the two encounters also changes the switched signal.

**Reciprocal ring.** Opposite physical propagation can implement the transposed transfer matrix in matched mode bases. If one arm undergoes $T_yT_x$ and the counterpropagating arm undergoes $T_x^{\mathsf T}T_y^{\mathsf T}$, **both return the hub with phase $y$**. Such a ring produces zero differential signal. Both branches must reach each cell through its designated forward input, or its measured equivalent. If backward ports are open to ordinary probes, their hub-entry phase gives an ordinary route to the correlation. Multiple time openings of one cell also need to be counted as accessible encounters. [Experimental optical reciprocity measurement](https://arxiv.org/abs/2007.06996)

There is an exact conventional comparison on bidirectional hardware. Keep A first and B second on both interferometer branches. Send one branch forward through both cells and the other backward through both. Their actions on the same hub input are $T_y T_x|0\rangle=e^{iy}|0\rangle$ and $T_y^{\mathsf T}T_x^{\mathsf T}|0\rangle=e^{ix}|0\rangle$. This one-photon receiver gets the full relative phase with the same two chronological encounters. Measuring the reverse matrices is therefore a decisive commissioning test. [Transient-atom implementation and controls](transient-atom-router.md)

**Laboratory interpretation.** Degenerate spatial rails permit a number- and energy-preserving realization using a programmable exchange preceded by a physical phase shifter. The nine-mode example is a one-pair target, with only a 1.93 percentage-point margin at the quoted visibility. Its comparison requires the full forward and reverse transfer matrices, branch visibility, losses, accessible pump and pilot information, and the number of independent probes admitted before refresh. Classical coherent light traversing both orders can reproduce the normalized fringe. The bound establishes a benefit of coherent order routing at matched access. Establishing an advantage over a classical field additionally requires an energy- and detection-matched comparison. Frequency-bin gates and coherently routed switches have been realized as components. The shared hidden mode and a net experimental advantage remain to be demonstrated. [Frequency beam splitters](https://arxiv.org/abs/1712.03992) · [Arbitrary two-bin rotations](https://arxiv.org/abs/2008.07444) · [Optical time-bin switch](https://doi.org/10.1103/PRXQuantum.5.010325)

## Relation to computational sensing

A deterministic router pair supplies a chronological controlled phase to a sensing algorithm. The algorithm can compute a logical bit before the pair, let the sample modulate its phase, and uncompute the bit afterward. That is the interface required to accumulate controlled Walsh-weighted phases across a time series. In the stochastic version, one calibrated local readout instead produces a noisy parity observation per time bin. Smooth correlation profiles can be estimated from these observations with classical regression. The contrast model here covers order-qubit dephasing. Oracle distillation addresses a different question about faults in the computational interface. [Discrete-frequency computational spectroscopy](https://arxiv.org/abs/2611.21560) · [Oracle distillation](https://arxiv.org/abs/2609.31596)
