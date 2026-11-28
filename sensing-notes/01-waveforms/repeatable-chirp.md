# Distinguishing upward and downward chirps with an unknown carrier

Four phase readings can distinguish the sign of a linear frequency chirp even when the source starts at an unknown phase and its carrier frequency changes between sweeps. The number of spatial modes matters when each pair of recordings has a fresh private phase offset. A conventional receiver recovers the same four-time signal with a cost independent of spatial dimension if it can read the unmasked endpoints.

## Source and four-time measurement

During one sweep, let the unwrapped phase satisfy

$$
d\phi(s)=[\nu+\theta\kappa(s-3\tau/2)]\,ds+\sqrt{2D}\,dW_s,\qquad 0\le s\le 3\tau .
$$

Here \(D>0\) is the phase-diffusion rate, \(\kappa>0\) is the specified chirp magnitude and the unknown sign is \(\theta=\pm1\). The carrier \(\nu\) is constant within a sweep. Sweeps use independent Brownian increments, the same chirp sign and a known sweep trigger. The observable is

$$
\Phi=[\phi(3\tau)-\phi(2\tau)]-[\phi(\tau)-\phi(0)],\qquad
\mathbb E e^{i\Phi}=e^{-2D\tau+i2\theta\kappa\tau^2}.
$$

The initial phase and carrier cancel. Each of the two disjoint increments has noise variance \(2D\tau\). This is a four-sample finite difference. Spin lock-in measurements already use timed modulation to select a field component while rejecting a background. The calculation here concerns the cost of obtaining the four samples through a particular optical interface. [Kotler et al., *Single-ion quantum lock-in amplifier*](https://doi.org/10.1038/nature10010)

Each capture holds its two endpoint phases in a pair of one-photon routers. Each router executes \(S_{0j}\exp(ix|j\rangle\langle j|)\), where the private uniformly random side rail \(j\) is shared within that pair. The same uniformly random phase offset is added to both endpoints and refreshed independently for each pair. A photon entering on the hub exits on the hub after both gates, with relative phase equal to the endpoint difference between the two orders. Apply one switched pair on \([0,\tau]\) and another on \([2\tau,3\tau]\) to the same order qubit. Pauli \(X\) pulses around one extracted phase gate reverse its sign. A final sine-quadrature reading has mean \(\theta b_s\), where

$$
b_s=v^2e^{-2D\tau}\sin(2\kappa\tau^2).
$$

Here \(v\) is the independent coherence visibility per extracted phase gate. The work qubit must retain its coherence between the two uses. Each attempt uses two pairs, four one-photon port encounters, \(2\tau\) of integrated exposure and \(3\tau\) of elapsed sweep time. Every announced attempt is scored. The example assumes unit detection efficiency. With a fair random vote whenever either pair is independently erased, the bias instead contains \((\eta v)^2\) for per-pair survival \(\eta\). The two captured endpoint values must remain available for both optical orders. Fabricating the cells, converting the desired field to a held phase and delaying the qubit have additional apparatus costs. [Optical router model](../03-models/passive-router.md)

## Three lower bounds for every receiver with ordinary order

The receiver may choose the first port of any pair, interleave pairs, adapt to completed outcomes, optimize its durations and carry an arbitrary quantum memory. It must commit a disjoint, serial interval before learning anything about the current route. To prove a bound, grant it the carrier and initial phase on every sweep, while keeping the independent packet masks private. Interpolate \(\theta\) throughout \([-1,1]\) and put \(q(s)=\kappa(s-3\tau/2)\), \(q_*=\max|q|=3\kappa\tau/2\). For a committed interval \(I\) of length \(t\), the squared derivative of the complex coherence is \(e^{-2Dt}(\int_I q)^2\).

For completeness, after the first encounter reveal both \(j\) and the phase of the port visited second. The latter is uniform and parameter independent. Conditional on this information the first encounter is a dephasing on \(P_j=|j\rangle\langle j|\) with coherence \(z\) equal to the interval coherence or its conjugate up to a known phase. Use the environmental vector \(z|0\rangle+\sqrt{1-|z|^2}\,e^{ih}|1\rangle\) on \(P_j\) and \(|0\rangle\) on its complement. Choosing \(h'=-\operatorname{Im}(\bar z z')/(1-|z|^2)\) gives \(V^\dagger V'=0\) and \(V'^\dagger V'=P_j |z'|^2/(1-|z|^2)\). After this first encounter the remaining port is parameter-independent given the revealed records. Derivative cross terms therefore vanish even with memory and interleaved operations. Immediately before the first encounter \(j\) is independent of the input and \(\|\mathbb E P_j\|=1/d\). Thus the total output quantum Fisher information is at most the expectation of the sum of the costs below, including record-dependent scheduling. [Adaptive-dilation details](phase-diffusion.md)

$$
f(I)=\frac{4(\int_I q)^2}{d(e^{2Dt}-1)}
\ \le\ \frac{2}{dD}\int_I q^2
\ \le\ \frac{2q_*^2t}{dD},
\qquad
f(I)\le\frac{4q_*^2 H}{dD^2},\quad
H=\max_{u>0}\frac{u^2}{e^{2u}-1}=0.16190256\ldots .
$$

Cauchy–Schwarz gives the first inequality. The maximum in the final bound solves \(1-u=e^{-2u}\). Since \(\int_0^{3\tau}q^2=9\kappa^2\tau^3/4\), the same receiver has information at most \(9n\kappa^2\tau^3/(2dD)\) if it has access to \(n\) sweeps. Under equal prior probabilities, binary success \(p\) requires the Bures angle between the two outputs to be at least \(\arcsin(2p-1)\). The angle is bounded above by \(\tfrac12\int_{-1}^1\sqrt{F_\theta}\,d\theta\). For \(A=\arcsin^2(2p-1)\), \(p>1/2\), any uniformly budgeted receiver thus needs

$$
n\ \ge\ \frac{2dDA}{9\kappa^2\tau^3},\qquad
T\ \ge\ \frac{dDA}{2q_*^2},\qquad
N\ \ge\ \frac{dD^2A}{4q_*^2H}.
$$

These are separate budgets. \(T\) counts occupied observation time even when the receiver skips part of a sweep. \(N\) counts two-port sample pairs, regardless of how short their acquisition intervals are. The formulas apply to fixed caps and to expected caps uniform over the interpolating family. The integer ceilings in the example apply to fixed caps.

**Finite example.** Let \(d=512,\ \tau=1/(2D),\ \kappa\tau^2=1/3,\ v=0.90\). Then \(q_*=D\). Majority on **21 switched sweeps** attains **80.5636%** success for either sign. It uses **42 packets, 84 port encounters, \(21/D\) exposure and \(31.5/D\) elapsed time**. An ideal ordinary receiver using independently masked pairs requires **at least 213 available sweeps, \(106.00798/D\) of occupied exposure, and 747 pairs**. The last number uses the ramp shape. For a given interval length \(t\), the largest possible absolute integral occurs at a sweep edge and equals \(\kappa t(3\tau-t)/2\). In the dimensionless units \(D=1\), the maximum of its square divided by \(e^{2t}-1\) is \(0.071025997\ldots\) at \(t=0.35022885\ldots\). The logarithm is strictly concave since its second derivative is \(-2/t^2-2/(3\tau-t)^2+1/\sinh^2 t<0\). Substitution in the one-packet Fisher bound gives 747 after rounding up. This certifies 747 first encounters even when a receiver can abandon a second port, or **1,494 one-photon port encounters** when every attempted packet uses both gates.

## A conventional reference receiver when the phase masks are released

Send a hub photon to the first cell of a packet. The output rail identifies \(j\). At the second cell prepare a logical qubit in the known hub/side subspace. Undoing its rail swap implements \(\operatorname{diag}(1,e^{i\phi_k})\) on the qubit after correction for any disclosed offset. Arrange four packets with the desired times \(k\tau\) as data endpoints. Each requires its own pilot contact. Four such gates, interspersed with logical \(X\) pulses, implement the signed sum \(+,-,-,+\) on one work qubit. Its bias is \(w^4e^{-2D\tau}\sin(2\kappa\tau^2)\) for independent per-endpoint visibility \(w\). It tolerates an arbitrary starting phase and carrier. It requires an accessible common phase convention throughout a sweep. A known mask and unknown physical starting phase are compatible with this measurement.

A receiver with only classical memory can measure that difference by phase cycling. Select three independent analysis phases \(r,s,a\) uniformly from \(0,\pi/2,\pi,3\pi/2\). Measure the four endpoint qubits in equatorial bases \(r,r+a,s,s+a+\pi/2\); multiply their \(\pm1\) outputs. Uniformly averaging \(r,s\) converts each pair into half its difference cosine; averaging \(a\) gives another factor of one half and selects the desired difference. The resulting bias is one eighth of the coherent four-endpoint bias. Each vote still uses four pilot/data pairs and eight one-photon port encounters. These receivers can take a new pilot photon for each acquisition and use single-photon path interference throughout. No bright reference is sent through the sample.

At \(w=v=0.90\), the first odd majority that attains 80% takes **21** switched sweeps, **31** conventional coherent sweeps or **2,035** conventional phase-cycled sweeps. At the same budget of **248 port encounters**, the switch can take 62 votes for **92.75%** success; the coherent ordinary receiver can take 31 for **80.02%**; and the classical-memory receiver can take 31 for **54.17%**. These particular receivers use different numbers of replays at equal dose. Tied majorities use a fair coin. The four-endpoint comparators charge their first pilot before time zero. Pilots can occupy short disjoint intervals ending at the four specified read times. Their actual duration and readout latency must be included in any wall-clock comparison. Each replay has three spacings between its data endpoints. An offset independently hidden at every ordinary readout eliminates the phase-cycled signal. Direct sensing of an accessible field with a clock or a delayed local optical reference is an established alternative. [Delayed self-heterodyne measurement](https://doi.org/10.1049/el:19800437) · [Reproduction script](check_repeatable_chirp.py)

If the carrier frequency is available in advance, one capture can suffice per vote. For \(\omega_\theta(s)=\theta D^2s\) on \([0,1/D]\), the accumulated signal is \(\theta/2\). The masked switch bias is \(v e^{-1}\sin(1/2)\) regardless of the starting phase. At \(v=0.90,\ d=512\), 29 full sweeps give **80.72%** success. Applying the ordinary bound to \(\int_0^{1/D}D^4s^2ds=D/3\) gives at least **319 available sweeps** and **\(106.00798/D\)** of actually occupied exposure. In units \(D=1\), the maximum \(\int_I q=t-t^2/2\) at fixed duration gives **634 two-port packets** by the same one-variable optimization. When the start phase is also known and the mask is released, a conventional pilot followed by one endpoint qubit has exactly the same vote at matching visibility. If the start phase is free but repeatable only within a sweep, two unmasked endpoint gates on one work qubit suffice, including one pilot per readout.

The same four readings reject a constant frequency in a sinusoidally modulated phase. For a term \(m\cos(\Omega s+\varphi)\) beginning at \(s_0\), their response is \(m\,\operatorname{Re}[e^{i(\Omega s_0+\varphi)}(1-e^{i\Omega\tau})(1-e^{2i\Omega\tau})]\). At \(\Omega\tau=\pi/2\), two choices of the trigger phase recover both quadratures with gain \(2\sqrt 2\). An unknown phase separately randomized on each sweep requires an additional phase-insensitive statistic for this AC example.
