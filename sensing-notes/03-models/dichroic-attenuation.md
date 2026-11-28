# Reading a phase sign after the probe photon is absorbed

Two identical samples transmit the same fraction of light under either hypothesis. What changes is the **sign of their transmitted field**. With one photon, two sample contacts and equal prior odds, a quantum switch identifies the sign with **87.50% success at 25% power transmission**. The optimum chronological receiver reaches **81.62%**, even with a coherent bypass, quantum memory and a record of which sample absorbed the photon. All of the switched signal comes from the absorption events. This finite advantage requires an order qubit that survives the loss. For a stable sign, ordinary single-pass interferometry beats repetitions of this switched measurement in the asymptotic error exponent.

## A material question with a binary answer

At exact resonance, a single-bus optical resonator can have a real through amplitude $(r-\tau)/(1-r\tau)$, where $r$ is the coupler’s amplitude transmission and $\tau$ is the internal round-trip amplitude transmission. Interchanging $r$ and $\tau$ gives the opposite sign at unchanged power. This supplies an undercoupled versus overcoupled identification task at **one prescribed optical frequency**. Frequency sweeps would supply additional data. Ring-resonator experiments have measured both power and phase across the three coupling regimes. [Measured fiber-ring transfer spectra](https://www.hajim.rochester.edu/optics/sites/boyd/assets/pdf/publications/Heebner_JQE_04.pdf) · [Optical resonator parameter extraction](https://doi.org/10.1038/srep27208)

Model the selected input polarization by a passive cold attenuator of amplitude $+t$ or $-t$, $0<t<1$, and write $\eta=t^2$. A second polarization may have any calibrated, hypothesis-independent complex amplitude, including unity. A lossless reference path is available. Each copy has its own inaccessible loss reservoir, and the same loss state of a given copy is produced at either visit time. Count one available probe excitation across all paths, one forward use per sample and every absorbed photon. Classical instruments and quantum memories may store which-path information without injecting a replacement photon.

## What the order qubit learns

Prepare the sensitive polarization and a balanced order qubit. A surviving photon has amplitude $(\pm t)^2=\eta$ and leaves the control bright. If a particular sample absorbs the photon, the incident amplitudes for the two orders are $1$ and $\pm t$. Summing over which of the two samples absorbed gives the three accessible probabilities

$$
p_{\rm survive}=\eta^2,\qquad
p_{{\rm loss},\pm}=\tfrac12(1-\eta)(1\pm t)^2
$$

under the positive-sign hypothesis. The negative-sign hypothesis interchanges the two loss ports. Thus the trace distance is $D_{\rm sw}=2t(1-\eta)$ and the optimum success probability is $(1+D_{\rm sw})/2$. Record the order qubit in its $X$ basis when the probe is absent. For arbitrary entangled control, probe and reference inputs, write $h_0,h_1$ for the two memory amplitudes with a photon in the sensitive mode. Only the coherence between them on loss changes sign. Its trace distance is $4t(1-\eta)\|h_0\|\|h_1\|\le D_{\rm sw}$. The balanced single-polarization probe attains it. Switched amplitude damping as a way to read a phase has prior theory. Here the task is binary and the two-contact chronological benchmark can be solved exactly. [Chapeau-Blondeau’s switched thermal-noise model](https://arxiv.org/abs/2211.01684)

## Best chronological receiver with the same photon

Before the first sample, split the photon coherently between bypass and exposed paths. After first-visit survival and any intermediate unitary, the subnormalized state is $p\pm t q$, with $p\perp q$ and $\|p\|^2+\|q\|^2=1$. Purifying the preparation and controls and retaining all measurement records covers adaptive strategies. Irreversible local discards may be retained for an upper bound. Grant the receiver an ideal tag separating first and second absorption. First absorption carries zero sign information.

Let $P$ project onto paths exposed at the second contact and $Q=I-P$. Set $(a,b,c,d)=(\|Qp\|,\|Pp\|,\|Qq\|,\|Pq\|)$. In the survivor block, the even and odd amplitudes are $Qp+\eta Pq$ and $t(Pp+Qq)$. In the late-loss block they are proportional to $Pp$ and $tPq$. The trace distance between unnormalized pure states $|e+o\rangle$ and $|e-o\rangle$ is at most $2\|e\|\|o\|$. Tracing the bath can only decrease it. This gives

$$
D_{\rm ord}\le 2t\left[\sqrt{(a^2+\eta^2 d^2)(b^2+c^2)}
                          +(1-\eta)bd\right]
               \le t\sqrt{\frac{2}{1+\eta}}.
$$

To obtain the last inequality, replace $b$ by $\sqrt{b^2+c^2}$ and $c$ by zero. Set $e=\sqrt{a^2+d^2}$ and $h=d/e$. Apply Cauchy–Schwarz to $\sqrt{1-(1-\eta^2)h^2}+(1-\eta)h$, then use $2be\le1$. The bound is attainable. Mark three histories in an ancillary memory with exposed visits $00,01,11$ and amplitudes $a,b,d$. Choose $b^2=1/2$, $d^2=1/[4(1+\eta)]$, $a^2=1/2-d^2$. Route both second-visit histories through the same optical mode, retaining their distinct memory states. Measuring the sign of the coherence between odd and even histories saturates the bound in each output sector. Any calibrated attenuation on the other polarization can be simulated for free starting from the ideal bypass.

The switch wins for $0<\eta<0.403031717$, the interior root of $1-2\eta-2\eta^2+2\eta^3=0$. At $\eta=1/9$ the success probabilities are **79.63% and 72.36%**. The ordinary optimum uses mean dose $3(1-\eta)/4$, below the switch’s $1-\eta^2$, so it satisfies the same absorbed-dose cap. Incident photon number is an independent constraint. [Numerical checks of optimal paths, channel identities and crossover](check_dichroic_attenuation.py)

## Repeated tests and physical loss records

A fluctuating sign gives a different sensing task. Let each chip draw a fresh sign $S$ with unknown mean $\mu$. At $\mu=0$, **two independent copies of this same channel** and one available photon yield a switched Fisher information of $48/325$ at 4% power transmission. Every chronological receiver under that photon constraint has information at most $5/36$ per packet, including receivers that carry a coherent memory across packets. This guarantees **at least 6.338% more information** about the fraction of positive-sign events. A common real loss-path visibility multiplies this information by its square, giving a visibility threshold of 96.98% against that ordinary bound. The result also has a version for two chips driven by a common fluctuator. In both models, giving each chip its own ordinary photon and partially bypassing each sample beats the switch at the same expected illumination and absorption. The gain requires one available excitation per packet in addition to the specimen dose constraint. [Proof for independent and common fluctuations](../supporting/polarimetry/phase-sign-bias.md)

For a stable sign repeated on independent photons, the Chernoff coefficient of the switched record is $Q_{\rm sw}=\eta^2+(1-\eta)^2$. The asymptotic error exponent is $-\log Q_{\rm sw}$. An ordinary single-pass interferometer sends a fraction $f=1/(1+t)$ of each photon through the sample and stores the bypass. Its coefficient, including the vacuum outcome, is $Q_1=1-4\eta/(1+t)^2$. This is smaller at every $0<t<1$ because $(1-t)(1+t)^3\le27/16<2$. The ordinary dose is only $f(1-\eta)=1-t$, with the second contact available for vacuum. The single-packet identification advantage is consequently most relevant when the sign may change before another photon arrives. [Optical phase and loss with dose accounting](https://doi.org/10.1103/PhysRevLett.124.140501)

If the order is carried only by the absorbed optical photon, the receiver loses the sign completely. If each absorber records the time of the event, let $v$ be a common, real early/late bath overlap, including control visibility. The switched distance becomes $|v|D_{\rm sw}$, so the 25%-power example needs $|v|>0.84328$. Ordinary irreversible materials can record the absorption time. A coherent absorber or storage resonator would need a measured overlap and a separate order memory. Conversely, if both full loss outputs are available coherently, a fixed-order experiment can simulate the switch exactly. Send the photon through samples $A$ then $B$, and conditionally swap the two loss outputs. The input baths are identical vacua and conjugating the two-sample dilation by reservoir exchange reverses the order. Coherent access to the dump ports changes the sensing problem.

There is a specific obstruction for a stationary, passive traveling-wave sample. Let $|e\rangle,|l\rangle$ be orthogonal early and late incident one-photon modes. A single fixed scattering isometry takes each input $i$ into a normalized transmitted wavepacket $|T_i\rangle$ of weight $\eta$ and a normalized loss state $|L_i\rangle$ of weight $1-\eta$. The two sectors are orthogonal. Preservation of the input inner product forces

$$
0=\eta\langle T_e|T_l\rangle+(1-\eta)\langle L_e|L_l\rangle,
\qquad |\langle L_e|L_l\rangle|\le\frac{\eta}{1-\eta}.
$$

For a flat through amplitude the transmitted pulses remain orthogonal, giving zero loss overlap. Even allowing pulse reshaping, the 25%-power cap is $1/3$ and the 4%-power cap is $1/24$. Throughout the ideal binary advantage region, $\eta<0.404$, this bounds the switched distance by $2t\eta$, below the attainable ordinary distance. Thus the ring measurements establish a physical sign to sense, while a passive ring interrogated in orthogonal time bins cannot implement the loss coherence required here. A stored target with coherently gated interactions could avoid the orthogonal-input assumption. If pulse distortion supplies additional information about the sign, the ordinary benchmark must include that information too.

## Estimating the amount or axis of loss

For an eigenpolarization with unknown **positive** amplitude $t$, the serial first-loss, second-loss and survival probabilities are $(1-\eta,\eta(1-\eta),\eta^2)$. Their Fisher information for $t$ is $4(1+\eta)/(1-\eta)$, exactly the switched information from all three ports, at identical absorbed dose. The equality extends to estimating several real principal transmissions in a known polarization basis. For input populations $p_j$ in eigenmodes with transmission $t_j(\theta)$, a bound on the full switched information matrix is

$$
\sum_j p_j\frac{4(1+t_j^2)}{1-t_j^2}\,
         \nabla t_j\,\nabla t_j^{T}.
$$

In a purification, a component in eigenmode $j$ has survival and two loss amplitudes $t_j^2,\sqrt{1-t_j^2},t_j\sqrt{1-t_j^2}$. Different eigenmodes and the two order labels are orthogonal when the reservoirs and control are retained. Each real normalized amplitude vector is orthogonal to its derivative, giving the displayed bound. A chronological receiver prepares labelled eigenpolarizations with probabilities $p_j$ and records the loss time. It attains the entire matrix with the same mode populations and dose. A local axis calibration is required for this multiparameter strategy. [Prior quantum bounds for dichroism and optical rotation](https://doi.org/10.1103/PhysRevA.104.062613)

There is also an exact statement for an unknown common axis. Take an imperfect polarizer with one lossless eigenmode and one absorbing eigenmode with calibrated complex amplitude $s$. On survival both orders apply the same squared Jones matrix to the polarization. On loss both project the probe onto the absorbing eigenmode. The only extra switch operation is dephasing of the surviving control memory, multiplying its off-diagonal by $2\operatorname{Re}s/(1+|s|^2)$. An ordinary double pass followed by this calibrated operation on detected loss therefore reproduces the **full** switched state, including entanglement with a reference, for every axis. This also holds for a uniformly absorbing waveplate with eigenamplitudes $t e^{\pm i\phi}$ at known $t,\phi$, since both polarizations have the same dephasing multiplier. When the imperfect polarizer’s $s=t$ is positive but unknown, the ordinary conditional loss-time distribution and switched conditional loss-port distribution both have Fisher information $4/(1+t^2)^2$. Their common reference state and common survival block preserve all local information about the axis for the balanced switch.
