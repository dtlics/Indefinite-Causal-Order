# Two packets can supply each other's phase reference

In the [two-converter phase-sign test](../../03-models/pump-phase-chirality.md), 209 is a lower bound on the chronological packet count when the common pump phase is independently uniform on every packet. Hold that phase fixed across a pair of packets, while leaving it unknown. A chronological measurement then identifies the sign at 95% success in **14 packets** at the same gain $G=2$, thermal occupation $N=1000$ and displacement from cancellation $\epsilon=0.001$. The construction also has a strictly serial version. It uses neither a pump-phase measurement nor access to the input thermal mode before the compulsory first interaction.

Use $A$ first in packet 1 and $B$ first in packet 2. Discard each first output signal and reset its rail to vacuum. The retained idlers are independent thermal modes with mean $GN+G-1$. This holds even conditional on the common phase, since tracing out the signal removes the squeeze phase. Before the two second visits (to $B$ and $A$ respectively) use a control qubit to exchange the two mode pairs conditionally. Undo this exchange after the visits and count the two signal outputs in the original labeling.

For initial idler number $n$, generating $k$ pairs at phase $\phi$ has amplitude $c_{n,k}e^{ik\phi}$ with $c_{n,k}$ real. For every initial number pair, after unswapping, both control branches end in the same optical number states. Their relative phase is $d(\delta+\Phi_1-\Phi_2)$, $d=k_1-k_2$. The two independent counts have geometric mean $L=G(G-1)(N+1)$. Their difference satisfies $P(d)=p^{|d|}/(1+2L)$, $p=L/(1+L)$. For independent doublets with a Gaussian common-phase slip of standard deviation $\sigma$ inside each doublet, the sign-corrected $Y$ contrast is

$$
d_{\rm read}=\sum_d P(d)\,|\sin(d\epsilon)|\,e^{-d^2\sigma^2/2}.
$$

The known factor $(-1)^d$ is removed in postprocessing. At $\epsilon=\kappa/N$ the contrast tends to a positive constant if $\sigma N$ stays bounded. With independently uniform phases inside a doublet every $d\ne0$ coherence is lost. These two pump processes have exactly the same single-packet marginal.

| RMS phase change between the two packets | Single-doublet contrast | Packets for 95% by majority |
|---:|---:|---:|
| 0 | 0.610010 | 14 |
| 0.00025 rad | 0.508627 | 18 |
| 0.001 rad | 0.221756 | 110 |

**Serial version.** After the first compulsory visit of packet 1, use its retained hot idler and a fresh vacuum spare for the two rails. Swap conditionally, send one rail through the second visit in packet 1, and store the other. Give packet 2 its prescribed first input, then insert the stored rail for its second visit. Unswitch the labels and count as above. The means of $k_1,k_2$ are now $L$ and $G-1$. At the three listed phase slips the resulting budgets are still 14, 18 and 110 packets. Both schemes require phase-preserving storage and controlled routing after the first visit. They count two activations of each named source per doublet. The serial version discards the second packet's first outputs.

**Ten packets without photon counters.** For a stable phase within each doublet, insert a calibrated signal phase of $-(\pi+\epsilon)$ at the *physical* second $B$ output before undoing the swap. This nulls one sign for every photon count. The other gives control $X$ expectation $\operatorname{Re}\mathbb E\exp(2i\epsilon d)$, the real part of $1/\{[1+L_1(1-e^{2i\epsilon})][1+L_2(1-e^{-2i\epsilon})]\}$. Declare that sign upon any dark result, otherwise declare the nulled sign. Five doublets give zero false alarms and less than 4.2% miss for either of the two resource arrangements above. This nulling test needs stable phase within the doublet; phase drift opens the dark port of the nulled sign as well.

This is a constructive upper bound for a different temporal noise law. A measurement of the phase difference between consecutive emissions, or a physical reason for independent renewal, is needed to decide which packet model describes a given sample. [Amplitude, count law, and finite majority checks](check_pump_phase_persistence.py)
