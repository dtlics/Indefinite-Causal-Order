# A fixed-order reference measurement across two mechanical packets

The mechanical rotation test changes dramatically if the local phase reference persists across consecutive packets. **22 chronological packets suffice for 95% sign identification** when the phase is constant within each pair. The individual local fringe can still have only 5% visibility. With the same marginal visibility but independent phases between packets, the [fixed-clock lower bound is 3,199 packets](../../03-models/dynamical-mechanical-susceptibility.md). The directly measurable quantity distinguishing the two models is the visibility of the *difference* between successive phase offsets.

## An ordinary reference doublet

Use the same chronology, first port \(A\) and then \(B\), on two fresh mechanical preparations at the revival of the main model. Write \(s=\pm1\) for the rotation sign, \(r=\exp[-(2\bar n+1)\chi/4]\) for the mechanical attenuation of a late \(B\) fringe, and \(\xi_i\) for the local phase zero at \(B\) on packet \(i\). Make a definite early kick in the first packet. On the second, bypass the early kick. Hold a single logical qubit in memory. Send logical occupation \(b\) through the late \(B\) port in the first packet and \(1-b\) in the second. Known swaps of the logical charge before and after the second visit implement this sequence. The two chronological phase factors multiply to

\[
 z_{\rm pair}=r^2e^{is\chi}\,\mathbb E e^{i(\xi_1-\xi_2)}.
\]

Thus with a calibrated differential reference phase, the decision contrast is \(r^2g\sin\chi\), where \(g=|\mathbb E e^{i(\xi_1-\xi_2)}|\). Every logical amplitude passes the late readout exactly once across the pair. The early reference is irrelevant because its charge never differs between the logical branches. Each doublet consumes two timed packets, prepares the oscillator twice, and uses only the binary charge values allowed in the chronological comparison. One early slot is bypassed.

| Differential phase visibility \(g\) | Chronological packets sufficient | Error of the stated receiver |
|---:|---:|---:|
| 1.00 | 22 | 4.2124% |
| 0.98 | 22 | 4.5775% |
| 0.90 | 26 | 4.8338% |
| 0.80 | 34 | 4.8263% |
| 0.50 | 94 | 4.7497% |

The table uses \(\chi=\pi/4,\bar n=0\), independent mechanical resets, independent doublets, and majority readout. For the 22-packet protocol the threshold is \(g\simeq0.958194\). These are sufficient counts. The 25-packet switched example uses independent qubit measurements, and no optimality claim for that switched count is needed.

**Identical single-packet calibration for all rows.** For each pair draw a shared random sign \(Q\) of mean \(\lambda/\sqrt g\) and two independent local signs \(E_1,E_2\), each of mean \(\sqrt g\), independently of \(Q\). Put \(e^{i\xi_j}=Q E_j\). Both local visibilities equal \(\lambda=0.05\) and the differential visibility is \(g\). This construction permits every \(g\) from \(\lambda^2\) to one and renews its random variables on the next doublet. Separate marginal angle histograms cannot distinguish these experiments. A reference run with both early impulses off measures \(r^2 g\). A measure of \(r\), or a calibration that bypasses the mechanical coupling while preserving its phase reference, is needed to infer \(g\) alone. A phase pilot made available on the actual sensing runs gives the receiver additional resources.

## How much quantum storage does this use?

The same chronology can feed the two late ports with separate balanced qubits and store them. Project the two outgoing qubits onto their total-charge-one sector, \(\{|01\rangle,|10\rangle\}\). This event has probability \(1/2\). Its normalized output has exactly the doublet coherence above. At \(g=1\), a fixed launch budget of **44 packets** suffices if the receiver uses this flag and takes a majority over the informative pairs. Alternatively, randomized local equatorial analyzers can recover half the doublet contrast: average the product of the two outcomes over a shared analyzer angle, with a relative quadrature offset for the signed component. This receiver reaches 95% in **94 packets**. Neither count assumes that separate measurements exhaust the information in the two stored qubits.

At weak kick \(\chi\), consecutive doublets with \(g=1\) can act on the same logical register. At zero occupation \(\bar n=0\), \(L\) doublets give contrast \(e^{-L\chi/2}|\sin(L\chi)|\), so \(L\) proportional to \(1/\chi\) yields a finite decision bias. For fixed \(0<g<1\) and independent doublets, the visibility acquires an additional \(g^L\). A conclusion drawn from freshly randomized phase references needs a measurement of how long the relevant drift persists relative to the pulse and reset sequence. [Check the encoded channel, matched phase distributions and finite-budget table](check_mechanical_phase_memory.py)
