# Does an elliptical-retarder experiment enforce the one-photon limit?

The [quarter-wave certificate](quarter-wave-dose.md) gives a switch advantage when each unknown retarder admits at most **one incident photon per specimen pair**. An ordinary pulse containing two sensing photons can reverse both reported comparisons at the same mean sample damage, in the same temporal opening. Independently, if the pair remains accessible for a second circulation, an ordinary one-photon receiver can reverse the local-information comparison.

## What the two axes measure

For each quarter-wave retarder, label the eigenpolarization with Jones eigenvalue $e^{-i\pi/4}$ after removal of the common optical phase. If $n,m$ are the unit Stokes vectors of these two states, $x=n\cdot m$ answers a physical polarization-matching question. Light prepared in that eigenmode of the first element has power fraction $(1+x)/2$ in the corresponding eigenmode of the second. Orthogonal eigenpolarizations have $x=-1$. This three-dimensional sphere describes polarization ellipticity and orientation, rather than a spatial tilt of a tissue fiber. Twisted single-mode fiber with an elliptical core has experimentally verified elliptical polarization eigenmodes. A transmission experiment on two such calibrated elements, or on two programmable retarders, could vary their relative eigenmode overlap. A pair at exactly quarter-wave retardance with a uniform, fresh common frame is a further design condition. [Experimental fiber eigenmodes](https://pubmed.ncbi.nlm.nih.gov/19710749/)

A proof-of-principle source can program two assemblies with the same private, randomly selected conjugation $R$. Procopio et al. explicitly used the same Haar-random $R$ to conjugate a pair of Pauli operators. Their experiment motivates this ensemble preparation. Calibration readings, drive voltages and repeated pairs with the same $R$ can reveal the frame. The common rotation must remain fixed through both orders in one trial. Ordinary Jones instruments can also acquire multiple input and output polarizations in one camera exposure. Chen et al. recorded four matrix elements using a pair of temporally offset, approximately 30 ps probe pulses. A camera exposure alone places no upper bound on the photon number that entered a sample. [Programmed common conjugations](https://doi.org/10.1038/ncomms8913) · [Single-exposure Jones microscopy](https://doi.org/10.3390/ma15217813)

## Which simultaneous and time-bin probes are already covered?

The certified ordinary model gives each device a vacuum-plus-polarization input, $\mathbb C\oplus\mathbb C^2$, once. Two spatially parallel uses, one photon at each separate device, are a special case of a chronological network with memory. Entangling the two inputs or measuring the outputs jointly is allowed. A single photon delocalized across mode or time labels is also covered if every branch has the same order, experiences the same Jones matrix, and visits each device at most once. Its label can be retained in memory while the occupied polarization slot passes through the device. An optical route with $AB$ on one history and $BA$ on another coherently recombined history uses the switch resource. Independently populated time bins, higher-occupancy pulses through the same retarder and a repeated visit to one frozen sample change the query.

## Two photons during the same opening

Two co-propagating photons in one spatiotemporal mode have symmetric polarization, a spin-one system. Entangle this system maximally with a retained three-level reference. Put the entire photon pair in an equal, coherent superposition of bypassing both films and traversing both in the ordinary order $A$ then $B$. Thus one active pair contains two photons but the mean number incident on the first film is exactly one. Write $W=BA$, $w=\operatorname{Tr}(W)/2=(1-x)/2$, and let $\tau$ denote the intensity transmission per film.

In a Cartesian spin-one basis, the active, lossless Choi vector is the normalized vectorization of a three-dimensional rotation by $2\arccos w$. Split its matrix into its scalar, antisymmetric and traceless symmetric parts. The scalar amplitude and the other two squared norms are

$$
a=(4w^2-1)/3,\qquad
p_1=8w^2(1-w^2)/3,\qquad p_2=8(1-w^2)^2/9 .
$$

These follow directly from Rodrigues' rotation formula and are independent of the rotation axis. Interfere the bypassed reference vector with the active scalar component. Resolving the plus and minus projections, the two other sectors, and an erasure on any photon loss gives the five outcome probabilities

$$
\frac{(1+\tau^2a)^2}{4},\quad\frac{(1-\tau^2a)^2}{4},\quad
\frac{\tau^4p_1}{2},\quad\frac{\tau^4p_2}{2},\quad\frac{1-\tau^4}{2}.
$$

At $x=0$, $a=0$, $a'=-2/3$, $p_1=p_2=1/2$, and $p_1'=-p_2'=-2/3$. The per-launch information is $16\tau^4/9$. Expected sample absorption is $1-\tau^2$, the same as for one switched photon. At $\tau=0.95$, the ordinary pulse obtains **14.8514** local information per absorbed photon and the standard switch obtains **13.8846**. For the finite prior $x=\pm0.1$, the ordinary reduction in posterior mean squared error at that same dose is **1.07002 times** the switched reduction. This comparison keeps the same opening count, mean incident photon counts at each film, and mean sample absorption. The maximum incident population increases from one to two. The likelihood uses the calibrated optical phase of the bypass and assumes linear attenuation for each photon. [Exact finite-arithmetic verification](check_retarder_implementation.py)

The spin-one probe has experimental precedents. Howell et al. prepared a four-photon state equivalent to two maximally entangled spin-one systems, and Halevy et al. demonstrated a maximally entangled projection on two biphoton polarization qutrits. The whole-packet routing and the complete sector readout above are proposed ingredients. Extra detection failures consume dose and have to be included experimentally. [Four-photon spin-one entanglement](https://arxiv.org/abs/quant-ph/0105132) · [Biphoton-qutrit projection](https://doi.org/10.1103/PhysRevLett.106.130502)

There is also a phase-insensitive local alternative. Send three simultaneous photons in a symmetric spin-$3/2$ polarization state maximally entangled with a four-level reference, with no bypass. Measure the rotation-tensor rank of the outgoing Choi vector. Its probabilities for ranks zero through three are

$$
w^2(2w^2-1)^2,\quad
(1-w^2)(12w^2-2)^2/20,\quad
4w^2(w^2-1)^2,\quad
(1-w^2)(4w^2-4)^2/20 .
$$

To obtain them, diagonalize the spin rotation and project its four diagonal entries $e^{3i\phi},e^{i\phi},e^{-i\phi},e^{-3i\phi}$, with $\cos\phi=w$, onto the normalized diagonal tensors proportional to $(1,1,1,1)$, $(3,1,-1,-3)$, $(1,-1,-1,1)$ and $(1,-3,3,-1)$. Conjugating the orientation changes the components inside each rank but preserves its total weight. All four outcomes have nonzero probabilities at $x=0$ and their Fisher information is $20/3$. Counting only fully surviving packets and using the packet on one third of the offered pairs yields $20\tau^6/[9(1-\tau^2)]$ per absorbed photon. This is **16.7542** at $\tau=0.95$. This idealized receiver needs a larger source and measurement but has no phase reference between the films and a bypass.

## Repeat access, reverse propagation and optical losses

A simpler ordinary circuit applies $W^2=(BA)^2$ to half a polarization Bell state. Its return probability is $(2w^2-1)^2$, with value $1/4$ and slope $1$ at $x=0$. Keeping surviving returns and misses gives $16\tau^4/[3(1-\tau^4)]$ information per absorbed photon, or **23.4188** at $\tau=0.95$. Randomizing launches matches a prescribed mean dose. This requires four serial traversals of the same pair while its two matrices remain fixed. A 14 km deployed-fiber study measured more than 98% polarization process fidelity for up to 176 seconds at its reported 90% reliability level after correction. The timescale belongs to that link. A deliberately driven polarization scrambler can behave very differently. The relevant calibration is the pair's measured correlation during both a switched interrogation and the shortest ordinary double circulation. [Deployed-fiber polarization dynamics](https://doi.org/10.1038/s41534-024-00886-x) · [Optical polarization scrambler experiment](https://doi.org/10.1038/ncomms5678)

A Sagnac loop naturally sends the two histories through each element in opposite directions. A generic stack of reciprocal retarders has a reverse Jones matrix related to the forward transpose by basis changes. Reversing the order of passage through two such stacks therefore need not apply the intended two forward matrices. Strömberg et al. engineered special assemblies with Faraday rotators to implement the same transformation both ways. Across 100 calibrated random unitaries they reported mean forward/backward gate fidelity 0.9972 and interferometric visibility above 0.9995. Their apparatus tested a different gate-discrimination task. For an unknown sample, forward-only nonreciprocal routing and tested matching of illuminated regions offer an alternative to assuming this engineered symmetry. [Sagnac quantum switch experiment](https://doi.org/10.1103/PhysRevLett.131.060803)

Finally, the one-photon margin budgets downstream loss as well as path visibility. If each informative switched readout is independently recorded with probability $e$ after the films, its dose stays fixed and its information is multiplied by $e$. At $\tau=0.95$, beating the published ideal one-photon ordinary **upper bound** requires $e>0.94079$ at perfect path visibility, or $e>0.96314$ at visibility 0.9 under the symmetric-bit-flip model. Matched downstream losses in both receivers require comparing their actual measured likelihoods. Polarization-dependent absorption, spectral variation, polarization drift within a pair, or loss that reveals which order was taken also change the likelihood; a scalar throughput or a single measured fringe visibility does not determine these effects.
