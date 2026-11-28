# Sensing relative orientation with two passive retarders

Two quarter-wave plates provide a passive version of the pair-source phase experiment. At mean occupation 1,000, a switched receiver distinguishes fast-axis separations of **90° ± 0.02865°** in nine packets with at least 95% success. A chronological receiver that must send the supplied circular polarization directly into its first plate needs **at least 1,662 packets**. A count receiver achieves the same confidence in 2,304. Every packet visits both plates once and carries 1,000 photons on average at each visit. The differential orientation is constant, while the common orientation is uniformly random and fresh on each packet. These input and reference conditions determine the comparison. [Active pair-source model](../../03-models/pump-phase-chirality.md) · [Numerical check](check_passive_mixer_phase.py)

## The passive optical signal

Let the two modes $a,b$ be the circular polarizations. The incident $a$ is vacuum and $b$ is an independent single-mode thermal state of mean $N$. In one choice of phases a lossless retarder acts on single-photon amplitudes by

$$
B_\phi=\begin{pmatrix}\sqrt{1-\eta}&\sqrt\eta\,e^{i\phi}\\
-\sqrt\eta\,e^{-i\phi}&\sqrt{1-\eta}\end{pmatrix}.
$$

The conversion probability is $\eta=\sin^2(\beta/2)$ for retardance $\beta$. The conversion phase changes by twice the rotation angle of the optical axis. A fixed basis phase and common propagation phase cancel in the comparison of orders. Geometric-phase optical elements have used the helicity flip and rotation-dependent phase experimentally. [Bomzon et al., optical geometric-phase elements](https://hasman.technion.ac.il/files/2017/05/PBOE-opt-lett-1-7-02.pdf)

The two conversion phases are $\Phi$ and $\Phi+\delta$, with $\delta=\pi+h\epsilon$, $h=\pm1$. Both routes see the same realization of $\Phi$ within a packet. Let $u=1-\eta+\eta e^{-ih\epsilon}$ and $v=\sqrt{\eta(1-\eta)}\,e^{i\Phi}(1-e^{ih\epsilon})$. Matrix multiplication gives $(v,u)$ and $(v,u^*)$ as the outgoing single-photon columns for a photon arriving in $b$ in the two orders. The transfer probability between rails is

$$
q=|v|^2=4\eta(1-\eta)\sin^2(\epsilon/2).
$$

For incident occupation $n$, the amplitude to transfer $k$ photons and leave $m=n-k$ in $b$ equals $\sqrt{\binom nk}\,v^ku^m$ in one branch. In the other $u$ is conjugated. Counting $m$ therefore leaves a pure order qubit at angle $\pm m\gamma$, where $\gamma=2|\arg u|$. Its sign convention can be calibrated with one known orientation. The unconditioned count $m$ is thermal with mean $M=N(1-q)$ by binomial thinning. In a balanced switch an order-qubit $Y$ measurement has contrast

$$
d_{\rm plain}=|\mathbb E\sin(m\gamma)|
=\frac{M|\sin\gamma|}{1+4M(1+M)\sin^2(\gamma/2)}.
$$

Keeping the idler count and reversing the reported sign when $\sin(m\gamma)<0$ gives $d_{\rm tag}=\mathbb E|\sin(m\gamma)|$. Single-packet success is $(1+d)/2$. For $\epsilon=\kappa/N$, the plain contrast tends to $2\eta\kappa/[1+(2\eta\kappa)^2]$. Thus order readout alone needs a constant number of packets for a fixed positive $\kappa$.

## What an ordinary receiver can resolve

The chronological receiver chooses its first plate classically, uses the compulsory input, and may then intervene freely, retain a quantum memory and read both outputs. Grant it the initial $n$ and the second plate's phase. The latter is independent of the sign. The two first-plate pure outputs have absolute overlap $f_n=(1-z)^{n/2}$, with $z=4\eta(1-\eta)\sin^2\epsilon$. These are $n$ identical single-photon polarization rotations in the symmetric subspace. Either first-plate choice has the same two-state overlap. A known unitary therefore maps canonical program rays to the required pair for any classical choice, including choices made adaptively. The disclosed records let these programs simulate the remaining experiment.

After $t$ packets, with $K$ the sum of their independent thermal occupations, the genie succeeds with probability $[1+\mathbb E\sqrt{1-(1-z)^K}]/2$. The checker uses the binomial series for the square root. Its $j$th moment is $[1+N(1-(1-z)^j)]^{-t}$, and the omitted terms have total absolute contribution at most half the first omitted moment. An attainable chronological nuller inserts a known relative phase between the plates to cancel one sign. The other sign transfers a thermal mean $Nz$ into initially empty $a$. Randomize the sign to null once per run and report it if no photon ever appears in $a$. Its error under either sign is $1/[2(1+Nz)^t]$.

| Retarder | $N$, with $\epsilon=1/N$ | Switch with count | Order readout alone | Chronological minimum necessary | Chronological nuller sufficient |
|---|---:|---:|---:|---:|---:|
| Quarter-wave | 100 | 9 | 9 | 168 | 232 |
| Quarter-wave | 1,000 | 9 | 9 | 1,662 | 2,304 |
| Half-wave | 1,000 | 7 | 17 | No finite count | No sign signal |

Entries count packets at 95% success for either sign. The switch uses simple majority. For $0<\eta<1$ the genie root fidelity per packet is $1/[1+N(1-\sqrt{1-z})]$. Together with the nuller this gives chronological cost $\Theta(N)$ at $\epsilon=\kappa/N$. At perfect half-wave retardance, $\eta=1$ gives $z=0$. Conditional on $n$, the first plate flips every photon with an orientation-dependent **global** phase. Even with the genie, the two first outputs are the same ray. The optimum chronological decision stays at 50% for every number of independent packets.

For the quarter-wave plates at $N=1000$, the same phase-sign decision still takes only **11 packets with 50% interstage loss** if a known polarization phase brackets the lossy section on one route and the two routes' escape modes are matched. With escape-mode amplitude overlap 0.995 the budget becomes 791. This calculation uses only the final order readout. [Loss and erasure of the polarization record](passive-retarder-loss.md)

With a known mean orientation and independent Gaussian jitter of RMS one physical degree, every chronological reader still needs at least **913 packets** in the lossless quarter-wave example. At half-wave retardance a separate one-photon protocol cancels common motion even between successive visits. The latter comparison needs one spatial site chosen per ordinary clock slot, and gives both receivers freedom to prepare their inputs. [Jitter bounds](retarder-drift.md) · [Differential angle on a moving mount](../../03-models/relative-axis-in-motion.md)

## A single-photon test and its ordinary control

Take half-wave plates, $\epsilon=\pi/4$ and $N=1$. With ideal photon-number detection, exactly one photon arrives in one quarter of all incident packets. For that event $m=1$ and the two possible order states are orthogonal. Counting all other events as inconclusive, a single-photon path switch recovers the stable sign after four incident packets on average. Nine packets give 96.25% success with a random final guess if necessary. Single-photon switches on polarization operations have been demonstrated. For bright packets, the model requires one control that routes **all photons together**. An ordinary beamsplitter distributes photons across both routes within one packet. A bright-field implementation must demonstrate the required collective routing, temporal overlap and phase stability. [Procopio et al., optical switch](https://www.nature.com/articles/ncomms8913)

Ordinary controls set the practical boundary. At the same low-flux operating point, one quarter-wave plate before the first specimen converts the circular input to linear. The chronological product then maps the two signs onto orthogonal linear polarizations. Any nonvacuum packet identifies the sign, giving **two incident packets on average**. At high flux a coherent, control-dependent swap of the two polarizations before and after the ordinary pair also closes the scaling gap. At half-wave it reproduces the switched control on every $n$. For general $\eta$, keep the output with zero transferred photons. The two chronological branches then have amplitudes $u^n$ and $(u^*)^n$, with exactly the switched relative phase. This event has probability $1/(1+Nq)$, tending to one in the regime above. Both alternatives use the same total mean light and change the first-contact polarization resource. Independent measurements of the plate settings or a common orientation that remains stable across packets also change the comparison. The result concerns detection of a hidden differential orientation at a compulsory input port.
