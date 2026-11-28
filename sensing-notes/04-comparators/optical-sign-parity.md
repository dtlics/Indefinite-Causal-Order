# Reading the parity of independent optical commutation signs

A Sagnac quantum switch can read whether two programmed polarization rotations commute or anticommute. If ten independently programmed pairs each accept one visit to each gate, the best ordinary receiver's probability of correctly reporting the product of the ten signs is **at most 55.915%**. This bound includes joint measurements, quantum memory, interleaved visits and choosing the first gate of each pair using earlier classical records. An ideal switch reads all ten signs. The published optical experiment measured one pair at a time and reports **99.639%** single-pair success after correcting for detector efficiencies. Its public records do not establish an unconditional ten-pair experimental advantage. [Strömberg et al., Sagnac switch experiment](https://doi.org/10.1103/PhysRevLett.131.060803) · [Public records and independent audit](optical-sign-data/offline-audit.md)

## Task and allowed interactions

Each site draws independently and uniformly from the experiment's 52 ordered pairs of qubit gates with \(UV=sVU,\ s\in\{+1,-1\}\). There are 28 commuting and 24 anticommuting pairs, so \(\mathbb E s=1/13\). The ten possible single gates are \(I,X,Y,Z,(X\pm Y)/\sqrt 2,(X\pm Z)/\sqrt 2,(Y\pm Z)/\sqrt 2\), up to global phases. The receiver sees the polarization channels but has no gate-setting register. It can bring quantum memory, change probe state, choose when to query a site and interleave its calls, subject to a single opening per gate and a classical choice of their order. Coherent external bypasses that expose a gate's implementation-dependent global phase, reading its control settings and repeat visits supply additional ports.

The sign is an out-of-time-order correlator of the programmed rotations. The product of site signs is also the commutator of the two product rotations \(\bigotimes_i U_i,\bigotimes_i V_i\). One implementation prepares separate order qubits, measures them at each site and multiplies their classical signs. Ten independent draws cost ten pairs and twenty gate visits in each complete trial. Multiple visits to a single pair, or ten measurements at settings selected together to impose a parity, define different experiments. This is a measurement of a programmed optical invariant. It supplies an accessible benchmark for commutator sensing, with no model of black-hole dynamics or unknown field transduction.

## Why the bound survives interleaved, adaptive receivers

For a known entry orientation \(o\), write \(W_g\) for the tensor product of the two unnormalized unitary channel Choi operators in compatible wire order. The signed one-site operator is \(X^o=\sum_g p_g s_g W_g\). A rational certificate gives a positive deterministic two-turn process \(R^o\) satisfying

$$
-b R^o\preceq X^o\preceq b R^o,\qquad b=40389/50000=0.80778.
$$

Concretely, write \(Y=bR^o\) with the legs in temporal order. Its marginals obey \(\operatorname{Tr}_4Y=T\otimes I_3,\ \operatorname{Tr}_2T=bI_1\). The standard-library verifier constructs the signed ensemble from the ten gates, checks both matrix inequalities by exact rational elimination, and checks both causal marginals. Exchanging the gate labels leaves the prior invariant and supplies the opposite orientation. The same script separately certifies \(b=0.81958\) if the signs are drawn equally often and the gates are uniform within each sign. [Certificate verifier](optical-sign-data/verify_optical_dual.py) · [Rational certificates](optical-sign-data/dual_certificates.json) · [Gutoski, strategy norm, Theorem 3](https://arxiv.org/abs/1008.4636)

Let \(R^o_\pm=(R^o\pm X^o/b)/2\). The two operators are positive and sum to the normalized \(R^o\), so they are the two outcomes of a physical instrument with a private output flag. Equivalently, one can purify the normalized process and measure its retained environment after both visits. In particular \(X^o=b(R^o_+-R^o_-)\).

For a fixed complete classical history of the ordinary receiver, its succession of wires and the first gate visited at each site are fixed. Multilinearity of the resulting branch probability in the \(m\) site operators allows substitution of the above signed decomposition separately at each site. Expanding gives \(b^m\) times a signed sum of joint probabilities for the \(m\) hidden flags and the receiver outcome. These probabilities are nonnegative even for a joint receiver with quantum memory. To verify their normalization as the history varies, run an ordinary experiment that selects the corresponding normalized \(R^o\) online, precisely when the first port of that site is requested. It depends only on the chosen first port. Keep each flag private, so every branch continuation uses the receiver's original adaptive rule. Summing the expanded probabilities across all histories and all hidden flags is one by physical normalization of this experiment. The final guess and the product of hidden flags both have absolute value at most one. Therefore

$$
\left|\mathbb E\!\left[\hat s\prod_{i=1}^m s_i\right]\right|\le b^m,
\qquad
p_{\rm ordinary}\le\frac{1+b^m}{2}.
$$

Counting receiver branches *before* applying the signed bound is important: a bound on the success conditioned on the final scheduling choice does not itself control the resulting postselection. The proof above sums the probabilities of a single normalized replacement experiment. Independence of the physical gate settings across sites gives the product signed functional in the first place.

## What a ten-site experiment must measure

The published corrected one-site success corresponds to a nominal bias \(b_{\rm click}=0.99278\). If ten independent sites each attained that bias on every scored trial, their parity success would be **96.5051%**. This is a projection. Independent single-site errors are sufficient; a shared drift, correlated interferometer failures or shared gate programming calls for a direct joint measurement of parity success.

For a per-herald experiment, register every launch, its two calibrated gate settings and every detector bit. Resolve multiple clicks with a predetermined rule, and initially assign a fair random sign to an empty trial. Write \(r_{g,+},r_{g,-}\) for the per-launch probabilities that the rule outputs a detected plus or minus sign at setting \(g\). The actual site bias is

$$
b_{\rm raw}=\frac1{52}\sum_g s_g(r_{g,+}-r_{g,-}).
$$

For independent identically prepared sites the ten-site parity success is \((1+b_{\rm raw}^{10})/2\), including every empty trial. If erasure is genuinely independent of settings with common survival \(\eta\), then \(b_{\rm raw}=\eta(2p_{\rm click}-1)\). At the published nominal value, surpassing the certified ordinary bound requires \(\eta>0.813655\). Guessing the more frequent positive sign on empty trials instead gives \(b_{\rm raw}=\eta b_{\rm click}+(1-\eta)/13\), with threshold \(\eta>0.798004\). These sufficient thresholds are conditional on the stated loss model and the accepted uncorrected success. Comparison to a lossless ordinary receiver is conservative.

Across all 312 publicly archived setting/run rows, the two port trigger counters match on each row. The average ratio of summed coincidences to that trigger entry is **3.83%** for file H and **5.74%** for file P. The archive lacks per-herald event identities and multiple-click masks; 311 summed coincidence entries in one channel are nonintegral. These aggregate ratios cannot establish the unconditional trial bias in the equation above. A new measurement with a launch-level ledger would settle the raw-photon comparison. [Data archive](https://doi.org/10.5281/zenodo.8171117) · [Audit and reproducible counting rules](optical-sign-data/offline-audit.md) · [Raw-data checker](optical-sign-data/audit_optical_counts.py)
