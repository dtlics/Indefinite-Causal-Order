# How the mathematical model is represented in Lean

Use the [statement index](THEOREMS.md) for the 21 numbered results and the [declaration index](audit/statements.json) for their formal counterparts. Lean checks the proofs. Assessing the correspondence with the stated mathematics also requires comparing definitions and quantifiers. The main choices are collected here.

## Channels, distance and order

* **The unknown boxes.** A [`QIT.Channel`](vendor/Lean-QIT/QIT/Core/Channel.lean) is a completely positive, trace-preserving linear map on finite complex matrices. A [`QIT.State`](vendor/Lean-QIT/QIT/Core/State.lean) is positive semidefinite with trace one. In the [simulation interface](Indefinite/V2Interface.lean), `Box d` is a channel on a target of dimension $d$. A call acts as the box tensored with the identity on the simulator's memory. The simulator receives no Kraus label.
* **The two orders.** For Kraus operators $A_i,B_j$, [`switchKrausFull`](Indefinite/SimulationEdges.lean) has diagonal control blocks $B_j A_i$ and $A_i B_j$. The same indices occur on both branches. The [fixed-plus form](vendor/October/ICO/EmbeddedSwitch.lean) supplies the input control in $|+\rangle$ and has amplitude $1/\sqrt{2}$ on each order. [`switch_eq_of_representatives` and `error_eq_of_representatives`](Indefinite/V2Interface.lean) prove that the full switch and the error depend only on the two channels. [`identicalPlusError_eq`](Indefinite/V2MainTwo.lean) does the same for the fixed-plus error with identical boxes.
* **The error.** Lean-QIT uses [half the trace norm of the difference](vendor/Lean-QIT/QIT/States/TraceNorm/Distance.lean). Its [`diamondTraceDistance`](vendor/Lean-QIT/QIT/Channels/Diamond.lean) takes the supremum over all states of the input and a reference of the same dimension. This dimension is $2d$ for the full switch and $d$ for a target-only input. Both channels act as the identity on the reference. [`diamond_iff_all_references`](Indefinite/V2Interface.lean) proves that a bound in this convention is equivalent to testing every finite reference, including inputs entangled with it.

## Which strategies and budgets are optimized?

ICO's [ordinary query tree](vendor/October/ICO/BudgetQueryTree.lean) may stop, call either box, or apply a [finite instrument](vendor/October/ICO/InstrumentCompression.lean) and choose a continuation for each outcome. The sum of the unnormalized branch outputs retains the outcome probabilities. The simulator and its finite memory are chosen before the unknown channels. The memory dimension has no fixed upper bound.

A query cap bounds calls on each execution. For separate caps, the two maxima may occur on different branches. The [path-counting identities](Indefinite/V2RecordMinimumPaths.lean) and [pruning argument](Indefinite/V2RecordMinimumReachable.lean) show that restricting the caps to histories of positive probability preserves both the least total cost and the set of achievable worst-case errors.

**Theorems 1 and 2.** [`simulationQueryCost`](Indefinite/V2RecordMinimum.lean) is the least feasible natural number of queries, with value $\infty$ when no finite budget works. For $d\ge 2$ and zero error the cost is infinite. The [exact obstruction](Indefinite/ExactSimulation.lean) already applies to the same [uniform mixture of two unitaries](Indefinite/Device.lean) in both slots with fixed plus control.

For $d\ge 2$ and $0<\varepsilon\le\varepsilon_0<1/2$, [`theorem2_from_paths`](Indefinite/V2MainTwo.lean) gives an attained minimum of order $d^2/\varepsilon^{1/3}$. One positive lower constant depending only on $\varepsilon_0$ also works for target-only inputs with fixed plus control and identical channels. The [uniform-mixture strengthening](Indefinite/V2HaarCostPath.lean) assumes sufficiently large dimension. It applies to a simulator accurate for every nonempty finite list of unitaries used as an equal-weight mixture in both boxes. [Proposition 14](Indefinite/QubitCubic.lean) supplies a Bell input on two levels and a channel of Kraus rank at most two for the [bounded-dimensional argument](Indefinite/LCSmallDim.lean). At the excluded endpoint $\varepsilon=1/2$, [two calls suffice](Indefinite/V2RecordMinimum.lean).

**Theorem 3.** [`simulationMinimaxError`](Indefinite/V2RecordMinimumSeparate.lean) takes the supremum over ordered channel pairs for each eligible tree, then the infimum over trees. For $d\ge 2$ and $1\le M_A\le M_B$, [the two bounds](Indefinite/V2SepEnd.lean) are constant multiples of

$$
\min(1,d^2/M_A)\,\min(1,d^2/M_B)^2.
$$

The lower bound provides a channel pair for each eligible tree. The pair may depend on the tree. The argument requires no optimizer for the infimum.

## The upper construction

[Theorem 5](Indefinite/QueryCost.lean) uses three parallel batches $A^{\otimes m}, B^{\otimes N}, A^{\otimes m}$ in sequence, with fixed channels between stages. For $d\ge 2$ and $d^2\le m\le N$, one circuit works for every channel pair. `ThreeBatch.exists_tree` realizes its channel with caps $2m$ and $N$. The [balanced choice of batch size](Indefinite/V2MainTwo.lean) sets $m=N$ as a function of dimension and error, giving at most $70d^2/\varepsilon^{1/3}$ total calls for $0<\varepsilon<1/2$. The minimum ranges over all ordinary trees.

* [Lemma 6](Indefinite/V2QualifiedUB.lean) assumes a Hermitian idempotent on the discarded register. Its range must contain the discarded support of the ideal vector. For unit vectors $u,v$ with $(I\otimes P)u=u$, a Euclidean error $\lVert (I\otimes P)v-u\rVert\le\delta$ before discarding gives normalized trace distance at most $2\delta$ afterward.
* [Proposition 7](Indefinite/V2RecordOneA.lean) gives an exact control-one branch for $N\ge 1$ parallel calls to $B$ followed by one to $A$. The estimate on arbitrary control inputs concerns the same circuit.
* [Lemma 11](Indefinite/V2RecordSmallBudget.lean) uses a single draw shared across the tensor factors. The [trace-one density](Indefinite/V2QualifiedUB.lean) is proportional to $\det(\tau)^{4d}$ on positive semidefinite matrices in Hilbert–Schmidt volume. The [crossing estimate for Lemma 12](Indefinite/UBCrossing.lean), named `Indefinite.UB.lemma11` in Lean, allows spectator registers. [Lemma 13](Indefinite/V2FiniteWords.lean) treats finite products including the empty product.

## The lower-bound tests

**Physical boxes and flags.** [Mixed unitarity](Indefinite/TDMixedUnitaryA.lean) is a property of a channel's linear map, witnessed by a finite convex combination of unitary conjugations. An auxiliary isometry used to record a call can act differently on an incoming flag. For Lemma 15, [`exact_low_pair`](Indefinite/V2RecordPathZeroBoth.lean) identifies both wrapped channels on every input matrix. The [high-budget identity](Indefinite/V2RecordPhysical17.lean) includes a coherent wrapper and an initial split into sectors. The live sector runs the physical simulator. The [flag policies](Indefinite/V2Interface.lean) specify pass-through at zero diversion.

**Returned control.** The requested order determines the correction on the target. The [path projectors](Indefinite/V2HaarFullDefs.lean) act as the identity on the returned control. Conditioning on the correct returned value can change the score for an inaccurate simulator. The [low](Indefinite/V2HaarLowFullXorBell.lean) and [high](Indefinite/V2HaarFullXorBell.lean) Bell identities relate the two order branches to one experiment with a control XOR. The [marked score](Indefinite/V2HaarFullStarLoss.lean) and [signed score](Indefinite/V2HaarFullSigned.lean) comparisons bound the cost of intermediate restrictions on the control.

Write $n=2^k$ and take real $b$ with $m=bn^2$ an integer. The following equal-budget tests use an ambient dimension $D\ge 6n$, a query cap $q\le m$ and constants specific to each range. Accuracy here means that the error bound holds for [every pair of mixed-unitary channels](Indefinite/V2Interface.lean).

* **[Lemma 16](Indefinite/V2HaarLowFullBell.lean)** covers $1\le b\le\alpha n$. With $p=\delta/b$ and $\eta=\gamma/b$, mixed-unitary accuracy $\varepsilon\le c_0p\eta^2$ yields an order with unsigned mean at least $\kappa p/2$ and sum of two root-mean-square norms at most $2C\sqrt b$. The same witness gives the bounds before and after the XOR. The [choice of $\alpha$](Indefinite/V2HaarLowFull.lean) incorporates the dimension threshold. The [positive constant $c_0$](Indefinite/V2HaarLowFullScoreCore.lean) ensures that [including both control values](Indefinite/V2HaarLowFullScore.lean) retains at least half the guaranteed score.
* **[Lemma 17](Indefinite/V2HaarManuscript17.lean)** assumes sufficiently large $n$ and $b\ge n$. It sets $p=\delta/b^2$ and $a=\lambda/(bn)$ with [fixed constants](Indefinite/LAppLemma10.lean). The $W$ norm sum is at most $C\sqrt{pb}$. The $U$ and joint $(V,G)$ sums are each at most $Cb^{3/2}$. All three bounds hold before assuming accuracy. If $\varepsilon\le c_0/b^3$ is an accuracy guarantee, the marked score is at least $p/2$.

Each slot in Lemma 17 records a blank or a pair of directions. The [reference measure](Indefinite/V2HaarFullJointLaw.lean) counts sampling masks and integrates directions using [Haar measure](vendor/Lean-QIT/QIT/Symmetry/UnitaryTwirl.lean). The physical outcome law weights it by the squared Kraus amplitude. The compressed operator already contains the amplitudes, so its integral uses the reference measure directly. A [joint limit](Indefinite/V2HaarFullTransfer.lean) treats all three observables and four derivative coefficients on the same record. The equality `tests_on_records` connects this integral to [`Full.lemma17`](Indefinite/V2HaarFullLemma17.lean), the form used by the [phase estimate](Indefinite/V2HaarPhasePath.lean).

[Lemma 8](Indefinite/V2HaarPauliWitnessFullHigh.lean) selects a physical mixed-unitary family with a centered signed test. Its [hypotheses](Indefinite/V2HaarPauliWitnessFullBound.lean) require $D\ge 6n$, sufficiently large $n$, and sufficiently small $\varepsilon(\max(q,n^2)/n^2)^3$ under the mixed-unitary promise. The [Pauli coordinates](Indefinite/V2HaarPauliWitness.lean) require coefficients independent of the two Haar return gates. The [expansion](Indefinite/V2HaarPauliWitnessAction.lean) uses the same coefficients in the statistic and its derivative.

For boxes of dimension $d_0$, [Lemma 18](Indefinite/V2QualifiedUB.lean) gives a selector on exactly $2d_0$ levels in `selector_unified_exact`. The one-query tree, encoder and decoder are fixed before the boxes. The selector preserves mixed unitarity, and the switch of the selector with itself at fixed plus control recovers the full switch after encoding and decoding. The channel-level version `selector_unified_channel` allows padding to any $d\ge 2d_0$ for $d_0>0$.

The equal-budget high-range test samples both input lists and pools the output directions. The [unequal-budget test](Indefinite/V2HaarFullPhysicalOrder.lean) marks the longer physical list $B$. The inverse on the shorter list uses earlier unsampled ordinary $A$ inputs. [Proposition 9](Indefinite/V2FixedMixed.lean) uses a separate [inverse estimate for fixed-error weights](Indefinite/LAppFixedWeights.lean).

## Measurement experiments

For $d\ge 2$ and $0<p\le 1$, the device in [Theorem 4](Indefinite/V2QualifiedHM.lean) applies $(1-p)\,\mathrm{id}+p\Delta_U$, where $\Delta_U$ is dephasing in the basis $U$. The first experiment uses one unknown basis throughout. The second draws an independent Haar basis at each call. By [multilinearity](Indefinite/NoiseExtras.lean) its average output equals the output from inserting the [average channel](Indefinite/NoiseModels.lean) $(1-p)\,\mathrm{id}+p(\mathrm{id}+d\Omega)/(d+1)$ at each slot, where $\Omega$ is complete depolarization.

In [Lemma 10](Indefinite/V2HaarHiddenHaar.lean) the first experiment draws one common Haar basis and averages the final state **before** taking the distance. For $q^2/d\le 1/10000$, [Lemma 19](Indefinite/V2QualifiedHM.lean) controls a recorded measurement in Haar $L^2$. The [column-dependent representatives](Indefinite/V2RecordColumnRepresentative.lean) agree with the corresponding functions almost everywhere.

Switching two blocks of $m_1$ and $m_2$ consecutive calls costs $m_1+m_2$ physical calls. For success probability at least $2/3$ on every fixed basis and on the averaged fresh experiment, the [least block-switch budget](Indefinite/V2SwitchTree.lean) lies between $1/(3p)$ and $48/p$. The explicit test uses up to 12 trials of two blocks of [length $\lceil 1/p\rceil$](Indefinite/BlockTest.lean) each. It accepts every fixed basis with probability one and the fresh experiment with average probability below $1/3$. The [ordinary lower bound](Indefinite/OrdinaryLowerBound.lean) is $\Omega(\sqrt d/p)$.

[`QueryProcess`](Indefinite/ProcessBound.lean) assumes a multilinear output with positive semidefinite, trace-one values on tuples of channels. For two devices, [`PairLaw`](Indefinite/V2Interface.lean) specifies a multilinear map with nonnegative normalized classical outputs and [`PairSwitchTree`](Indefinite/V2RecordPairTrees.lean) specifies adaptive routing of each call.

[Corollary 20](Indefinite/V2RecordPairTreesResult.lean) treats [mutual eigenspace disturbance](Indefinite/TDEstimationLowerBound.lean) (MED) and [its square](Indefinite/Visibility.lean) (MED²) for two fixed unknown bases. For $d\ge 2$, $0<p\le 1$ and $0<\eta<1/2$, the [separation condition](Indefinite/V2Interface.lean) is $2\eta<1-1/d$ for MED² and $2\eta<\sqrt{1-1/d}$ for MED.

[Proposition 21](Indefinite/V2RecordVisibility.lean) averages MED² over independent draws from the two basis laws. The promise of zero versus at least $1/4$ concerns the underlying measurements. The tree receives noisy devices.

## Scope and verification

All quantum registers are finite-dimensional. Continuous Haar observations enter the analysis. The ordinary simulator has finite branching. The process bounds use the laws in the stated types. The characterization of all extensibly causally separable processes lies outside these proofs.

The [definition checks](Checks/Alignment.lean), [dependency checks](Checks/Paths.lean) and [proof paths](Checks/Lineage.lean) examine elaborated declarations, including proof bodies. They check which constructions the bounds actually use. See the [verification instructions](README.md) to reproduce the checks.
