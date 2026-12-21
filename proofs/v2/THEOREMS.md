# From the paper to Lean

The numbering follows the December 2026 manuscript of *Infinite or indefinite*. Some earlier files use a different numbering scheme in comments or declaration names. This index gives the manuscript label and the matching source range for each result. One mathematical statement can require several Lean declarations. The main link in each row opens a starting point for the proof.

[Model and assumptions](ALIGNMENT.md) · [Library definitions](LIBRARIES.md) · [Lean index](Paper.lean) · [Verification](README.md#verification) · [Machine-readable types and locations](audit/statements.json)

| Result | Topic | Lean source |
| --- | --- | --- |
| [Theorem 1](#entry-1) | Exact simulation of a two-unitary mixture | [`simulationQueryCost_zero`](Indefinite/V2RecordMinimum.lean#L80-L84) |
| [Theorem 2](#entry-2) | Approximate simulation and identical oracles | [`theorem2_from_paths`](Indefinite/V2MainTwo.lean#L125-L152) |
| [Theorem 3](#entry-3) | Minimax error for two separate budgets | [`simulationMinimaxError_bounds_from_paths`](Indefinite/V2SepEnd.lean#L162-L170) |
| [Theorem 4](#entry-4) | Fixed dephasing versus a fresh basis | [`theorem4_v2`](Indefinite/V2QualifiedHM.lean#L2291-L2333) |
| [Theorem 5](#entry-5) | The three-batch circuit | [`three_batch_simulation`](Indefinite/QueryCost.lean#L162-L177) |
| [Lemma 6](#entry-6) | The discarded orthogonal remainder | [`orthogonal_discarded_remainder`](Indefinite/V2QualifiedUB.lean#L375-L401) |
| [Proposition 7](#entry-7) | One A call and an exact branch | [`oneA_exact_branch`](Indefinite/V2RecordOneA.lean#L54-L70) |
| [Lemma 8](#entry-8) | A backward test under the mixed-unitary promise | [`backward_mixed_full_pauli`](Indefinite/V2HaarPauliWitnessFullHigh.lean#L35-L40) |
| [Proposition 9](#entry-9) | Fixed-error lower bound for mixtures | [`fixed_mixed_lower_bound`](Indefinite/V2FixedMixed.lean#L555-L563) |
| [Lemma 10](#entry-10) | One hidden measurement basis across calls | [`hidden_measurement_haar`](Indefinite/V2HaarHiddenHaar.lean#L44-L65) |
| [Lemma 11](#entry-11) | The trace-one distribution and clipped moments | [`wishart_traceOne_clipped_moments_uniform`](Indefinite/V2RecordSmallBudget.lean#L27-L59) |
| [Lemma 12](#entry-12) | The crossing estimate with spectator registers | [`lemma11`](Indefinite/UBCrossing.lean#L670-L696) |
| [Lemma 13](#entry-13) | Finite products of crossing operators | [`twoProgOf_finite_word_bounds`](Indefinite/V2FiniteWords.lean#L82-L94) |
| [Proposition 14](#entry-14) | A fixed Bell input for rank at most two | [`qubit_cubic_lower_bound`](Indefinite/QubitCubic.lean#L33-L51) |
| [Lemma 15](#entry-15) | The mixed-unitary family and incoming flags | [`exact_low_pair`](Indefinite/V2RecordPathZeroBoth.lean#L32-L51) |
| [Lemma 16](#entry-16) | A weighted test on ordered call pairs | [`lemma16_bell`](Indefinite/V2HaarLowFullBell.lean#L100-L111) |
| [Lemma 17](#entry-17) | The sampled mark score and three variations | [`lemma17_records`](Indefinite/V2HaarManuscript17.lean#L32-L87) |
| [Lemma 18](#entry-18) | Identical-box reduction with fixed control | [`selector_unified_exact`](Indefinite/V2QualifiedUB.lean#L2636-L2667) |
| [Lemma 19](#entry-19) | One recorded measurement in Haar L² | [`one_recorded_measurement_L2`](Indefinite/V2QualifiedHM.lean#L1419-L1525) |
| [Corollary 20](#entry-20) | Estimating disturbance with two devices | [`corollary20`](Indefinite/V2RecordPairTreesResult.lean#L55-L72) |
| [Proposition 21](#entry-21) | An ordinary test of measurement mixtures | [`proposition21`](Indefinite/V2RecordVisibility.lean#L61-L111) |

<a id="entry-1"></a>

## Theorem 1 · Exact simulation of a two-unitary mixture

`thm:exact-simulation` · [`Indefinite.V2.simulationQueryCost_zero`](Indefinite/V2RecordMinimum.lean#L80-L84)

For every d ≥ 2 and finite adaptive tree, the counterexample can use the same channel in both slots with two unitary Kraus factors of weight 1/2. The target-input version supplies control `|+⟩`. The channel-input version has positive half-diamond error, so the minimum query cost in the extended naturals is ∞ at error zero. The arbitrary finite memory and the tree precede the counterexample.

Ordinary circuits are finite adaptive query trees of arbitrary finite memory. The external process characterization cited in the introduction is outside these statements.

<details>
<summary>Supporting declarations (10)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.exact_simulation`](Indefinite/ExactSimulation.lean#L279-L304) | theorem |
| [`Indefinite.TD.no_zero_error_full`](Indefinite/TDWrappers.lean#L135-L147) | theorem |
| [`Indefinite.V2.simulationQueryCost`](Indefinite/V2RecordMinimum.lean#L26-L29) | def |
| [`Indefinite.V2.simulationFeasible`](Indefinite/V2RecordMinimum.lean#L21-L24) | def |
| [`Indefinite.V2.simulationQueryCost_eq_top_iff`](Indefinite/V2RecordMinimum.lean#L76-L78) | theorem |
| [`Indefinite.V2.simulation_all_channels_iff`](Indefinite/V2RecordMinimum.lean#L33-L46) | theorem |
| [`Indefinite.mixKraus`](Indefinite/Device.lean#L60-L63) | def |
| [`Indefinite.mixKraus_mem_unitaryGroup`](Indefinite/Device.lean#L323-L345) | theorem |
| [`Indefinite.plusSwitchChannel`](Indefinite/SimulationEdges.lean#L162-L169) | def |
| [`Indefinite.TD.no_bounded_circuit_full`](Indefinite/TDWrappers.lean#L101-L133) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-2"></a>

## Theorem 2 · Approximate simulation and identical oracles

`thm:simulation-summary` · [`Indefinite.V2.theorem2_from_paths`](Indefinite/V2MainTwo.lean#L125-L152)

For every 0 < ε₀ < 1/2 and d ≥ 2, one lower constant works for all 0 < ε ≤ ε₀. The theorem gives the attained least query count and the same lower bound for a target-only simulator with identical boxes and control `|+⟩`. The lower bound uses the path-only mixed-unitary tests in large dimensions and the rank-two Bell obstruction below the threshold. The upper bound exhibits a fixed A, B, A schedule and an adaptive tree realizing exactly its channel on every pair of Kraus families. The three equal batches use at most 70 $d^2/\varepsilon^{1/3}$ calls. The same minimum results if caps are enforced only on reachable histories.

The minimum covers every d ≥ 2. The additional strengthening to identical uniform mixtures has a large-dimension threshold and allows arbitrary positive list lengths.

<details>
<summary>Supporting declarations (36)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.identical_all_from_paths`](Indefinite/V2MainTwo.lean#L63-L87) | theorem |
| [`Indefinite.V2.identicalPlusError`](Indefinite/V2MainTwo.lean#L24-L27) | def |
| [`Indefinite.V2.identicalPlusError_eq`](Indefinite/V2MainTwo.lean#L29-L38) | theorem |
| [`Indefinite.V2.identicalPlusError_le_iff`](Indefinite/V2MainTwo.lean#L40-L52) | theorem |
| [`Indefinite.V2.ThreeBatchAt`](Indefinite/V2MainTwo.lean#L89-L100) | def |
| [`Indefinite.V2.threeBatchAt_explicit`](Indefinite/V2MainTwo.lean#L108-L123) | theorem |
| [`Indefinite.V2.simulationQueryCost_bounds`](Indefinite/V2RecordMinimum.lean#L111-L125) | theorem |
| [`Indefinite.V2.identical_from_path_tests`](Indefinite/V2HaarCostPath.lean#L51-L60) | theorem |
| [`Indefinite.V2.simulation_lower_bound_plus_uniform`](Indefinite/V2Identical.lean#L12-L23) | theorem |
| [`Indefinite.V2.identicalPlusError_le`](Indefinite/V2MainTwo.lean#L54-L59) | theorem |
| [`Indefinite.V2.ThreeBatchAt.feasible`](Indefinite/V2MainTwo.lean#L102-L106) | theorem |
| [`Indefinite.V2.simulationQueryCost_minimum`](Indefinite/V2RecordMinimum.lean#L58-L64) | theorem |
| [`Indefinite.V2.simulationQueryCost_half`](Indefinite/V2RecordMinimum.lean#L86-L93) | theorem |
| [`Indefinite.V2.simulationQueryCost_finite`](Indefinite/V2RecordMinimum.lean#L102-L109) | theorem |
| [`Indefinite.V2.simulationQueryCost_le_iff`](Indefinite/V2RecordMinimum.lean#L66-L74) | theorem |
| [`Indefinite.V2.simulationFeasible_upper`](Indefinite/V2RecordMinimum.lean#L95-L100) | theorem |
| [`Indefinite.V2.simulationQueryCost_le_iff_paths`](Indefinite/V2RecordMinimumPaths.lean#L95-L111) | theorem |
| [`Indefinite.V2.simulationQueryCost_path_attained`](Indefinite/V2RecordMinimumPaths.lean#L113-L132) | theorem |
| [`Indefinite.V2.recost_of_path_lengths`](Indefinite/V2RecordMinimumPaths.lean#L24-L53) | theorem |
| [`Indefinite.V2.simulationQueryCost_le_iff_reachable`](Indefinite/V2RecordMinimumReachable.lean#L169-L185) | theorem |
| [`Indefinite.V2.ReachableWord`](Indefinite/V2RecordMinimumReachable.lean#L28-L42) | inductive |
| [`Indefinite.V2.prune_forbidden_queries`](Indefinite/V2RecordMinimumReachable.lean#L69-L132) | theorem |
| [`Indefinite.V2.restrict_paths_on_promise`](Indefinite/V2RecordMinimumReachable.lean#L144-L167) | theorem |
| [`Indefinite.V2.mixed_from_path_tests`](Indefinite/V2HaarCostPath.lean#L31-L38) | theorem |
| [`Indefinite.V2.uniform_from_path_tests`](Indefinite/V2HaarCostPath.lean#L40-L49) | theorem |
| [`Indefinite.simulation_upper_bound`](Indefinite/QueryCost.lean#L48-L58) | theorem |
| [`Indefinite.simulation_lower_bound`](Indefinite/QueryCost.lean#L60-L71) | theorem |
| [`Indefinite.simulation_lower_bound_plus`](Indefinite/QueryCost.lean#L73-L85) | theorem |
| [`Indefinite.UB.simulation_upper_bound_explicit`](Indefinite/UBTheorems.lean#L245-L260) | theorem |
| [`Indefinite.UB.UBTheoremsAux.equal_batch_param`](Indefinite/UBTheorems.lean#L150-L241) | theorem |
| [`Indefinite.V2.diamond_iff_all_references`](Indefinite/V2Interface.lean#L127-L151) | theorem |
| [`Indefinite.V2.promise_iff`](Indefinite/V2Interface.lean#L199-L219) | theorem |
| [`Indefinite.V2.simulation_lower_bound_mixed`](Indefinite/V2MixedBounds.lean#L238-L291) | theorem |
| [`Indefinite.V2.simulation_lower_bound_uniform`](Indefinite/V2MixedBounds.lean#L293-L307) | theorem |
| [`Indefinite.V2.accurateOn_reduceTreeGen_of_uniform`](Indefinite/V2IdenticalSelector.lean#L21-L37) | theorem |
| [`Indefinite.V2.simulation_lower_bound_plus_uniform_of_mixed`](Indefinite/V2IdenticalSelector.lean#L39-L69) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-3"></a>

## Theorem 3 · Minimax error for two separate budgets

`thm:separate` · [`Indefinite.V2.simulationMinimaxError_bounds_from_paths`](Indefinite/V2SepEnd.lean#L162-L170)

The objective is the infimum over eligible trees of the supremum of the half-diamond error over channel pairs. For $1\le M_A\le M_B$, the two-sided rate is $\min(1,d^2/M_A)\min(1,d^2/M_B)^2$ with absolute constants. Every eligible tree admits an actual pair of channels witnessing the lower bound. The proof combines the two-budget path-only Bell response with the unequal Haar test and its short-list inverse. The small-dimension argument is separate. The two caps can peak on different branches. Pruning impossible histories leaves achievable errors unchanged.

The witness pair may depend on the tree. Taking an infimum over simulators does not assume its attainment.

<details>
<summary>Supporting declarations (40)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.separate_channels_lower_from_paths`](Indefinite/V2SepEnd.lean#L153-L160) | theorem |
| [`Indefinite.V2.separate_budgets_lower_from_paths`](Indefinite/V2SepEnd.lean#L140-L151) | theorem |
| [`Indefinite.V2.separateLarge_from_paths`](Indefinite/V2SepEnd.lean#L136-L138) | theorem |
| [`Indefinite.V2.regime_high_sep_from_paths`](Indefinite/V2SepHigh.lean#L109-L129) | theorem |
| [`Indefinite.V2.regime_low_sep_from_paths`](Indefinite/V2SepLow.lean#L105-L115) | theorem |
| [`Indefinite.V2.simulationMinimaxError_bounds`](Indefinite/V2RecordMinimumSeparate.lean#L95-L118) | theorem |
| [`Indefinite.V2.separateBudgetErrors_iff_reachable`](Indefinite/V2RecordMinimumReachable.lean#L187-L209) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_relabel`](Indefinite/V2HaarFullPhysicalOrder.lean#L79-L108) | theorem |
| [`Indefinite.V2.PathSeparate.large`](Indefinite/V2SepEnd.lean#L47-L78) | theorem |
| [`Indefinite.V2.PathSeparate.channels`](Indefinite/V2SepEnd.lean#L101-L108) | theorem |
| [`Indefinite.V2.PathSeparate.minimax`](Indefinite/V2SepEnd.lean#L110-L132) | theorem |
| [`Indefinite.V2.PathSeparate.Low`](Indefinite/V2SepEnd.lean#L26-L34) | def |
| [`Indefinite.V2.PathSeparate.High`](Indefinite/V2SepEnd.lean#L36-L45) | def |
| [`Indefinite.V2.PathSeparate.Lower`](Indefinite/V2SepEnd.lean#L80-L90) | def |
| [`Indefinite.V2.PathSeparate.ChannelLower`](Indefinite/V2SepEnd.lean#L92-L99) | def |
| [`Indefinite.V2.regime_low_sep_from_paths_of_error`](Indefinite/V2SepLow.lean#L82-L103) | theorem |
| [`Indefinite.V2.unequal_bound_from_paths`](Indefinite/V2SepHigh.lean#L86-L107) | theorem |
| [`Indefinite.V2.unequal_path_score_loss`](Indefinite/V2SepHigh.lean#L28-L40) | theorem |
| [`Indefinite.V2.unequal_path_response_bound`](Indefinite/V2SepHigh.lean#L42-L84) | theorem |
| [`Indefinite.V2.simulationMinimaxError`](Indefinite/V2RecordMinimumSeparate.lean#L61-L63) | def |
| [`Indefinite.V2.simulationWorstCaseError`](Indefinite/V2RecordMinimumSeparate.lean#L19-L21) | def |
| [`Indefinite.V2.simulationWorstCaseError_le_iff`](Indefinite/V2RecordMinimumSeparate.lean#L31-L39) | theorem |
| [`Indefinite.V2.separateBudgetErrors`](Indefinite/V2RecordMinimumSeparate.lean#L55-L59) | def |
| [`Indefinite.V2.le_simulationMinimaxError_iff`](Indefinite/V2RecordMinimumSeparate.lean#L83-L93) | theorem |
| [`Indefinite.V2.boxCalls_le_iff_paths`](Indefinite/V2RecordMinimumPaths.lean#L55-L89) | theorem |
| [`Indefinite.LApp.Haar.Unequal.bound`](Indefinite/V2HaarUnequalResponse.lean#L47-L69) | theorem |
| [`Indefinite.LApp.Haar.Unequal.bound_relabel`](Indefinite/V2HaarUnequalResponse.lean#L71-L80) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit`](Indefinite/V2HaarFullUnequal.lean#L102-L123) | theorem |
| [`Indefinite.LApp.Haar.Unequal.short_measurement_support`](Indefinite/V2HaarUnequalPhysical.lean#L100-L121) | theorem |
| [`Indefinite.LApp.Haar.Unequal.short_ordinary_factors`](Indefinite/V2HaarUnequalPhysical.lean#L123-L146) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.order_slots_relabel`](Indefinite/V2HaarFullPhysicalOrder.lean#L34-L43) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.marked_factors_relabel`](Indefinite/V2HaarFullPhysicalOrder.lean#L45-L52) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.ordinary_factors_relabel`](Indefinite/V2HaarFullPhysicalOrder.lean#L54-L75) | theorem |
| [`Indefinite.boxCalls`](Indefinite/QueryCost.lean#L29-L36) | def |
| [`Indefinite.simulationError`](Indefinite/QueryCost.lean#L38-L46) | def |
| [`Indefinite.separate_budgets_upper`](Indefinite/QueryCost.lean#L193-L204) | theorem |
| [`Indefinite.separate_budgets_lower`](Indefinite/QueryCost.lean#L206-L217) | theorem |
| [`Indefinite.UB.separate_budgets_upper'`](Indefinite/UBTheorems.lean#L430-L448) | theorem |
| [`Indefinite.V2.separate_budgets_lower_mixed`](Indefinite/V2MixedBounds.lean#L485-L518) | theorem |
| [`Indefinite.V2.separate_budgets_lower_uniform`](Indefinite/V2MixedBounds.lean#L520-L555) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-4"></a>

## Theorem 4 · Fixed dephasing versus a fresh basis

`thm:c6` · [`Indefinite.V2.theorem4_v2`](Indefinite/V2QualifiedHM.lean#L2291-L2333)

Each slot applies (1−p) id + p Δ_U. Independent Haar draws average to (1−p) id + p (id + d Ω)/(d+1), where Ω is complete depolarization. With 12 trials of two switched blocks of ⌈1/p⌉ calls the test accepts every fixed basis with probability 1 and the fresh model with probability below 1/3 averaged over its independent Haar draws, using at most 48/p calls. The explicit tree restarts after a plus outcome and stops at the first minus. Its acceptance probability equals the all-plus event for any complete Kraus family. The least feasible tree budget lies between 1/(3p) and 48/p. Adaptive block-switch trees embed with their call budget preserved, giving q ≥ 1/(3p). Ordinary adaptive trees require q ≥ c√d/p for an absolute c > 0. The additional binary-output sampling consequence for p = 1 is also checked for every fixed total-variation tolerance ξ < 1/4 and all sufficiently large dimensions.

The upper strategy uses bare blocks of consecutive channel calls. The process lower bound assumes the stated positivity, normalization and multilinearity laws.

<details>
<summary>Supporting declarations (23)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.blockSwitchTree_min_call_bounds`](Indefinite/V2SwitchTree.lean#L222-L239) | theorem |
| [`Indefinite.ordinary_lower_bound`](Indefinite/OrdinaryLowerBound.lean#L29-L46) | theorem |
| [`Indefinite.V2.control_bit_sampler_lower_bound`](Indefinite/V2HaarBinarySampler.lean#L144-L173) | theorem |
| [`Indefinite.V2.SamplesControlBit`](Indefinite/V2HaarBinarySampler.lean#L60-L66) | def |
| [`Indefinite.V2.binaryControlTV`](Indefinite/V2HaarBinarySampler.lean#L28-L32) | def |
| [`Indefinite.V2.binaryControlTV_eq_abs_minus`](Indefinite/V2HaarBinarySampler.lean#L34-L56) | theorem |
| [`Indefinite.V2.samplerMinusGap`](Indefinite/V2HaarBinarySampler.lean#L81-L84) | def |
| [`Indefinite.V2.control_bit_sampler_gap`](Indefinite/V2HaarBinarySampler.lean#L97-L124) | theorem |
| [`Indefinite.V2.control_bit_sampler_comparison`](Indefinite/V2HaarBinarySampler.lean#L126-L142) | theorem |
| [`Indefinite.promiseDephasing`](Indefinite/NoiseModels.lean#L302-L304) | def |
| [`Indefinite.promiseDepolarizing`](Indefinite/NoiseModels.lean#L306-L308) | def |
| [`Indefinite.process_fresh_basis`](Indefinite/NoiseExtras.lean#L350-L386) | theorem |
| [`Indefinite.allPlusProbability`](Indefinite/BlockTest.lean#L352-L359) | def |
| [`Indefinite.switch_test`](Indefinite/BlockTest.lean#L391-L427) | theorem |
| [`Indefinite.blockTrialProcess`](Indefinite/ProcessBound.lean#L389-L396) | def |
| [`Indefinite.switch_test_is_process`](Indefinite/NoiseExtras.lean#L204-L232) | theorem |
| [`Indefinite.V2.block_switch_query_cost`](Indefinite/V2QualifiedHM.lean#L2239-L2289) | theorem |
| [`Indefinite.V2.BlockSwitchTree`](Indefinite/V2QualifiedHM.lean#L1863-L1883) | inductive |
| [`Indefinite.V2.blockSwitchTree_switch_lower_bound_fresh`](Indefinite/V2QualifiedHM.lean#L2212-L2235) | theorem |
| [`Indefinite.V2.switchTrialTree`](Indefinite/V2SwitchTree.lean#L130-L134) | def |
| [`Indefinite.V2.switchTrialTree_accept`](Indefinite/V2SwitchTree.lean#L137-L153) | theorem |
| [`Indefinite.V2.blockSwitchTree_switch_upper_bound`](Indefinite/V2SwitchTree.lean#L156-L207) | theorem |
| [`Indefinite.V2.blockSwitchDistinguishes`](Indefinite/V2SwitchTree.lean#L209-L219) | def |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-5"></a>

## Theorem 5 · The three-batch circuit

`thm:ub-three-batch` · [`Indefinite.three_batch_simulation`](Indefinite/QueryCost.lean#L162-L177)

The same circuit works for all channel pairs. Its three oracle stages are tensor powers $A^{\otimes m}$, $B^{\otimes N}$ and $A^{\otimes m}$, each acting trivially on its workspace. The tree implementation preserves the channel with budget 2m+N. For d² ≤ m ≤ N the half-diamond error is at most 10⁴(d²/m)(d²/N)². Taking m = N with the proved ceiling choice yields the stated total-cost bound.

The ordered tensor-power channel is explicit. Its implementation also satisfies the resource caps as an adaptive tree.

<details>
<summary>Supporting declarations (7)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.ThreeBatch.exists_tree`](Indefinite/QueryCost.lean#L179-L189) | theorem |
| [`Indefinite.piKraus`](Indefinite/QueryCost.lean#L112-L115) | def |
| [`Indefinite.batch`](Indefinite/QueryCost.lean#L127-L132) | def |
| [`Indefinite.ThreeBatch`](Indefinite/QueryCost.lean#L134-L149) | inductive |
| [`Indefinite.ThreeBatch.channel`](Indefinite/QueryCost.lean#L154-L160) | def |
| [`Indefinite.UB.three_batch_exists`](Indefinite/UBThreeBatchTheorem.lean#L227-L247) | theorem |
| [`Indefinite.UB.UBTheoremsAux.equal_batch_param`](Indefinite/UBTheorems.lean#L150-L241) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-6"></a>

## Lemma 6 · The discarded orthogonal remainder

`lem:orth-rem` · [`Indefinite.V2.orthogonal_discarded_remainder`](Indefinite/V2QualifiedUB.lean#L375-L401)

The projector on the discarded register can be any Hermitian idempotent. The support condition is (I ⊗ P)u = u and the premise bounds the Euclidean norm of (I ⊗ P)v − u. For both unit vectors the reduced-state normalized trace distance is at most 2δ. Unitary covariance on the discarded register is also explicit.

The distance is half the trace norm, and the Euclidean norm is taken before discarding the auxiliary register.

<details>
<summary>Supporting declarations (2)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.orthogonal_discarded_remainder_state`](Indefinite/V2QualifiedUB.lean#L421-L432) | theorem |
| [`Indefinite.V2.orthogonal_discarded_remainder_unitary_covariant`](Indefinite/V2QualifiedUB.lean#L434-L492) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-7"></a>

## Proposition 7 · One A call and an exact branch

`prop:one-A` · [`Indefinite.UB.oneA_exact_branch`](Indefinite/V2RecordOneA.lean#L54-L70)

The fixed channel calls B in parallel N times and then A once. The control-one branch equals the channel B followed by A on every input, including an entangled reference by channel equality. Its Kraus blocks are proportional to A_i B_j with squared coefficients summing to one. This same circuit has full half-diamond error at most (25/3)(d²/N)² for every positive N and a tree implementation within the stated budgets.

The branch identity uses a channel equality. It is independent of the Kraus representatives.

<details>
<summary>Supporting declarations (10)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.UB.oneA_exact_branch_map`](Indefinite/V2RecordOneA.lean#L29-L52) | theorem |
| [`Indefinite.UB.oneACircuitChannel`](Indefinite/UBOneAA.lean#L468-L476) | def |
| [`Indefinite.UB.oneA_map`](Indefinite/UBOneAA.lean#L514-L552) | theorem |
| [`Indefinite.UB.oneA_ctrl`](Indefinite/UBOneAA.lean#L554-L561) | theorem |
| [`Indefinite.UB.oneA_route_one_pt`](Indefinite/UBOneA.lean#L198-L296) | theorem |
| [`Indefinite.UB.oneALam_norm`](Indefinite/UBOneA.lean#L94-L115) | theorem |
| [`Indefinite.UB.oneA_error`](Indefinite/UBOneA.lean#L629-L645) | theorem |
| [`Indefinite.UB.oneAChannel_oneACircuit`](Indefinite/UBTheorems.lean#L97-L103) | theorem |
| [`Indefinite.UB.exists_tree_oneA`](Indefinite/UBTree.lean#L539-L556) | theorem |
| [`Indefinite.UB.exists_oneA_tree`](Indefinite/UBTheorems.lean#L105-L122) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-8"></a>

## Lemma 8 · A backward test under the mixed-unitary promise

`lem:backward` · [`Indefinite.V2.backward_mixed_full_pauli`](Indefinite/V2HaarPauliWitnessFullHigh.lean#L35-L40)

Write n = 2^k and b = max(q,n²)/n². At D ≥ 6n, for sufficiently large n and sufficiently small b³ε, the proof produces one implementing protocol and a mixed-unitary family with the signed mean and the two RMS bounds. The family has independent Haar gates on the return, nonidentity Pauli directions, and coefficients independent of those gates. The final correction and path-zero generator act on both returned control values. The projection comparison in the high range costs at most √ε times the full output norm. The permitted constant-factor increase from max(q,n²) to m is absorbed in the absolute bound. The path-only result separately implies the cubic lower bound at D = 6n and above.

The proof can restrict to the correct control during intermediate interference calculations. The displayed witness retains both controls and pays for their difference.

<details>
<summary>Supporting declarations (53)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.BackwardMixedFullPauliTarget`](Indefinite/V2HaarPauliWitnessFullBound.lean#L43-L55) | def |
| [`Indefinite.V2.FullPauliWitness`](Indefinite/V2HaarPauliWitnessFull.lean#L44-L47) | def |
| [`Indefinite.V2.PauliCoordinates`](Indefinite/V2HaarPauliWitness.lean#L63-L78) | def |
| [`Indefinite.V2.FullPauliWitness.expansions`](Indefinite/V2HaarPauliWitnessAction.lean#L67-L95) | theorem |
| [`Indefinite.V2.fullReturnRotation_on`](Indefinite/V2HaarPauliWitnessAction.lean#L26-L46) | theorem |
| [`Indefinite.V2.fullReturnRotation_off`](Indefinite/V2HaarPauliWitnessAction.lean#L48-L65) | theorem |
| [`Indefinite.V2.cubic_error_from_path_tests`](Indefinite/V2HaarCostPath.lean#L22-L29) | theorem |
| [`Indefinite.LApp.Haar.regime2_from_path17`](Indefinite/V2HaarPhasePath.lean#L47-L149) | theorem |
| [`Indefinite.LApp.Haar.Coeff.a_second_of_path_score`](Indefinite/V2HaarPhasePath.lean#L24-L45) | theorem |
| [`Indefinite.LApp.Haar.Full.abs_star_loss`](Indefinite/V2HaarFullStarLoss.lean#L41-L48) | theorem |
| [`Indefinite.V2.BackwardMixedFullPauliTarget.toBackwardMixedTarget`](Indefinite/V2HaarPauliWitnessFullBound.lean#L225-L234) | theorem |
| [`Indefinite.V2.fullReturnGenerator`](Indefinite/V2HaarPauliWitnessFull.lean#L38-L42) | def |
| [`Indefinite.V2.fullReturnRotation`](Indefinite/V2HaarPauliWitnessFull.lean#L29-L36) | def |
| [`Indefinite.V2.low_full_pauli_witness`](Indefinite/V2HaarPauliWitnessFull.lean#L55-L79) | theorem |
| [`Indefinite.V2.pullback_low_pauli_full`](Indefinite/V2HaarPauliWitnessFull.lean#L81-L147) | theorem |
| [`Indefinite.V2.nonzero_pauli_properties`](Indefinite/V2HaarPauliWitness.lean#L46-L54) | theorem |
| [`Indefinite.V2.return_flow_get`](Indefinite/V2HaarPauliWitness.lean#L56-L61) | theorem |
| [`Indefinite.LApp.LowFull.toCenteredTestInstance`](Indefinite/V2HaarLowFullInstance.lean#L47-L51) | def |
| [`Indefinite.LApp.LowFull.toBackwardData`](Indefinite/V2HaarLowFullInstance.lean#L32-L45) | def |
| [`Indefinite.LApp.LowFull.signedMean`](Indefinite/V2HaarLowFullInstance.lean#L23-L26) | def |
| [`Indefinite.LApp.LowFull.sigma_insert_of_pathZero`](Indefinite/V2HaarLowFullSigned.lean#L23-L69) | theorem |
| [`Indefinite.LApp.LowFull.scaled_instance_of_lowTest2_of_pathZero`](Indefinite/V2HaarLowFullSigned.lean#L71-L99) | theorem |
| [`Indefinite.LApp.Haar.Full.U_centeredTestInstance`](Indefinite/V2HaarFullCentered.lean#L79-L83) | def |
| [`Indefinite.LApp.Haar.Full.U_centeredTestInstance_coeff`](Indefinite/V2HaarFullCentered.lean#L94-L96) | theorem |
| [`Indefinite.LApp.Haar.Full.U_centeredTestInstance_gen`](Indefinite/V2HaarFullCentered.lean#L98-L99) | theorem |
| [`Indefinite.LApp.Haar.Full.U_centeredTestInstance_mean`](Indefinite/V2HaarFullCentered.lean#L127-L131) | theorem |
| [`Indefinite.LApp.Haar.Full.U_centeredTestInstance_normD_add_normM`](Indefinite/V2HaarFullCentered.lean#L146-L148) | theorem |
| [`Indefinite.LApp.Haar.Full.a_second_bound_of_error`](Indefinite/V2HaarFullCentered.lean#L155-L160) | theorem |
| [`Indefinite.LApp.Haar.Full.ideal_parity_trace`](Indefinite/V2HaarFullCenteredParity.lean#L39-L46) | theorem |
| [`Indefinite.LApp.Haar.Full.gen_isHermitian`](Indefinite/V2HaarFullCenteredGen.lean#L31-L33) | theorem |
| [`Indefinite.LApp.Haar.Full.hasDerivAt_corr_uFlow2`](Indefinite/V2HaarFullCenteredGen.lean#L39-L59) | theorem |
| [`Indefinite.LApp.Haar.Full.signed_Msecond`](Indefinite/V2HaarFullSignedCommute.lean#L136-L147) | theorem |
| [`Indefinite.LApp.Haar.Full.signed_wrong_mass`](Indefinite/V2HaarFullSignedMass.lean#L67-L73) | theorem |
| [`Indefinite.V2.backward_from_path_tests`](Indefinite/V2HaarCostPath.lean#L18-L20) | theorem |
| [`Indefinite.V2.BackwardMixedTarget.cubic`](Indefinite/V2HaarCostFromTests.lean#L21-L45) | theorem |
| [`Indefinite.LApp.Haar.regime2_instance_explicit`](Indefinite/V2HaarRegime.lean#L23-L118) | theorem |
| [`Indefinite.LApp.Haar.regime2`](Indefinite/V2HaarRegime.lean#L138-L164) | theorem |
| [`Indefinite.LApp.Haar.regime_high`](Indefinite/V2HaarRegime.lean#L166-L177) | theorem |
| [`Indefinite.LApp.Haar.Full.abs_signed_loss`](Indefinite/V2HaarFullSigned.lean#L32-L39) | theorem |
| [`Indefinite.LApp.Haar.Full.signed_loss_of_error`](Indefinite/V2HaarFullSigned.lean#L45-L48) | theorem |
| [`Indefinite.V2.high_full_pauli_witness`](Indefinite/V2HaarPauliWitnessFullTransfer.lean#L40-L52) | theorem |
| [`Indefinite.V2.full_high_of_signed_loss`](Indefinite/V2HaarPauliWitnessFullTransfer.lean#L75-L112) | theorem |
| [`Indefinite.V2.BackwardMixedTarget`](Indefinite/V2Interface.lean#L331-L344) | def |
| [`Indefinite.V2.AccurateOn`](Indefinite/V2Interface.lean#L299-L300) | def |
| [`Indefinite.V2.MixedPair`](Indefinite/V2Interface.lean#L297-L297) | def |
| [`Indefinite.V2.FamilyIn`](Indefinite/V2Interface.lean#L321-L323) | def |
| [`Indefinite.LC.BackwardData`](Indefinite/LCBackward.lean#L385-L444) | inductive |
| [`Indefinite.TC.CenteredTestInstance`](Indefinite/TCInterfaces.lean#L122-L135) | inductive |
| [`Indefinite.TC.CenteredTestInstance.mean`](Indefinite/TCInterfaces.lean#L144-L148) | def |
| [`Indefinite.TC.CenteredTestInstance.le_two_mul_sqrt_of_error`](Indefinite/TCInterfaces.lean#L191-L198) | theorem |
| [`Indefinite.V2.pullback_low_instance`](Indefinite/V2MixedBounds.lean#L3616-L3678) | theorem |
| [`Indefinite.V2.pullback_high_instance`](Indefinite/V2MixedBounds.lean#L3680-L3742) | theorem |
| [`Indefinite.V2.backward_mixed_target`](Indefinite/V2MixedBounds.lean#L3746-L3880) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-9"></a>

## Proposition 9 · Fixed-error lower bound for mixtures

`prop:fixed-error` · [`Indefinite.V2.fixed_mixed_lower_bound`](Indefinite/V2FixedMixed.lean#L555-L563)

For each μ > 0 the constants are chosen before k, the adaptive tree and its budget. Accuracy at 1/2 − μ on mixed-unitary pairs includes every smaller error. Both boxes of the fixed family satisfy the promise pointwise. The bound q ≥ c·4^k gives Ω_μ(n²) for n = 2^k on exactly 6n levels. The padded version also covers larger dimensions and there is a uniform-mixture version.

The fixed-error parameter is a positive margin from one half.

<details>
<summary>Supporting declarations (7)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.fixed_uniform_lower_bound`](Indefinite/V2FixedMixed.lean#L565-L592) | theorem |
| [`Indefinite.V2.FixedMixedTarget`](Indefinite/V2Interface.lean#L346-L352) | def |
| [`Indefinite.V2.fixed_family_bound`](Indefinite/V2Interface.lean#L233-L251) | theorem |
| [`Indefinite.V2.fixedBoxA_isMixedUnitary`](Indefinite/V2FixedMixed.lean#L496-L500) | theorem |
| [`Indefinite.V2.fixedBoxB_isMixedUnitary`](Indefinite/V2FixedMixed.lean#L502-L507) | theorem |
| [`Indefinite.V2.fixedFam_in_mixedPair`](Indefinite/V2FixedMixed.lean#L514-L522) | theorem |
| [`Indefinite.V2.fixed_mixed_lower_bound_padded`](Indefinite/V2FixedMixed.lean#L524-L553) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-10"></a>

## Lemma 10 · One hidden measurement basis across calls

`lem:noise-comparison` · [`Indefinite.hidden_measurement_haar`](Indefinite/V2HaarHiddenHaar.lean#L44-L65)

One common Haar basis is fixed throughout the first experiment. The comparison applies the averaged dephasing channel at each query. The distance is taken after averaging the final state of the first experiment. The bound 30000 q/√d permits arbitrary finite output and memory registers. The explicit Haar-average identity includes d = 1. The companion fixed-channel estimate charges only calls to the hidden device.

Expectation of the final state is inside the distance. Using a different order of averaging would change the claim.

<details>
<summary>Supporting declarations (7)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.hidden_measurement_fixed`](Indefinite/HiddenMeasurement.lean#L53-L84) | theorem |
| [`Indefinite.haar_average_dephasing_nonempty`](Indefinite/V2HaarHiddenHaar.lean#L19-L42) | theorem |
| [`Indefinite.dephasing`](Indefinite/NoiseModels.lean#L31-L32) | def |
| [`Indefinite.twirledDephasing`](Indefinite/NoiseModels.lean#L38-L40) | def |
| [`Indefinite.haar_average_dephasing`](Indefinite/NoiseModels.lean#L158-L196) | theorem |
| [`Indefinite.hidden_measurement`](Indefinite/HiddenMeasurement.lean#L35-L51) | theorem |
| [`Indefinite.HM.circuit_bound`](Indefinite/HMReduction.lean#L441-L486) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-11"></a>

## Lemma 11 · The trace-one distribution and clipped moments

`lem:ub-ports` · [`Indefinite.V2.wishart_traceOne_clipped_moments_uniform`](Indefinite/V2RecordSmallBudget.lean#L27-L59)

The probability law on the Hilbert–Schmidt trace-one slice has density proportional to $\det(\tau)^{4d}$ on positive semidefinite matrices. Its tensor moments identify the implemented program for a single shared draw. Retrieval and its Gram operator include the spectator identities. Clipping at ±1/8 and centering yield the stated D and Z. A joint bound (25/3+3600)a_B² covers the sum of the D² and Z² terms for every positive N, including N < d². The bound on the mean of Z remains cubic.

The density law, the correlated program and its clipped moments are linked by explicit equalities.

<details>
<summary>Supporting declarations (18)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.traceOneLaw_program`](Indefinite/V2RecordSmallBudget.lean#L155-L166) | theorem |
| [`Indefinite.V2.traceOneLaw`](Indefinite/V2RecordSmallBudget.lean#L71-L73) | def |
| [`Indefinite.V2.traceOneDensity`](Indefinite/V2RecordSmallBudget.lean#L67-L69) | def |
| [`Indefinite.V2.traceOneLaw_isProbabilityMeasure`](Indefinite/V2RecordSmallBudget.lean#L96-L108) | theorem |
| [`Indefinite.V2.traceOneLaw_support`](Indefinite/V2RecordSmallBudget.lean#L110-L123) | theorem |
| [`Indefinite.V2.traceOneLaw_moments`](Indefinite/V2RecordSmallBudget.lean#L149-L153) | theorem |
| [`Indefinite.UB.norm_expect_Zop_sq_uniform`](Indefinite/V2RecordSmallBudget.lean#L18-L25) | theorem |
| [`Indefinite.UB.trace_hermCoord_mul`](Indefinite/UBHermCoord.lean#L233-L246) | theorem |
| [`Indefinite.V2.sliceCoordMap_isometry`](Indefinite/V2QualifiedUB.lean#L625-L628) | theorem |
| [`Indefinite.V2.traceOneWeight`](Indefinite/V2QualifiedUB.lean#L638-L641) | def |
| [`Indefinite.V2.Zslice_pos`](Indefinite/V2QualifiedUB.lean#L964-L974) | theorem |
| [`Indefinite.V2.radial_factorization_integral`](Indefinite/V2QualifiedUB.lean#L851-L953) | theorem |
| [`Indefinite.V2.wishart_traceOne_moments_eq`](Indefinite/V2QualifiedUB.lean#L1056-L1065) | theorem |
| [`Indefinite.V2.traceOneMiddleData_eq_middleData`](Indefinite/V2QualifiedUB.lean#L1149-L1155) | theorem |
| [`Indefinite.UB.PortData.retrieval_gram`](Indefinite/UBPortProgram.lean#L286-L326) | theorem |
| [`Indefinite.UB.PortData.progT_expect`](Indefinite/UBPortProgramA.lean#L708-L720) | theorem |
| [`Indefinite.V2.wishart_traceOne_clipped_moments`](Indefinite/V2QualifiedUB.lean#L1157-L1191) | theorem |
| [`Indefinite.UB.expect_Zop_sq_le_sq`](Indefinite/UBCentered.lean#L675-L686) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-12"></a>

## Lemma 12 · The crossing estimate with spectator registers

`lem:upper-crossing` · [`Indefinite.UB.lemma11`](Indefinite/UBCrossing.lean#L670-L696)

For m = m′ + 1 the concrete Bell program has γ ∈ [0,1], J†T = γI and ‖QT‖² = 1−γ² ≤ (d²−1)/m ≤ a_A. It also gives ‖WQ‖ ≤ √a_A and both off-diagonal bounds for any operator F on the target and a separate auxiliary register. No Hermiticity condition on F is required. The Lean name `lemma11` denotes this v2 Lemma 12.

Spectator registers are allowed and the operator on them need not be Hermitian.

<details>
<summary>Supporting declarations (4)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.UB.crossP`](Indefinite/UBCrossingA.lean#L227-L231) | def |
| [`Indefinite.UB.crossX`](Indefinite/UBCrossingA.lean#L247-L257) | def |
| [`Indefinite.UB.lemma11_iv`](Indefinite/UBCrossing.lean#L576-L647) | theorem |
| [`Indefinite.TC.lemma11`](Indefinite/TCFinal.lean#L159-L182) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-13"></a>

## Lemma 13 · Finite products of crossing operators

`lem:crossing-final` · [`Indefinite.UB.twoProgOf_finite_word_bounds`](Indefinite/V2FiniteWords.lean#L82-L94)

The construction uses the purified B program after N calls, including every returned system and private Kraus record. Its projection tensored with the target identity equals T_B T_B† up to register order. Compression and the second moment bound give ΠDΠ = 0 and ‖DΠ‖ ≤ 2.8868 a_B. With s = √a_A, each of f, H and their adjoints has norm at most 2 and commutator with P of norm at most 4s. Induction gives norm at most 2^k and each off-diagonal block at most $2k\cdot 2^k$ s for any word of length k, including the empty product.

The induction covers arbitrary finite words, including the empty product.

<details>
<summary>Supporting declarations (13)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.UB.PortData.progT`](Indefinite/UBPortProgramA.lean#L336-L342) | def |
| [`Indefinite.UB.PortData.progT_expect`](Indefinite/UBPortProgramA.lean#L708-L720) | theorem |
| [`Indefinite.UB.norm_Dop_mul_progT_le`](Indefinite/UBCentered.lean#L432-L441) | theorem |
| [`Indefinite.UB.postBProj`](Indefinite/V2PostCalls.lean#L37-L43) | def |
| [`Indefinite.UB.one_kronecker_postBProj`](Indefinite/V2PostCalls.lean#L70-L87) | theorem |
| [`Indefinite.UB.postBProj_mul_postD_mul_postBProj`](Indefinite/V2PostCalls.lean#L114-L126) | theorem |
| [`Indefinite.UB.norm_postD_mul_postBProj_le`](Indefinite/V2PostCalls.lean#L128-L134) | theorem |
| [`Indefinite.UB.twoProgPostCalls`](Indefinite/V2PostCalls.lean#L227-L235) | def |
| [`Indefinite.UB.twoProgPostCalls_operators`](Indefinite/V2PostCalls.lean#L237-L248) | theorem |
| [`Indefinite.UB.TwoProg.finite_word_bounds`](Indefinite/V2FiniteWords.lean#L67-L78) | theorem |
| [`Indefinite.UB.postCalls_finite_word_bounds`](Indefinite/V2PostCalls.lean#L250-L261) | theorem |
| [`Indefinite.UB.TwoProg.word_factor_bounds`](Indefinite/V2FiniteWords.lean#L22-L38) | theorem |
| [`Indefinite.UB.TwoProg.list_prod_commutator_bounds`](Indefinite/V2FiniteWords.lean#L40-L65) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-14"></a>

## Proposition 14 · A fixed Bell input for rank at most two

`prop:qubit` · [`Indefinite.qubit_cubic_lower_bound`](Indefinite/QubitCubic.lean#L33-L51)

One absolute c > 0 works for d ≥ 2 and q ≥ 1 against every finite-memory tree using at most q total calls. Both boxes use the same complete two-Kraus family, so rank one is allowed. The output trace distance is at least c/q³ with control fixed to `|+⟩`, the Bell state on levels 0 and 1, and identity on the reference qubit on both sides.

The same rank-at-most-two channel is used twice, with a fixed Bell input on two levels and an untouched reference.

<details>
<summary>Supporting declarations (1)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.bellPairInput`](Indefinite/QubitCubic.lean#L25-L31) | def |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-15"></a>

## Lemma 15 · The mixed-unitary family and incoming flags

`lem:mixed-unitary` · [`Indefinite.V2.PathZero.exact_low_pair`](Indefinite/V2RecordPathZeroBoth.lean#L32-L51)

The live 0–1 block retains coherence between paths. The low ensemble uses X^a Z^z, D L₀ on the outward trip and √p U_h Dᵀ L₁ on return, with independent coins and the prescribed shared hidden blocks. The averaged matrix map agrees on all inputs. Low failure erases data and preserves h. The high construction implements the conditional sign and W for every bias in [−1,1]. At zero diversion an incoming flag passes unchanged. Otherwise the channel randomizes the flag block and routes it with the stated weights. The high B box passes flags. The high A record isometry needs the coherent wrapper to implement the physical flag action.

The physical channel and the auxiliary record isometry need different incoming-flag rules. Their link uses the proved wrapper identity.

<details>
<summary>Supporting declarations (33)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.lowActive_realizes`](Indefinite/V2ActiveBoxes.lean#L275-L279) | theorem |
| [`Indefinite.V2.highActive_realizes`](Indefinite/V2ActiveBoxes.lean#L437-L442) | theorem |
| [`Indefinite.LApp.Haar.PhysicalOracleLaw17`](Indefinite/V2RecordPhysical17.lean#L39-L57) | def |
| [`Indefinite.LApp.Haar.physical17_oracleLaw`](Indefinite/V2RecordPhysical17.lean#L59-L96) | theorem |
| [`Indefinite.V2.PathZero.ExactLowPair`](Indefinite/V2RecordPathZeroBoth.lean#L17-L30) | def |
| [`Indefinite.V2.PathZero.mixed_low_ensemble`](Indefinite/V2RecordPathZeroEnsemble.lean#L91-L100) | theorem |
| [`Indefinite.V2.PathZero.lowActiveBox_eq_ensemble`](Indefinite/V2RecordPathZeroEnsemble.lean#L76-L89) | theorem |
| [`Indefinite.V2.PathZero.lowEnsemble`](Indefinite/V2RecordPathZeroEnsemble.lean#L67-L74) | def |
| [`Indefinite.V2.PathZero.lowCoins_exist`](Indefinite/V2RecordPathZeroEnsemble.lean#L35-L44) | theorem |
| [`Indefinite.V2.PathZero.lowK`](Indefinite/V2RecordPathZeroK.lean#L21-L28) | def |
| [`Indefinite.V2.PathZero.lowKAvg`](Indefinite/V2RecordPathZeroK.lean#L36-L40) | def |
| [`Indefinite.V2.PathZero.lowKAvg_eq`](Indefinite/V2RecordPathZeroK.lean#L63-L261) | theorem |
| [`Indefinite.V2.PathZero.keyPad`](Indefinite/V2RecordPathZeroPad.lean#L20-L22) | def |
| [`Indefinite.V2.PathZero.moment_cross`](Indefinite/V2RecordPathZeroPad.lean#L104-L120) | theorem |
| [`Indefinite.V2.PathZero.moment_out`](Indefinite/V2RecordPathZeroPad.lean#L122-L128) | theorem |
| [`Indefinite.V2.PathZero.moment_ret`](Indefinite/V2RecordPathZeroPad.lean#L130-L136) | theorem |
| [`Indefinite.LApp.Haar.recordProtocol17`](Indefinite/V2RecordPhysical17.lean#L35-L37) | def |
| [`Indefinite.LApp.Haar.physical17_protocol`](Indefinite/V2RecordPhysical17.lean#L99-L107) | theorem |
| [`Indefinite.V2.incoming`](Indefinite/V2Interface.lean#L361-L370) | def |
| [`Indefinite.V2.RealizesActive`](Indefinite/V2Interface.lean#L372-L376) | def |
| [`Indefinite.V2.convexClosure_mixedUnitary`](Indefinite/V2ActiveBoxes.lean#L32-L35) | theorem |
| [`Indefinite.V2.mixActiveBox_map`](Indefinite/V2ActiveBoxes.lean#L101-L104) | theorem |
| [`Indefinite.V2.lowGo_live_eq`](Indefinite/V2ActiveBoxesA.lean#L1572-L1781) | theorem |
| [`Indefinite.V2.markMap_coreOp_bot`](Indefinite/V2ActiveBoxesA.lean#L2954-L3089) | theorem |
| [`Indefinite.V2.highMark_eq`](Indefinite/V2ActiveBoxesA.lean#L3432-L3567) | theorem |
| [`Indefinite.LC.branchB2`](Indefinite/LCFamily2.lean#L202-L209) | def |
| [`Indefinite.LC.krausOf_boxB2`](Indefinite/LCFamily2.lean#L730-L733) | theorem |
| [`Indefinite.V2.fixedMembersMixed`](Indefinite/V2FixedMixed.lean#L509-L512) | theorem |
| [`Indefinite.V2.highBoxB_sectors`](Indefinite/V2PassThrough.lean#L30-L46) | theorem |
| [`Indefinite.V2.highBoxB_pass`](Indefinite/V2PassThrough.lean#L48-L55) | theorem |
| [`Indefinite.V2.highBoxB_realizes`](Indefinite/V2PassThrough.lean#L57-L63) | theorem |
| [`Indefinite.V2.lowPolicy`](Indefinite/V2Interface.lean#L451-L453) | def |
| [`Indefinite.V2.highPolicy`](Indefinite/V2Interface.lean#L455-L457) | def |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-16"></a>

## Lemma 16 · A weighted test on ordered call pairs

`lem:locations` · [`Indefinite.V2.lemma16_bell`](Indefinite/V2HaarLowFullBell.lean#L100-L111)

With m = bn², 1 ≤ b ≤ αn, p = δ/b and η = γ/b, the selected order has unsigned mean at least κp/2 and the sum of the two RMS norms is at most 2C√b. The positive absolute error threshold is reduced explicitly to absorb the wrong-control contribution. The projector is path zero tensored with the entire returned control. The tagged s < t test has the specified λ/b and λ weights, centered fresh-half average and Pauli directions. The derivative varies every slot of the returning box. The witness is transported to the original implementing protocol with the exact physical mixed pair. Decreasing α absorbs the base dimension threshold.

The literal path-only statement is primary. The earlier restricted-control construction supplies intermediate estimates.

<details>
<summary>Supporting declarations (48)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.LowBellPairsOn`](Indefinite/V2HaarLowFullBell.lean#L25-L62) | def |
| [`Indefinite.V2.lemma16_xor`](Indefinite/V2HaarLowFullXor.lean#L67-L77) | theorem |
| [`Indefinite.V2.lemma16`](Indefinite/V2HaarLowFull.lean#L124-L136) | theorem |
| [`Indefinite.V2.LowFullTaggedPairsOn`](Indefinite/V2HaarLowFull.lean#L27-L52) | def |
| [`Indefinite.LApp.LowFull.mean_ge_full`](Indefinite/V2HaarLowFullScore.lean#L46-L65) | theorem |
| [`Indefinite.V2.LowFullTaggedPairsOn.bell`](Indefinite/V2HaarLowFullBell.lean#L64-L98) | theorem |
| [`Indefinite.V2.liftLowBell_Mlow`](Indefinite/V2HaarLowFullBellOperator.lean#L173-L182) | theorem |
| [`Indefinite.LApp.LowFull.mixed_corrected_split`](Indefinite/V2HaarLowFullXorBell.lean#L209-L220) | theorem |
| [`Indefinite.LApp.LowFull.bellXorCorrected_eq`](Indefinite/V2HaarLowFullXorBell.lean#L200-L205) | theorem |
| [`Indefinite.LApp.LowFull.bellXorFinal_eq`](Indefinite/V2HaarLowFullXorBell.lean#L194-L198) | theorem |
| [`Indefinite.V2.full_tagged_pairs_on_original_protocol`](Indefinite/V2HaarLowFull.lean#L54-L89) | theorem |
| [`Indefinite.V2.lowPairAlpha`](Indefinite/V2HaarLowFull.lean#L105-L106) | def |
| [`Indefinite.V2.lowPairAlpha_pos`](Indefinite/V2HaarLowFull.lean#L108-L109) | theorem |
| [`Indefinite.V2.lowPairAlpha_range`](Indefinite/V2HaarLowFull.lean#L111-L122) | theorem |
| [`Indefinite.LApp.LowFull.lowGen`](Indefinite/V2HaarLowFullDefs.lean#L27-L29) | def |
| [`Indefinite.LApp.LowFull.lowCorr`](Indefinite/V2HaarLowFullDefs.lean#L35-L37) | def |
| [`Indefinite.LApp.LowFull.w`](Indefinite/V2HaarLowFullDefs.lean#L72-L73) | def |
| [`Indefinite.LApp.LowFull.Mtest`](Indefinite/V2HaarLowFullDefs.lean#L75-L78) | def |
| [`Indefinite.LApp.LowFull.mean`](Indefinite/V2HaarLowFullDefs.lean#L80-L81) | def |
| [`Indefinite.LApp.LowFull.normM`](Indefinite/V2HaarLowFullDefs.lean#L83-L84) | def |
| [`Indefinite.LApp.LowFull.wrongVector`](Indefinite/V2HaarLowFullDefs.lean#L94-L94) | def |
| [`Indefinite.LApp.LowFull.wrongMean`](Indefinite/V2HaarLowFullDefs.lean#L99-L99) | def |
| [`Indefinite.LApp.LowFull.wrong_mass_le`](Indefinite/V2HaarLowFullMass.lean#L102-L114) | theorem |
| [`Indefinite.LApp.LowFull.wrong_integral_le`](Indefinite/V2HaarLowFullMass.lean#L117-L122) | theorem |
| [`Indefinite.LApp.LowFull.wrong_L2_le_equal`](Indefinite/V2HaarLowFullMass.lean#L129-L140) | theorem |
| [`Indefinite.LApp.LowFull.mean_eq`](Indefinite/V2HaarLowFullSplit.lean#L89-L100) | theorem |
| [`Indefinite.LApp.LowFull.normM_le_CLemma9`](Indefinite/V2HaarLowFullNorm.lean#L115-L127) | theorem |
| [`Indefinite.LApp.LowFull.c0Full`](Indefinite/V2HaarLowFullScoreCore.lean#L21-L24) | def |
| [`Indefinite.LApp.LowFull.c0Full_pos`](Indefinite/V2HaarLowFullScoreCore.lean#L26-L31) | theorem |
| [`Indefinite.LApp.LowFull.abs_wrongMean_le`](Indefinite/V2HaarLowFullScore.lean#L30-L36) | theorem |
| [`Indefinite.LApp.LowFull.tagged_pairs_of_path_zero`](Indefinite/V2HaarLowFullPairs.lean#L22-L56) | theorem |
| [`Indefinite.LApp.LowFull.pullback_low_unsigned`](Indefinite/V2HaarLowFullRecord.lean#L23-L99) | theorem |
| [`Indefinite.LApp.LowFull.ideal_expect_corr_congr`](Indefinite/V2HaarLowFullParity.lean#L77-L103) | theorem |
| [`Indefinite.V2.PathZero.exact_low_pair`](Indefinite/V2RecordPathZeroBoth.lean#L32-L51) | theorem |
| [`Indefinite.V2.LowFullTaggedPairsOnXor`](Indefinite/V2HaarLowFullXor.lean#L23-L48) | def |
| [`Indefinite.V2.lowFullTaggedPairsOnXor_iff`](Indefinite/V2HaarLowFullXor.lean#L50-L65) | theorem |
| [`Indefinite.LApp.LowFull.lowGen_eq_pathProj_mul_dataOp`](Indefinite/V2HaarLowFullXorCore.lean#L31-L34) | theorem |
| [`Indefinite.LApp.LowFull.Mtest_eq_pathProj_mul_dataOp`](Indefinite/V2HaarLowFullXorCore.lean#L36-L49) | theorem |
| [`Indefinite.LApp.LowFull.mean_withControl_eq`](Indefinite/V2HaarLowFullXorCore.lean#L161-L166) | theorem |
| [`Indefinite.LApp.LowFull.signedMean_withControl_eq`](Indefinite/V2HaarLowFullXorCore.lean#L168-L177) | theorem |
| [`Indefinite.LApp.lemma9_concrete_BHtSet`](Indefinite/LAppLemma9.lean#L581-L647) | theorem |
| [`Indefinite.LApp.lemma9StatementOn_of_portBound`](Indefinite/LAppLemma9.lean#L576-L579) | theorem |
| [`Indefinite.LApp.lemma9StatementOn_of_pathZero`](Indefinite/LAppLemma9.lean#L730-L778) | theorem |
| [`Indefinite.LC.mu1`](Indefinite/LCFamily1.lean#L200-L202) | def |
| [`Indefinite.LApp.BHtSet`](Indefinite/LAppNormLow.lean#L125-L136) | def |
| [`Indefinite.LApp.DvLow`](Indefinite/LAppDerivLow.lean#L866-L875) | def |
| [`Indefinite.PBT.portBound`](Indefinite/PBTPortBound.lean#L137-L141) | theorem |
| [`Indefinite.V2.pullback_low_instance`](Indefinite/V2MixedBounds.lean#L3616-L3678) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-17"></a>

## Lemma 17 · The sampled mark score and three variations

`lem:adaptive` · [`Indefinite.LApp.Haar.Full.lemma17_records`](Indefinite/V2HaarManuscript17.lean#L32-L87)

For sufficiently large n = 2^k and b ≥ n, the common test uses continuous Haar directions, sampled input filters on both lists and the pooled output filter. One sampled record supplies all seven coefficients. The projector and the correction retain both returned control values, including after the order-dependent XOR. With m = bn², p = δ/b², a = λ/(bn) and ε ≤ c₀/b³, the score is at least p/2. The W norm sum is at most C√(pb). The U and joint V,G sums are each at most C$b^{3/2}$. All three bounds hold independently of accuracy. The physical statement obtains the record-protocol hypothesis from accuracy on mixed-unitary pairs. Uniform finite-design estimates and simultaneous convergence justify the Haar integral. The unequal-budget appendix uses its own short-list operator inverse.

The three norm estimates share the score's measurement. The alternate finite witness is retained as supporting material. The two filters of the equal-budget test both use sampled data.

<details>
<summary>Supporting declarations (151)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.LApp.Haar.Full.lemma17_physical_xor`](Indefinite/V2HaarFullPhysical17.lean#L74-L109) | theorem |
| [`Indefinite.LApp.Haar.Full.lemma17`](Indefinite/V2HaarFullLemma17.lean#L72-L114) | theorem |
| [`Indefinite.LApp.Haar.Full.norm_bounds`](Indefinite/V2HaarFullLemma17.lean#L32-L44) | theorem |
| [`Indefinite.LApp.Haar.Full.tests_on_records`](Indefinite/V2HaarFullJointLaw.lean#L132-L144) | theorem |
| [`Indefinite.LApp.Haar.Full.tests`](Indefinite/V2HaarFullDefs.lean#L61-L64) | def |
| [`Indefinite.LApp.Haar.Full.ctrlPathProj`](Indefinite/V2HaarFullDefs.lean#L26-L28) | def |
| [`Indefinite.LApp.Haar.Full.ctrlBotProj`](Indefinite/V2HaarFullDefs.lean#L30-L32) | def |
| [`Indefinite.LApp.Haar.Full.corr`](Indefinite/V2HaarFullDefs.lean#L34-L37) | def |
| [`Indefinite.LApp.Haar.Full.aStar`](Indefinite/V2HaarFullDefs.lean#L105-L108) | def |
| [`Indefinite.LApp.Haar.Full.tests_derivatives_eq`](Indefinite/V2HaarFullTransferAgreement.lean#L52-L63) | theorem |
| [`Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity`](Indefinite/V2HaarFullJointLaw.lean#L104-L120) | theorem |
| [`Indefinite.LApp.Haar.Full.recordBase`](Indefinite/V2HaarFullJointLaw.lean#L27-L29) | def |
| [`Indefinite.LApp.Haar.Full.recordDensity`](Indefinite/V2HaarFullJointLaw.lean#L86-L88) | def |
| [`Indefinite.LApp.Haar.Full.observedLaw_eq`](Indefinite/V2HaarFullJointLaw.lean#L122-L126) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.tests_on_records`](Indefinite/V2HaarFullJointLaw.lean#L148-L159) | theorem |
| [`Indefinite.LApp.Haar.Full.lemma17_physical`](Indefinite/V2HaarFullPhysical17.lean#L30-L71) | theorem |
| [`Indefinite.LApp.Haar.Full.score_ge`](Indefinite/V2HaarFullLemma17.lean#L46-L70) | theorem |
| [`Indefinite.LApp.Haar.constants`](Indefinite/V2HaarLemma17.lean#L46-L54) | theorem |
| [`Indefinite.LApp.Haar.Full.kernel`](Indefinite/V2HaarFullDefs.lean#L57-L59) | def |
| [`Indefinite.LApp.Haar.Full.cook`](Indefinite/V2HaarFullDefs.lean#L54-L55) | def |
| [`Indefinite.LApp.Haar.Full.sandwich`](Indefinite/V2HaarFullDefs.lean#L43-L52) | def |
| [`Indefinite.LApp.Haar.Full.corrected`](Indefinite/V2HaarFullDefs.lean#L99-L103) | def |
| [`Indefinite.LApp.Haar.Full.normW`](Indefinite/V2HaarFullDefs.lean#L110-L111) | def |
| [`Indefinite.LApp.Haar.Full.normSecond`](Indefinite/V2HaarFullDefs.lean#L113-L114) | def |
| [`Indefinite.LApp.Haar.Full.normFirst`](Indefinite/V2HaarFullDefs.lean#L116-L117) | def |
| [`Indefinite.LApp.Haar.Full.tests_eq`](Indefinite/V2HaarFullDefs.lean#L66-L70) | theorem |
| [`Indefinite.LApp.Haar.Full.controlXor`](Indefinite/V2HaarFullXor.lean#L27-L33) | def |
| [`Indefinite.LApp.Haar.Full.xorFinal`](Indefinite/V2HaarFullXor.lean#L98-L102) | def |
| [`Indefinite.LApp.Haar.Full.xorCorrected`](Indefinite/V2HaarFullXor.lean#L104-L107) | def |
| [`Indefinite.LApp.Haar.Full.xorAStar`](Indefinite/V2HaarFullXor.lean#L145-L148) | def |
| [`Indefinite.LApp.Haar.Full.xorNormW`](Indefinite/V2HaarFullXor.lean#L133-L136) | def |
| [`Indefinite.LApp.Haar.Full.xorNormSecond`](Indefinite/V2HaarFullXor.lean#L142-L143) | def |
| [`Indefinite.LApp.Haar.Full.xorNormFirst`](Indefinite/V2HaarFullXor.lean#L138-L140) | def |
| [`Indefinite.LApp.Haar.Full.XorGood`](Indefinite/V2HaarFullXor.lean#L150-L152) | def |
| [`Indefinite.LApp.Haar.Full.xorGood_tests_iff`](Indefinite/V2HaarFullXorTests.lean#L109-L113) | theorem |
| [`Indefinite.LApp.Haar.Full.bellXorFinal_split`](Indefinite/V2HaarFullXorBell.lean#L137-L147) | theorem |
| [`Indefinite.LApp.Haar.Full.bellXorCorrected_split`](Indefinite/V2HaarFullXorBell.lean#L149-L163) | theorem |
| [`Indefinite.LApp.Haar.Full.kernel_eq_observed`](Indefinite/V2HaarFullObserved.lean#L52-L55) | theorem |
| [`Indefinite.LApp.Haar.Full.tests_eq_observed`](Indefinite/V2HaarFullObserved.lean#L65-L71) | theorem |
| [`Indefinite.LApp.Haar.Full.recorded_branch`](Indefinite/V2HaarFullObserved.lean#L57-L63) | theorem |
| [`Indefinite.LApp.Haar.Full.observedTest_independent`](Indefinite/V2HaarFullObserved.lean#L47-L50) | theorem |
| [`Indefinite.LApp.Haar.Full.joint_operator`](Indefinite/V2HaarFullJointOperators.lean#L112-L127) | theorem |
| [`Indefinite.LApp.Haar.Full.tests_variations_eq`](Indefinite/V2HaarFullTransferAgreement.lean#L45-L49) | theorem |
| [`Indefinite.LApp.Haar.Coeff.DW`](Indefinite/V2HaarClosedTests.lean#L29-L31) | def |
| [`Indefinite.LApp.Haar.Coeff.DU`](Indefinite/V2HaarClosedTests.lean#L33-L35) | def |
| [`Indefinite.LApp.Haar.Coeff.DVG`](Indefinite/V2HaarClosedTests.lean#L46-L47) | def |
| [`Indefinite.LApp.Haar.Full.tests_integrable`](Indefinite/V2HaarFullTransfer.lean#L169-L171) | theorem |
| [`Indefinite.LApp.Haar.Full.tests_design_tendsto`](Indefinite/V2HaarFullTransfer.lean#L173-L181) | theorem |
| [`Indefinite.LApp.Haar.Full.tests_mem_closed`](Indefinite/V2HaarFullTransfer.lean#L183-L190) | theorem |
| [`Indefinite.LApp.Haar.Full.design_kernel_eq_weight`](Indefinite/V2HaarFullTransfer.lean#L87-L97) | theorem |
| [`Indefinite.LApp.Haar.Full.isClosed_good`](Indefinite/V2HaarFullClosed.lean#L119-L120) | theorem |
| [`Indefinite.LApp.Haar.Full.norm_set`](Indefinite/V2HaarFullClosed.lean#L96-L103) | theorem |
| [`Indefinite.LApp.Haar.Full.norm_bounds_finite`](Indefinite/V2HaarFullFinite.lean#L19-L32) | theorem |
| [`Indefinite.LApp.Haar.Full.tests_output_rms`](Indefinite/V2HaarFullOutputs.lean#L113-L124) | theorem |
| [`Indefinite.LApp.Haar.Full.normW_bound`](Indefinite/V2HaarFullMark.lean#L69-L75) | theorem |
| [`Indefinite.LApp.Haar.Full.weightedScoreBothPt`](Indefinite/V2HaarFullMarkBase.lean#L42-L46) | def |
| [`Indefinite.LApp.Haar.Full.aStar_eq`](Indefinite/V2HaarFullMarkBase.lean#L113-L120) | theorem |
| [`Indefinite.LApp.Haar.Full.abs_weightedScoreBothPt_sub_weightedScorePt_le_of_error`](Indefinite/V2HaarFullMarkCompare.lean#L44-L339) | theorem |
| [`Indefinite.LApp.Haar.Full.weightedScoreBoth_ge`](Indefinite/V2HaarFullScoreBoth.lean#L39-L52) | theorem |
| [`Indefinite.LApp.Haar.PhysicalOracleLaw17`](Indefinite/V2RecordPhysical17.lean#L39-L57) | def |
| [`Indefinite.LApp.Haar.physical17_protocol`](Indefinite/V2RecordPhysical17.lean#L99-L107) | theorem |
| [`Indefinite.LApp.Haar.filterInv`](Indefinite/V2HaarCompressBase.lean#L39-L42) | def |
| [`Indefinite.LApp.Haar.uFilt`](Indefinite/V2HaarCompressBase.lean#L44-L44) | def |
| [`Indefinite.LApp.Haar.normU`](Indefinite/V2HaarCompressBase.lean#L45-L45) | def |
| [`Indefinite.LApp.Haar.rFilt`](Indefinite/V2HaarCompressBase.lean#L46-L46) | def |
| [`Indefinite.LApp.Haar.contribution`](Indefinite/V2HaarCompressBase.lean#L27-L33) | def |
| [`Indefinite.LApp.Haar.inputs`](Indefinite/V2HaarCompressBase.lean#L48-L48) | def |
| [`Indefinite.LApp.Haar.dirK`](Indefinite/V2HaarCompressCook.lean#L20-L21) | def |
| [`Indefinite.LApp.Haar.rawEnv`](Indefinite/V2HaarCompressCook.lean#L35-L37) | def |
| [`Indefinite.LApp.Haar.weights`](Indefinite/V2HaarCompressCook.lean#L54-L57) | def |
| [`Indefinite.LApp.Haar.Weights.jRef`](Indefinite/V2HaarCompressCook.lean#L69-L72) | def |
| [`Indefinite.LApp.Haar.Weights.jOut`](Indefinite/V2HaarCompressCook.lean#L74-L77) | def |
| [`Indefinite.LApp.Haar.Weights.ePair`](Indefinite/V2HaarCompressCook.lean#L79-L82) | def |
| [`Indefinite.LApp.Haar.mark`](Indefinite/V2HaarCompressCook.lean#L92-L96) | def |
| [`Indefinite.LApp.Haar.first`](Indefinite/V2HaarCompressCook.lean#L98-L103) | def |
| [`Indefinite.LApp.Haar.second`](Indefinite/V2HaarCompressCook.lean#L105-L110) | def |
| [`Indefinite.LApp.Haar.varW`](Indefinite/V2HaarCompressCook.lean#L112-L114) | def |
| [`Indefinite.LApp.Haar.varU`](Indefinite/V2HaarCompressCook.lean#L116-L120) | def |
| [`Indefinite.LApp.Haar.varV`](Indefinite/V2HaarCompressCook.lean#L122-L126) | def |
| [`Indefinite.LApp.Haar.varG`](Indefinite/V2HaarCompressCook.lean#L128-L131) | def |
| [`Indefinite.LApp.Haar.rawTests`](Indefinite/V2HaarCompressCook.lean#L133-L138) | def |
| [`Indefinite.LApp.Sampled.highWeightData`](Indefinite/V2HaarFiniteDefs.lean#L54-L88) | def |
| [`Indefinite.LApp.Sampled.highWeightData_Ui_A_eq`](Indefinite/V2HaarFiniteBasics.lean#L140-L144) | theorem |
| [`Indefinite.LApp.Sampled.highWeightData_Ui_B_eq`](Indefinite/V2HaarFiniteBasics.lean#L146-L150) | theorem |
| [`Indefinite.LApp.Sampled.highWeightData_Jout_A_eq`](Indefinite/V2HaarFiniteBasics.lean#L109-L113) | theorem |
| [`Indefinite.LApp.Sampled.highWeightData_Jout_B_eq`](Indefinite/V2HaarFiniteBasics.lean#L115-L120) | theorem |
| [`Indefinite.LApp.Sampled.derivU_le_equal`](Indefinite/V2HaarDerivU.lean#L294-L301) | theorem |
| [`Indefinite.LApp.Sampled.derivVG_le`](Indefinite/V2HaarDerivV.lean#L147-L223) | theorem |
| [`Indefinite.LApp.Haar.sampleLaw`](Indefinite/V2HaarSampleLaw.lean#L30-L34) | def |
| [`Indefinite.LApp.Haar.sampleLaw_unit_vectors`](Indefinite/V2HaarSampleLaw.lean#L55-L58) | theorem |
| [`Indefinite.LApp.Haar.sampleLaw_isProbabilityMeasure`](Indefinite/V2HaarSampleLaw.lean#L83-L85) | theorem |
| [`Indefinite.LApp.Haar.observedLaw`](Indefinite/V2HaarObserved.lean#L112-L115) | def |
| [`Indefinite.LApp.Haar.observedLaw_isProbabilityMeasure`](Indefinite/V2HaarObserved.lean#L117-L120) | theorem |
| [`Indefinite.LApp.Haar.observedLaw_unit_vectors`](Indefinite/V2HaarObserved.lean#L122-L140) | theorem |
| [`Indefinite.LApp.Haar.Instrument.isometry`](Indefinite/V2HaarInstrument.lean#L137-L145) | def |
| [`Indefinite.LApp.Haar.Instrument.integral_norm_sq`](Indefinite/V2HaarInstrument.lean#L87-L97) | theorem |
| [`Indefinite.LApp.Haar.Instrument.law`](Indefinite/V2HaarInstrumentLaw.lean#L34-L36) | def |
| [`Indefinite.LApp.Haar.Instrument.law_isProbabilityMeasure`](Indefinite/V2HaarInstrumentLaw.lean#L98-L101) | theorem |
| [`Indefinite.LApp.Haar.outcomeLaw`](Indefinite/V2HaarBornLaw.lean#L23-L25) | def |
| [`Indefinite.LApp.Haar.outcomeLaw_shadow`](Indefinite/V2HaarBornLaw.lean#L102-L105) | theorem |
| [`Indefinite.LApp.Haar.outcomeLaw_shadow_second`](Indefinite/V2HaarBornMoments.lean#L75-L84) | theorem |
| [`Indefinite.LApp.Haar.outcomeLaw_quartic`](Indefinite/V2HaarBornMoments.lean#L86-L97) | theorem |
| [`Indefinite.LApp.Haar.effect`](Indefinite/V2HaarPOVM.lean#L61-L63) | def |
| [`Indefinite.LApp.Haar.born`](Indefinite/V2HaarPOVM.lean#L65-L67) | def |
| [`Indefinite.LApp.Haar.integral_effect`](Indefinite/V2HaarPOVM.lean#L92-L101) | theorem |
| [`Indefinite.LApp.Haar.dirK_adjoint_mul`](Indefinite/V2HaarPOVM.lean#L138-L146) | theorem |
| [`Indefinite.LApp.Haar.lemma17`](Indefinite/V2HaarLemma17.lean#L56-L94) | theorem |
| [`Indefinite.LApp.Haar.norm_bounds`](Indefinite/V2HaarLemma17.lean#L32-L44) | theorem |
| [`Indefinite.LApp.Haar.response`](Indefinite/V2HaarFollow.lean#L32-L42) | theorem |
| [`Indefinite.LApp.Haar.input_test_comparison`](Indefinite/V2HaarFollow.lean#L45-L59) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_integrable`](Indefinite/V2HaarFullUnequal.lean#L68-L86) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit`](Indefinite/V2HaarFullUnequal.lean#L102-L123) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.tests`](Indefinite/V2HaarFullUnequalTransfer.lean#L39-L41) | def |
| [`Indefinite.LApp.Haar.Full.Unequal.kernel`](Indefinite/V2HaarFullUnequalTransfer.lean#L35-L37) | def |
| [`Indefinite.LApp.Haar.Full.Unequal.tests_design_tendsto`](Indefinite/V2HaarFullUnequalTransfer.lean#L132-L141) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.mark_agreement`](Indefinite/V2HaarFullUnequalAgreement.lean#L105-L114) | theorem |
| [`Indefinite.LApp.Haar.Unequal.priorInputs`](Indefinite/V2HaarUnequalDefs.lean#L23-L25) | def |
| [`Indefinite.LApp.Haar.Unequal.weights`](Indefinite/V2HaarUnequalDefs.lean#L27-L34) | def |
| [`Indefinite.LApp.Haar.Unequal.short_measurement_support`](Indefinite/V2HaarUnequalPhysical.lean#L100-L121) | theorem |
| [`Indefinite.LApp.Haar.Full.bellXorFinal_eq`](Indefinite/V2HaarFullXorBell.lean#L193-L198) | theorem |
| [`Indefinite.LApp.Haar.Full.bellXorCorrected_eq`](Indefinite/V2HaarFullXorBell.lean#L200-L205) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.kernel_eq_observed`](Indefinite/V2HaarFullJointUnequal.lean#L78-L80) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.output_operator_eq`](Indefinite/V2HaarFullJointUnequal.lean#L29-L40) | theorem |
| [`Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq`](Indefinite/V2HaarFullJointUnequal.lean#L42-L52) | theorem |
| [`Indefinite.LApp.weighted_tests_equal_budget`](Indefinite/LAppLemma10.lean#L2392-L2405) | theorem |
| [`Indefinite.LApp.lemma10_concrete_design`](Indefinite/LAppLemma10.lean#L2140-L2332) | theorem |
| [`Indefinite.LApp.lemma10_concrete_score`](Indefinite/LAppLemma10.lean#L2334-L2363) | theorem |
| [`Indefinite.LApp.highWeightData`](Indefinite/LAppLemma10.lean#L1204-L1277) | def |
| [`Indefinite.LApp.highCu`](Indefinite/LAppLemma10.lean#L1148-L1154) | def |
| [`Indefinite.LApp.highC`](Indefinite/LAppLemma10.lean#L1156-L1162) | def |
| [`Indefinite.LApp.lemma10TwoListOn`](Indefinite/LAppLemma10.lean#L2384-L2390) | theorem |
| [`Indefinite.TC.ErrLEOnFam2`](Indefinite/TCInterfaces.lean#L994-L1011) | def |
| [`Indefinite.TC.lemma10StatementOn_of_twoListOn`](Indefinite/TCInterfaces.lean#L1247-L1278) | theorem |
| [`Indefinite.LApp.exists_weighted_design`](Indefinite/LAppDesignA.lean#L612-L651) | theorem |
| [`Indefinite.LC.haar2`](Indefinite/LCFamily2A.lean#L251-L254) | def |
| [`Indefinite.LC.WeightData.aStar`](Indefinite/LCWeights.lean#L976-L979) | def |
| [`Indefinite.V2.errLEOnFam2_of_highReduceTreeAdapt`](Indefinite/V2MixedBounds.lean#L127-L156) | theorem |
| [`Indefinite.V2.pullback_high_instance`](Indefinite/V2MixedBounds.lean#L3680-L3742) | theorem |
| [`Indefinite.LApp.Design.moment3_eq_haar`](Indefinite/V2ShadowMoments.lean#L71-L82) | theorem |
| [`Indefinite.LApp.Design.quartic_moment_haar`](Indefinite/V2ShadowMoments.lean#L84-L111) | theorem |
| [`Indefinite.LApp.Design.shadow_mean_eq_haar`](Indefinite/V2ShadowMoments.lean#L122-L143) | theorem |
| [`Indefinite.LApp.Design.shadow_second_eq_haar`](Indefinite/V2ShadowMoments.lean#L145-L166) | theorem |
| [`Indefinite.LApp.LAppDerivUVAAux.supSlotMatrix_iso_of_lt`](Indefinite/LAppDerivSupply.lean#L1934-L3192) | theorem |
| [`Indefinite.LApp.LAppDerivUVAAux.supA_mass_sum_of_le`](Indefinite/LAppDerivUSupport.lean#L274-L385) | theorem |
| [`Indefinite.LApp.LAppDerivUVAAux.sum_normSq_B_orth_eq_sup_of_le`](Indefinite/LAppDerivUSupport.lean#L1172-L1734) | theorem |
| [`Indefinite.LApp.LAppDerivUVAAux.supA_bad_mass_le_exp_of_le`](Indefinite/LAppDerivUSupport.lean#L1736-L1879) | theorem |
| [`Indefinite.LApp.LAppDerivUVAux.supSlotMatrixB'_iso`](Indefinite/LAppDerivV.lean#L11861-L12437) | theorem |
| [`Indefinite.LApp.derivU_h_sq_le`](Indefinite/LAppDerivUVA.lean#L1067-L1137) | theorem |
| [`Indefinite.LApp.derivU_sq_le`](Indefinite/LAppDerivUVA.lean#L1139-L1419) | theorem |
| [`Indefinite.LApp.derivU_le`](Indefinite/LAppDerivUVA.lean#L1421-L1449) | theorem |
| [`Indefinite.LApp.derivVG_le`](Indefinite/LAppDerivG.lean#L15584-L15822) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-18"></a>

## Lemma 18 · Identical-box reduction with fixed control

`lem:selector` · [`Indefinite.V2.selector_unified_exact`](Indefinite/V2QualifiedUB.lean#L2636-L2667)

For arbitrary A and B the same selector E on dimension 2d₀ satisfies all three conclusions. A one-call tree selects the box, mixed-unitarity is preserved when both inputs have it, and encoding followed by the fixed-`|+⟩` switch of E with itself and decoding equals the full switch as channels. The encoding, decoding and tree are chosen before A and B. Equality holds with arbitrary memory. A channel-level version also allows padding.

The selector is one channel for both calls. The circuit and its encoders precede the two unknown boxes.

<details>
<summary>Supporting declarations (2)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.selector_unified_channel`](Indefinite/V2QualifiedUB.lean#L2675-L2736) | theorem |
| [`Indefinite.V2.selectorChannelGen_congr`](Indefinite/V2QualifiedUB.lean#L1504-L1532) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-19"></a>

## Lemma 19 · One recorded measurement in Haar L²

`lem:noise-step` · [`Indefinite.V2.one_recorded_measurement_L2`](Indefinite/V2QualifiedHM.lean#L1419-L1525)

The theorem gives C = 64 when q²/d ≤ 1/10000, including the single isometry on the traceless subspace, reduced-state error and fresh versus repeated labels. The Haar L² projection fixes precisely the functions admitting the specified column-dependent representatives, up to almost-everywhere equality. The affine coefficients depend only on the other seen columns. Both implications between classes and representatives are explicit.

Equivalence of L² representatives is almost everywhere for Haar measure.

<details>
<summary>Supporting declarations (7)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.linProjL2_eq_self_iff_column_representatives`](Indefinite/V2RecordColumnRepresentative.lean#L242-L270) | theorem |
| [`Indefinite.V2.mem_dependsOnL2_iff_exists_representative`](Indefinite/V2RecordColumnRepresentative.lean#L142-L186) | theorem |
| [`Indefinite.V2.mem_dependsOnL2_iff_ae_dependsOn`](Indefinite/V2RecordColumnRepresentative.lean#L188-L198) | theorem |
| [`Indefinite.V2.HaarL2`](Indefinite/V2QualifiedHM.lean#L306-L309) | def |
| [`Indefinite.V2.dependsOnL2`](Indefinite/V2QualifiedHM.lean#L649-L654) | def |
| [`Indefinite.V2.condAffineSubspace`](Indefinite/V2QualifiedHM.lean#L1074-L1093) | def |
| [`Indefinite.V2.linProjL2_eq_starProjection`](Indefinite/V2QualifiedHM.lean#L1321-L1331) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-20"></a>

## Corollary 20 · Estimating disturbance with two devices

`cor:two-device` · [`Indefinite.V2.corollary20`](Indefinite/V2RecordPairTreesResult.lean#L55-L72)

For 0 < η < 1/2, 0 < p ≤ 1, the separation assumption is 2η < 1−1/d for MED² or 2η < √(1−1/d) for MED. The same procedure works before choosing either unknown basis. At success probability at least 2/3 the least eligible call budgets are ordered from normalized pair laws through adaptive block switches to the explicit block strategy. They lie between 1/(3p) and 4(23/η²+1)/p for MED² or 4(23/η⁴+1)/p for MED. The ordinary adaptive lower bound c(η)√d/p includes the small eligible dimensions. The readout law of the sequential experiment equals the tensor readout law, and the pair-law lower bound includes finite POVMs.

The switch budget charges each individual oracle call in a block. The filter on dimensions is strict.

<details>
<summary>Supporting declarations (28)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.pairTrialTree_event`](Indefinite/V2RecordPairTreesResult.lean#L19-L41) | theorem |
| [`Indefinite.V2.PairSwitchTree.povm_lower_bound`](Indefinite/V2RecordPairTreesPOVM.lean#L89-L100) | theorem |
| [`Indefinite.V2.blockEstimationFeasible.to_tree`](Indefinite/V2RecordPairTreesResult.lean#L43-L53) | theorem |
| [`Indefinite.V2.PairSwitchTree`](Indefinite/V2RecordPairTrees.lean#L21-L38) | inductive |
| [`Indefinite.V2.PairSwitchTree.gate`](Indefinite/V2RecordPairTrees.lean#L56-L61) | def |
| [`Indefinite.V2.PairSwitchTree.gate_blocks`](Indefinite/V2RecordPairTrees.lean#L63-L69) | theorem |
| [`Indefinite.V2.PairSwitchTree.route`](Indefinite/V2RecordPairTrees.lean#L77-L80) | def |
| [`Indefinite.V2.PairSwitchTree.channel`](Indefinite/V2RecordPairTrees.lean#L99-L103) | def |
| [`Indefinite.V2.PairSwitchTree.toPairLaw`](Indefinite/V2RecordPairTrees.lean#L363-L377) | def |
| [`Indefinite.V2.PairSwitchTree.estimate_lower_bound`](Indefinite/V2RecordPairTrees.lean#L388-L405) | theorem |
| [`Indefinite.V2.pairTrialTree`](Indefinite/V2RecordPairTreesTrial.lean#L148-L151) | def |
| [`Indefinite.V2.PairSwitchTree.povmLaw_estimates_iff`](Indefinite/V2RecordPairTreesPOVM.lean#L72-L86) | theorem |
| [`Indefinite.V2.two_device_adaptive_minima`](Indefinite/V2RecordPairTreesCost.lean#L53-L69) | theorem |
| [`Indefinite.V2.pairTreeFeasible`](Indefinite/V2RecordPairTreesCost.lean#L28-L32) | def |
| [`Indefinite.V2.pairEstimationFeasible`](Indefinite/V2RecordPairTreesMinimum.lean#L26-L28) | def |
| [`Indefinite.V2.blockEstimationFeasible`](Indefinite/V2RecordPairTreesMinimum.lean#L30-L33) | def |
| [`Indefinite.V2.separated`](Indefinite/V2Interface.lean#L389-L392) | def |
| [`Indefinite.V2.PairLaw`](Indefinite/V2Interface.lean#L408-L412) | inductive |
| [`Indefinite.V2.OrdinaryEstimateTarget`](Indefinite/V2Interface.lean#L394-L404) | def |
| [`Indefinite.V2.fourier_med2`](Indefinite/V2TwoDeviceEstimate.lean#L164-L170) | theorem |
| [`Indefinite.V2.pair_estimate_lower_bound`](Indefinite/V2TwoDeviceEstimate.lean#L313-L379) | theorem |
| [`Indefinite.V2.tree_to_pairLaw`](Indefinite/V2TwoDeviceEstimate.lean#L563-L577) | def |
| [`Indefinite.V2.ordinary_estimate_lower_bound`](Indefinite/V2TwoDeviceEstimate.lean#L685-L703) | theorem |
| [`Indefinite.V2.blockSwitch_to_pairLaw_prob_eq`](Indefinite/V2TwoDeviceEstimate.lean#L838-L871) | theorem |
| [`Indefinite.V2.switch_estimate_upper_bound`](Indefinite/V2TwoDeviceEstimate.lean#L1068-L1106) | theorem |
| [`Indefinite.V2.queryProcess_to_pairLaw`](Indefinite/V2PairProcess.lean#L52-L70) | def |
| [`Indefinite.V2.queryProcess_to_pairLaw_event`](Indefinite/V2PairProcess.lean#L72-L83) | theorem |
| [`Indefinite.V2.queryProcess_estimate_lower_bound`](Indefinite/V2PairProcess.lean#L85-L103) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)

<a id="entry-21"></a>

## Proposition 21 · An ordinary test of measurement mixtures

`prop:ordinary` · [`Indefinite.V2.proposition21`](Indefinite/V2RecordVisibility.lean#L61-L111)

For d ≥ 2 and 0 < p ≤ 1 one ordinary finite-memory tree is chosen before A and B. Measurement mixtures allow arbitrary probability measures on the unitary group. Visibility equals the double integral of MED² for independent draws. The test on the noisy devices separates unnoised visibility 0 from ≥ 1/4 with success ≥ 2/3 and at most C√d log(d)/p total calls. With the same device in both slots, the two cases have visibility 0 and (d−1)/(d+1) ≥ 1/3. In particular the endpoint 1/3 is included at d = 2.

Visibility averages independent draws. The 1/4 promise threshold and the stronger 1/3 Haar endpoint are distinct.

<details>
<summary>Supporting declarations (10)</summary>

| Declaration | Kind |
| --- | --- |
| [`Indefinite.V2.meanDisturbance_eq_visibility`](Indefinite/V2RecordVisibility.lean#L23-L28) | theorem |
| [`Indefinite.V2.fresh_basis_visibility`](Indefinite/V2RecordVisibility.lean#L43-L59) | theorem |
| [`Indefinite.V2.meanDisturbance`](Indefinite/V2RecordVisibility.lean#L19-L21) | def |
| [`Indefinite.V2.fixed_basis_visibility`](Indefinite/V2RecordVisibility.lean#L30-L36) | theorem |
| [`Indefinite.V2.freshBasisLaw`](Indefinite/V2RecordVisibility.lean#L38-L41) | def |
| [`Indefinite.IsMeasurementMixture`](Indefinite/OrdinaryTest.lean#L26-L29) | def |
| [`Indefinite.ordinary_test`](Indefinite/OrdinaryTest.lean#L31-L55) | theorem |
| [`Indefinite.ordinary_test_noise`](Indefinite/OrdinaryTest.lean#L67-L100) | theorem |
| [`Indefinite.OrdTest.otMix_visibility`](Indefinite/OTMixInt.lean#L233-L249) | theorem |
| [`Indefinite.visibility_twirledDephasing`](Indefinite/BlockTest.lean#L162-L170) | theorem |

</details>

[Back to the index](#from-the-paper-to-lean)
