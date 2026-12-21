import Indefinite

/-!
# The 21 numbered results in the December 2026 manuscript

Open a declaration below in a Lean editor to inspect its statement or jump to
the proof. THEOREMS.md lists the supporting results and the model assumptions.
This file adds no definitions. The project root imports all proof modules.
-/

-- Theorem 1 · Exact simulation of a two-unitary mixture  [thm:exact-simulation]
#check Indefinite.V2.simulationQueryCost_zero
#check Indefinite.exact_simulation

-- Theorem 2 · Approximate simulation and identical oracles  [thm:simulation-summary]
#check Indefinite.V2.theorem2_from_paths
#check Indefinite.V2.identical_from_path_tests
#check Indefinite.V2.threeBatchAt_explicit

-- Theorem 3 · Minimax error for two separate budgets  [thm:separate]
#check Indefinite.V2.simulationMinimaxError_bounds_from_paths
#check Indefinite.V2.separate_channels_lower_from_paths

-- Theorem 4 · Fixed dephasing versus a fresh basis  [thm:c6]
#check Indefinite.V2.theorem4_v2
#check Indefinite.V2.blockSwitchTree_min_call_bounds

-- Theorem 5 · The three-batch circuit  [thm:ub-three-batch]
#check Indefinite.three_batch_simulation
#check Indefinite.ThreeBatch.exists_tree

-- Lemma 6 · The discarded orthogonal remainder  [lem:orth-rem]
#check Indefinite.V2.orthogonal_discarded_remainder

-- Proposition 7 · One A call and an exact branch  [prop:one-A]
#check Indefinite.UB.oneA_exact_branch

-- Lemma 8 · A backward test under the mixed-unitary promise  [lem:backward]
#check Indefinite.V2.backward_mixed_full_pauli
#check Indefinite.V2.BackwardMixedFullPauliTarget

-- Proposition 9 · Fixed-error lower bound for mixtures  [prop:fixed-error]
#check Indefinite.V2.fixed_mixed_lower_bound
#check Indefinite.V2.fixed_uniform_lower_bound

-- Lemma 10 · One hidden measurement basis across calls  [lem:noise-comparison]
#check Indefinite.hidden_measurement_haar
#check Indefinite.hidden_measurement_fixed

-- Lemma 11 · The trace-one distribution and clipped moments  [lem:ub-ports]
#check Indefinite.V2.wishart_traceOne_clipped_moments_uniform

-- Lemma 12 · The crossing estimate with spectator registers  [lem:upper-crossing]
#check Indefinite.UB.lemma11

-- Lemma 13 · Finite products of crossing operators  [lem:crossing-final]
#check Indefinite.UB.twoProgOf_finite_word_bounds

-- Proposition 14 · A fixed Bell input for rank at most two  [prop:qubit]
#check Indefinite.qubit_cubic_lower_bound

-- Lemma 15 · The mixed-unitary family and incoming flags  [lem:mixed-unitary]
#check Indefinite.V2.PathZero.exact_low_pair
#check Indefinite.LApp.Haar.physical17_oracleLaw

-- Lemma 16 · A weighted test on ordered call pairs  [lem:locations]
#check Indefinite.V2.lemma16_bell
#check Indefinite.V2.LowBellPairsOn

-- Lemma 17 · The sampled mark score and three variations  [lem:adaptive]
#check Indefinite.LApp.Haar.Full.lemma17_records
#check Indefinite.LApp.Haar.Full.lemma17
#check Indefinite.LApp.Haar.Full.tests_on_records

-- Lemma 18 · Identical-box reduction with fixed control  [lem:selector]
#check Indefinite.V2.selector_unified_exact
#check Indefinite.V2.selector_unified_channel

-- Lemma 19 · One recorded measurement in Haar L²  [lem:noise-step]
#check Indefinite.V2.one_recorded_measurement_L2
#check Indefinite.V2.linProjL2_eq_self_iff_column_representatives

-- Corollary 20 · Estimating disturbance with two devices  [cor:two-device]
#check Indefinite.V2.corollary20
#check Indefinite.V2.pairTrialTree_event

-- Proposition 21 · An ordinary test of measurement mixtures  [prop:ordinary]
#check Indefinite.V2.proposition21
#check Indefinite.V2.meanDisturbance_eq_visibility
