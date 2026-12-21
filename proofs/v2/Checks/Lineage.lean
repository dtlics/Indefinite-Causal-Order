import Indefinite.V2MainTwo
import Indefinite.V2SepEnd
import Indefinite.V2HaarCostPath
import Indefinite.V2HaarManuscript17
import Indefinite.V2HaarLowFullXor
import Indefinite.V2HaarFullPhysicalOrder
import Lean

/-!
# Proof paths from literal definitions to the query lower bound

Compute dependency paths using the elaborated environment. Traverse project
types, values, opaque values and proof bodies, including private definitions.
A result cited only in a comment or imported file cannot pass this check.
-/

open Lean Elab Command
namespace QueryBoundAudit

abbrev ReverseEdges := Std.HashMap Name (Array Name)
abbrev Parents := Std.HashMap Name Name

def record (g : ReverseEdges) (src dst : Name) : ReverseEdges :=
  g.insert dst ((g.getD dst #[]).push src)

/-- Breadth-first predecessors from any target to all declarations that depend on one. -/
def parents (g : ReverseEdges) (targets : List Name) : Parents := Id.run do
  let mut seen : Parents := {}
  let mut queue := targets.toArray
  for n in queue do
    seen := seen.insert n n
  let mut i := 0
  while i < queue.size do
    let parent := queue[i]!
    i := i + 1
    for child in g.getD parent #[] do
      unless seen.contains child do
        seen := seen.insert child parent
        queue := queue.push child
  return seen

def route (prev : Parents) (start : Name) : String := Id.run do
  let mut parts := #[start.toString]
  let mut n := start
  while true do
    let some nxt := prev.get? n | return "none"
    if n == nxt then break
    n := nxt
    parts := parts.push n.toString
  return String.intercalate " -> " parts.toList


def instructions : List (Name × List Name × List Name) := [
  (`Indefinite.V2.theorem2_from_paths,
    [`Indefinite.V2.identical_all_from_paths, `Indefinite.V2.identical_from_path_tests,
     `Indefinite.V2.identicalPlusError_eq, `Indefinite.V2.identicalPlusError_le,
     `Indefinite.V2.backward_mixed_full_pauli, `Indefinite.LApp.Haar.Full.lemma17,
     `Indefinite.LApp.LowFull.mean_ge_full, `Indefinite.LC.small_dim_lower_bound,
     `Indefinite.qubit_cubic_lower_bound, `Indefinite.V2.simulationQueryCost_minimum,
     `Indefinite.UB.three_batch_exists, `Indefinite.ThreeBatch.exists_tree,
     `Indefinite.V2.threeBatchAt_explicit, `Indefinite.V2.ThreeBatchAt.feasible],
    [`Indefinite.V2.simulationQueryCost_bounds, `Indefinite.simulation_lower_bound_plus,
     `Indefinite.simulation_lower_bound, `Indefinite.TC.pairsBound,
     `Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.highWeightData, `Indefinite.LApp.transNormalizer]),
  (`Indefinite.V2.simulationMinimaxError_bounds_from_paths,
    [`Indefinite.V2.separate_channels_lower_from_paths, `Indefinite.V2.separate_budgets_lower_from_paths,
     `Indefinite.V2.separateLarge_from_paths, `Indefinite.V2.regime_low_sep_from_paths,
     `Indefinite.V2.regime_high_sep_from_paths, `Indefinite.V2.unequal_path_response_bound,
     `Indefinite.LApp.Haar.Full.Unequal.weighted_tests_integrable,
     `Indefinite.LApp.Haar.Full.abs_star_loss, `Indefinite.LApp.Haar.Full.Unequal.mark_agreement,
     `Indefinite.LApp.LowFull.sigma_insert_of_pathZero, `Indefinite.LApp.LowFull.normM_le_CLemma9,
     `Indefinite.LApp.LowFull.wrong_L2_le, `Indefinite.LApp.separate_small_dim,
     `Indefinite.LApp.highWeightData, `Indefinite.LApp.transNormalizer, `Indefinite.TC.separate_budgets_upper',
     `Indefinite.V2.le_simulationMinimaxError_iff, `Indefinite.V2.error_eq_of_representatives],
    [`Indefinite.V2.simulationMinimaxError_bounds, `Indefinite.TC.separate_budgets_lower',
     `Indefinite.TC.separateLarge, `Indefinite.TC.lemma9TwoList, `Indefinite.TC.lemma10TwoList,
     `Indefinite.LApp.regime_low_sep, `Indefinite.LApp.regime_high_sep]),
  (`Indefinite.V2.identical_from_path_tests,
    [`Indefinite.V2.backward_mixed_full_pauli, `Indefinite.V2.BackwardMixedTarget.cubic,
     `Indefinite.V2.simulation_lower_bound_plus_uniform_of_mixed,
     `Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.abs_signed_loss,
     `Indefinite.LApp.Haar.Full.abs_star_loss, `Indefinite.LApp.Haar.regime2_from_path17,
     `Indefinite.LApp.LowFull.tagged_pairs_of_path_zero,
     `Indefinite.LApp.LowFull.mean_ge_full, `Indefinite.LApp.LowFull.scaled_instance_of_lowTest2_of_pathZero,
     `Indefinite.LC.cube_mul_err_of_instance_of_error],
    [`Indefinite.V2.backward_mixed_target, `Indefinite.V2.small_error_mixed_8n,
     `Indefinite.V2.simulation_lower_bound_mixed, `Indefinite.LApp.Haar.lemma17,
     `Indefinite.LApp.highWeightData, `Indefinite.LApp.transNormalizer]),
  (`Indefinite.V2.full_pauli_high,
    [`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.norm_bounds,
     `Indefinite.LApp.Haar.Full.signed_loss],
    [`Indefinite.LApp.transferWeight, `Indefinite.LApp.transNormalizer, `Indefinite.LApp.highWeightData, `Indefinite.LApp.Haar.lemma17]),
  (`Indefinite.V2.fixed_mixed_lower_bound_padded,
    [`Indefinite.LApp.transferWeight, `Indefinite.LApp.weightRAt_bounds],
    [`Indefinite.LApp.transNormalizer, `Indefinite.LApp.highWeightData]),
  (`Indefinite.V2.lemma16_xor,
    [`Indefinite.V2.lemma16, `Indefinite.V2.PathZero.exact_low_pair,
     `Indefinite.LApp.LowFull.mean_ge_full, `Indefinite.LApp.LowFull.normM_le_CLemma9,
     `Indefinite.LApp.LowFull.pullback_low_unsigned], []),
  (`Indefinite.LApp.Haar.Full.lemma17_records,
    [`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.lemma17,
     `Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity,
     `Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.weightedScoreBoth_ge,
     `Indefinite.LApp.Haar.Full.tests_design_tendsto, `Indefinite.LApp.Haar.Full.xorGood_tests_iff,
     `Indefinite.LApp.Haar.physical17_oracleLaw],
    [`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.highWeightData,
     `Indefinite.LApp.transferWeight, `Indefinite.LApp.transNormalizer]),
  (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit,
    [`Indefinite.LApp.highWeightData, `Indefinite.LApp.transferWeight, `Indefinite.LApp.transNormalizer,
     `Indefinite.LApp.Haar.Full.Unequal.tests], [])
]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let data := env.header.moduleData
  let mut project : Std.HashSet Name := {}
  for i in [:mods.size] do
    let m := mods[i]!
    if (`Indefinite).isPrefixOf m || (`Manuscript).isPrefixOf m then
      for c in data[i]!.constants do
        project := project.insert c.name
  let mut ok := 0
  let mut excluded := 0
  let mut failures := 0
  for (root, required, forbidden) in instructions do
    for n in root :: required ++ forbidden do
      unless project.contains n do throwError "missing declared endpoint {n}"
    let mut graph : ReverseEdges := {}
    let mut todo := #[root]
    let mut seen : Std.HashSet Name := {}
    let mut offset := 0
    while offset < todo.size do
      let n := todo[offset]!
      offset := offset + 1
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "missing constant {n}"
      let body := match c with
        | .defnInfo d => d.value.getUsedConstants
        | .opaqueInfo d => d.value.getUsedConstants
        | .thmInfo d => d.value.getUsedConstants
        | _ => #[]
      for k in c.type.getUsedConstants ++ body do
        if project.contains k then
          graph := record graph n k
          if !seen.contains k then todo := todo.push k
    IO.println s!"TRACED {root} declarations={seen.size}"
    for n in required do
      let p := parents graph [n]
      let yes := p.contains root
      if yes then ok := ok + 1 else failures := failures + 1
      IO.println s!"REQUIRED {root} -> {n} present={yes} path={route p root}"
    for n in forbidden do
      let yes := !(seen.contains n)
      if yes then excluded := excluded + 1 else failures := failures + 1
      IO.println s!"EXCLUDED {root} -> {n} absent={yes} path={route (parents graph [n]) root}"
  IO.println s!"LINEAGE required={ok} excluded={excluded} failures={failures}"
  if failures != 0 then throwError "query proof dependency failure"
end QueryBoundAudit
