import Indefinite.V2HaarLemma17
import Indefinite.V2HaarOrder
import Indefinite.V2HaarUnequal
import Indefinite.V2HaarUnequalOrder
import Lean

/-!
# Compiled dependency audit for the manuscript

Search by module so that private and compiler-generated constants are included.
The data graph includes imported project declaration types, definition values and
opaque values. The proof graph additionally follows the bodies of theorems.
Positive data controls also skip edges to named theorems, so a proof field's signature
cannot witness a required computational dependency. A standalone theorem's own type
is always checked. Unequal-budget modules must be listed explicitly.

External targets explicitly named by a control are retained as graph leaves.
Only declarations originating in Indefinite are traversed. The audited modules begin with Indefinite.V2Haar.
All paths are computed from elaborated constant names, independently of source spellings.
-/

open Lean Elab Command

namespace ManuscriptDependencyAudit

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

def original : List Name :=
  [`Indefinite.LApp.transferWeight, `Indefinite.LApp.transNormalizer,
   `Indefinite.LApp.transU, `Indefinite.LApp.transJ, `Indefinite.LApp.transJPlus,
   `Indefinite.LApp.transURef, `Indefinite.LApp.transJRef, `Indefinite.LApp.transUOut,
   `Indefinite.LApp.transJOut, `Indefinite.LApp.highCu, `Indefinite.LApp.highC,
   `Indefinite.LApp.highWeightData]

def finite : List Name :=
  [`Indefinite.LApp.Design, `Indefinite.LApp.SampleSeq, `Indefinite.LApp.SampleRec,
   `Indefinite.LApp.regKraus, `Indefinite.LC.WeightData, `Indefinite.LApp.sampleDevice,
   `Indefinite.LApp.Cu, `Indefinite.LApp.Cv, `Indefinite.LApp.Ci,
   `Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.Sampled.transJRef,
   `Indefinite.LApp.Sampled.transURef, `Indefinite.LApp.Sampled.transJOut,
   `Indefinite.LApp.Sampled.transUOut]

/-- Modules for the unequal-budget variant may use transferred weights. They remain
in the graph, so a path from an equal-budget root through them is still detected. -/
def transferredModules : List Name :=
  [`Indefinite.V2HaarUnequalDefs, `Indefinite.V2HaarUnequalContinuity, `Indefinite.V2HaarUnequalAnalytic, `Indefinite.V2HaarUnequalCompress, `Indefinite.V2HaarUnequalTransfer, `Indefinite.V2HaarUnequalNorms, `Indefinite.V2HaarUnequal, `Indefinite.V2HaarUnequalOrder]

def endpoints : List Name :=
  [`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.Sampled.costtwo_L_trans, `Indefinite.LApp.Sampled.costtwo_L_trans_prefix, `Indefinite.LApp.Sampled.output_norm, `Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.tests, `Indefinite.LApp.Haar.order_identities, `Indefinite.LApp.Haar.M_second_eq, `Indefinite.LApp.Haar.M_first_mul_alignSecond, `Indefinite.LApp.Sampled.norm_bounds, `Indefinite.LApp.Sampled.weighted_tests_equal_design, `Indefinite.LApp.Haar.norm_bounds, `Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.Haar.Unequal.order_identities, `Indefinite.LApp.Haar.Unequal.M_second_eq, `Indefinite.LApp.Haar.Unequal.tests, `Indefinite.LApp.Haar.Unequal.haar_norm_bounds, `Indefinite.LApp.Haar.Unequal.weighted_tests_explicit]

def pureHaar : List Name :=
  [`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.tests, `Indefinite.LApp.Haar.order_identities, `Indefinite.LApp.Haar.M_second_eq, `Indefinite.LApp.Haar.M_first_mul_alignSecond, `Indefinite.LApp.Haar.norm_bounds, `Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.Haar.Unequal.order_identities, `Indefinite.LApp.Haar.Unequal.M_second_eq, `Indefinite.LApp.Haar.Unequal.tests, `Indefinite.LApp.Haar.Unequal.haar_norm_bounds, `Indefinite.LApp.Haar.Unequal.weighted_tests_explicit]

def requirements : List (Name × Name × Bool) :=
  [(`Indefinite.LApp.Sampled.transURef, `Indefinite.LApp.Ui, false),
   (`Indefinite.LApp.Sampled.transJRef, `Indefinite.LApp.Ji, false),
   (`Indefinite.LApp.Sampled.transUOut, `Indefinite.LApp.Ui, false),
   (`Indefinite.LApp.Sampled.transJOut, `Indefinite.LApp.Ji, false),
   (`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.Sampled.highCu, false),
   (`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.Sampled.highC, false),
   (`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.Cu, false),
   (`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.Cv, false),
   (`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.ci, false),
   (`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.Ci, false),
   (`Indefinite.LApp.Sampled.highWeightData, `Indefinite.LApp.regKraus, false),
   (`Indefinite.LApp.Haar.tests, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.tests, `Indefinite.LApp.Haar.unitLaw, false),
   (`Indefinite.LApp.Haar.tests, `Indefinite.LC.haar, false),
   (`Indefinite.LApp.Haar.tests, `QIT.unitaryHaarMeasure, false),
   (`Indefinite.LApp.Haar.tests, `MeasureTheory.integral, false),
   (`Indefinite.LApp.Haar.tests, `MeasureTheory.Measure.pi, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.filterInv, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.normU, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.rFilt, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.dirK, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.contribution, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.rawEnv, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.sandwich, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.mark, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.first, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.second, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.varW, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.varU, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.varV, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.varG, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.Weights.opU, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.Weights.opD, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.Weights.jOut, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.Weights.jRef, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Haar.Weights.ePair, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.calibScalar, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.normWeight, false),
   (`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.shadow, false),
   (`Indefinite.LApp.Haar.M_second_eq, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.M_second_eq, `Indefinite.LC.alignSecond, false),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.Coeff.aStar, false),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.Coeff.normW, false),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.Coeff.normFirst, false),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.Coeff.normSecond, false),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.TC.ErrLEOnFam2, false),
   (`Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.transferWeight, false),
   (`Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.transNormalizer, false),
   (`Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.Haar.filterInv, false),
   (`Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.Haar.rFilt, false),
   (`Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.Haar.Unequal.priorInputs, false),
   (`Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.Haar.rawEnv, false),
   (`Indefinite.LApp.Haar.Unequal.kernel, `Indefinite.LApp.Haar.rawTests, false),
   (`Indefinite.LApp.Haar.Unequal.M_second_eq, `Indefinite.LApp.Haar.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Unequal.M_second_eq, `Indefinite.LC.alignSecond, false),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `QIT.unitaryHaarMeasure, false),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `MeasureTheory.Measure.pi, false),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `MeasureTheory.integral, false),
   (`Indefinite.LApp.Sampled.costtwo_L_trans, `Indefinite.LApp.costtwo_L_countLE, true),
   (`Indefinite.LApp.Sampled.costtwo_L_trans_prefix, `Indefinite.LApp.costtwo_L_prefix, true),
   (`Indefinite.LApp.Haar.order_identities, `Indefinite.LApp.Haar.tests_mem, true),
   (`Indefinite.LApp.Haar.order_identities, `Indefinite.LC.M_second_eq, true),
   (`Indefinite.LApp.Haar.order_identities, `Indefinite.LC.M_first_mul_alignSecond, true),
   (`Indefinite.LApp.Haar.order_identities, `Indefinite.LC.parityZ_comm_Mfirst, true),
   (`Indefinite.LApp.Haar.order_identities, `Indefinite.LC.parityZ_comm_Msecond, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Sampled.weighted_tests_equal_design, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Sampled.highWeightData, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.tests_mem_closed, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.tests_design_tendsto, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.design_kernel_eq_weight, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Haar.exists_design_approx, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.weighted_score_ge_of_error, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Sampled.norm_bounds, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Sampled.derivU_le_equal, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.Sampled.derivVG_le, true),
   (`Indefinite.LApp.Haar.norm_bounds, `Indefinite.LApp.Sampled.norm_bounds, true),
   (`Indefinite.LApp.Haar.norm_bounds, `Indefinite.LApp.Haar.tests_mem, true),
   (`Indefinite.LApp.Haar.norm_bounds, `Indefinite.LApp.Haar.integral_mem_of_design, true),
   (`Indefinite.LApp.Haar.Unequal.order_identities, `Indefinite.LApp.Haar.Unequal.tests_mem, true),
   (`Indefinite.LApp.Haar.Unequal.order_identities, `Indefinite.LC.M_second_eq, true),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Unequal.tests_mem, true),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Unequal.design_kernel_eq_weight, true),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.integral_mem_of_design, true),
   (`Indefinite.LApp.Haar.Unequal.weighted_tests_explicit, `Indefinite.LApp.highWeightData, true)]

def prohibitions : List (Name × Name × Bool) :=
  [(`Indefinite.LApp.Haar.kernel, `Indefinite.LApp.Sampled.highWeightData, false),
   (`Indefinite.LApp.Sampled.output_norm, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.order_identities, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.norm_bounds, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.norm_bounds, `Indefinite.LApp.Haar.lemma17, true),
   (`Indefinite.LApp.Sampled.norm_bounds, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Sampled.norm_bounds, `Indefinite.LApp.Haar.lemma17, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.transferWeight, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.transNormalizer, true),
   (`Indefinite.LApp.Haar.lemma17, `Indefinite.LApp.highWeightData, true),
   (`Indefinite.LApp.Haar.Unequal.order_identities, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.Unequal.haar_norm_bounds, `Indefinite.TC.ErrLEOnFam2, true)]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let data := env.header.moduleData
  unless mods.size == data.size do throwError "mismatched module tables"
  let mut project : Std.HashSet Name := {}
  let mut roots : Array Name := #[]
  let mut unequal : Std.HashSet Name := {}
  let mut theoremNames : Std.HashSet Name := {}
  let mut publicDefs : Std.HashSet Name := {}
  let mut nMods := 0
  for i in [:mods.size] do
    let m := mods[i]!
    let here := m.toString.startsWith "Indefinite.V2Haar"
    if here || (`Indefinite).isPrefixOf m then
      if here then nMods := nMods + 1
      for c in data[i]!.constants do
        project := project.insert c.name
        if c matches .thmInfo _ then theoremNames := theoremNames.insert c.name
        if here then
          roots := roots.push c.name
          if transferredModules.contains m then unequal := unequal.insert c.name
          if !(isPrivateName c.name || c.name.isInternal) &&
              ((c matches .defnInfo _) || (c matches .opaqueInfo _)) then
            publicDefs := publicDefs.insert c.name
  if roots.isEmpty then throwError "empty manuscript module set"
  for m in transferredModules do
    unless m.toString.startsWith "Indefinite.V2Haar" && mods.contains m do
      throwError "requested unequal-budget module {m} is absent or outside Indefinite.V2Haar"
  for n in endpoints ++ pureHaar do
    unless roots.contains n do throwError "unrecognized manuscript endpoint {n}"
  let mut leaves : Std.HashSet Name := {}
  for (x,y,_) in requirements ++ prohibitions do
    unless roots.contains x && (env.find? y).isSome do
      throwError "invalid control, check {x} and {y}"
    unless project.contains y do leaves := leaves.insert y
  let mut seen : Std.HashSet Name := {}
  let mut work := roots
  let mut vals : ReverseEdges := {}
  let mut direct : ReverseEdges := {}
  let mut full : ReverseEdges := {}
  let mut queueIndex := 0
  let mut nThms := 0
  let mut nDefs := 0
  let mut nTypes := 0
  let mut nValues := 0
  let mut nProofs := 0
  while queueIndex < work.size do
    let n := work[queueIndex]!
    queueIndex := queueIndex + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "missing project constant {n}"
    let types := c.type.getUsedConstants
    let values : Array Name := match c with
      | .defnInfo d => d.value.getUsedConstants
      | .opaqueInfo d => d.value.getUsedConstants
      | _ => #[]
    let proofs : Array Name := match c with
      | .thmInfo d => d.value.getUsedConstants
      | _ => #[]
    if c matches .thmInfo _ then nThms := nThms + 1
    if (c matches .defnInfo _) || (c matches .opaqueInfo _) then nDefs := nDefs + 1
    for d in types do
      if project.contains d || leaves.contains d then
        nTypes := nTypes + 1
        vals := record vals n d
        unless theoremNames.contains d do direct := record direct n d
        full := record full n d
        if project.contains d && !seen.contains d then work := work.push d
    for d in values do
      if project.contains d || leaves.contains d then
        nValues := nValues + 1
        vals := record vals n d
        unless theoremNames.contains d do direct := record direct n d
        full := record full n d
        if project.contains d && !seen.contains d then work := work.push d
    for d in proofs do
      if project.contains d || leaves.contains d then
        nProofs := nProofs + 1
        full := record full n d
        if project.contains d && !seen.contains d then work := work.push d
  IO.println s!"SCOPE manuscript_modules={nMods} manuscript_decls={roots.size} public_defs={publicDefs.size} reachable_project_decls={seen.size} reachable_defs={nDefs} reachable_theorems={nThms}"
  IO.println s!"EDGES types={nTypes} data_values={nValues} proof_bodies={nProofs}"
  let targetNames := original.filter fun n => project.contains n
  IO.println s!"TRANSFER imported_blocked={targetNames}"
  IO.println s!"UNEQUAL modules={transferredModules} declarations={unequal.size}"
  let valPaths := parents vals original
  let dataPaths := parents direct original
  let allPaths := parents full original
  let finPaths := parents vals finite
  let mut dataIssues := 0
  let mut publicIssues := 0
  let mut proofHits := 0
  let mut directIssues := 0
  let mut unequalData := 0
  let mut unequalProof := 0
  let mut pureIssues := 0
  let mut controlFailures := 0
  for n in roots do
    if unequal.contains n then
      if valPaths.contains n then unequalData := unequalData + 1
      else if allPaths.contains n then unequalProof := unequalProof + 1
      continue
    if dataPaths.contains n then directIssues := directIssues + 1
    if valPaths.contains n then
      dataIssues := dataIssues + 1
      if publicDefs.contains n then publicIssues := publicIssues + 1
      if dataIssues ≤ 25 || publicDefs.contains n then
        IO.println s!"TYPE_OR_DATA via_named_theorem_signature={!dataPaths.contains n} {route valPaths n}"
    else if allPaths.contains n then
      proofHits := proofHits + 1
      if proofHits ≤ 10 then IO.println s!"PROOF_ONLY {route allPaths n}"
  IO.println s!"UNEQUAL_PATHS transfer_type_or_data={unequalData} transfer_proof_only={unequalProof}"
  for n in endpoints do
    IO.println s!"ENDPOINT {n} unequal={unequal.contains n} transfer_direct={dataPaths.contains n} transfer_type_or_data={valPaths.contains n} transfer_full={allPaths.contains n}"
    if valPaths.contains n then IO.println s!"ENDPOINT_DATA_PATH {route valPaths n}"
    if allPaths.contains n then IO.println s!"ENDPOINT_FULL_PATH {route allPaths n}"
  for n in pureHaar do
    IO.println s!"HAAR {n} finite_carrier_type_or_data={finPaths.contains n}"
    if finPaths.contains n then
      pureIssues := pureIssues + 1
      IO.println s!"HAAR_PATH {route finPaths n}"
  for (x,y,proof) in requirements do
    -- Positive data controls cannot succeed solely through a proof field's signature.
    let graph := if proof then full else direct
    let witness := parents graph [y]
    let ok := witness.contains x
    IO.println s!"CONTROL include_proofs={proof} present={ok} {x} to {y} path={route witness x}"
    unless ok do controlFailures := controlFailures + 1
  let mut forbiddenHits := 0
  for (x,y,proof) in prohibitions do
    let graph := if proof then full else vals
    let witness := parents graph [y]
    let absent := !witness.contains x
    IO.println s!"EXCLUSION include_proofs={proof} absent={absent} {x} to {y} path={route witness x}"
    unless absent do forbiddenHits := forbiddenHits + 1
  IO.println s!"TOTAL transfer_direct={directIssues} transfer_type_or_data={dataIssues} public_defs_affected={publicIssues} transfer_proof_only={proofHits} finite_carrier_in_haar={pureIssues} failed_positive_controls={controlFailures} failed_exclusions={forbiddenHits}"
  if dataIssues + pureIssues + controlFailures + forbiddenHits > 0 then
    throwError "definition audit flagged one or more paths for review"

end ManuscriptDependencyAudit
