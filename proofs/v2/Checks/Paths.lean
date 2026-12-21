import Indefinite.V2HaarFullPhysical17
import Indefinite.V2HaarFullObserved
import Indefinite.V2HaarFullJointOperators
import Indefinite.V2HaarFullUnequal
import Indefinite.V2HaarFullJointUnequal
import Indefinite.V2RecordPhysical17
import Indefinite.V2HaarRegime
import Indefinite.V2HaarFullJointLaw
import Indefinite.V2HaarManuscript17
import Lean

/-!
# Compiled dependency audit for the path-only tests

Search by module so that private and compiler-generated constants are included.
The data graph includes imported project declaration types, definition values and
opaque values. The proof graph additionally follows the bodies of theorems.
Positive data controls also skip edges to named theorems, so a proof field's signature
cannot witness a required computational dependency. A standalone theorem's own type
is always checked. The unequal-budget scope is set by declaration, including inside shared modules.

External targets explicitly named by a control are retained as graph leaves.
Only declarations originating in Indefinite are traversed. Roots are the imported Indefinite.V2Haar and Indefinite.V2Record modules.
All paths are computed from elaborated constant names, independently of source spellings.
-/

/-
The following definitional equalities pin down the control factors. In
particular a rank-one control projector would make this script fail to compile.
-/
open Matrix QIT
open scoped Kronecker

section
open Indefinite Indefinite.LC Indefinite.LApp.Haar
variable {k D : ℕ} (S : TC.Sectors k D)
example : Full.ctrlPathProj S =
    ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (Ref k)) := rfl
example : Full.ctrlBotProj S =
    ((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .bot) ⊗ₖ (1 : CMatrix (Ref k)) := rfl
example (π : Bool) (θ : Theta2 k) : Full.corr S π θ =
    ((1 : CMatrix (Fin 2)) ⊗ₖ wtCorrTarget S π θ) ⊗ₖ (1 : CMatrix (Ref k)) := rfl
variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
example : Full.OutputTest.path P S .mark =
    outRefOp P (Lab2 k) (Lab2 k) (Full.ctrlBotProj S) := rfl
example : Full.OutputTest.path P S .first =
    outRefOp P (Lab2 k) (Lab2 k) (Full.ctrlPathProj S) := rfl
example : Full.OutputTest.path P S .second =
    outRefOp P (Lab2 k) (Lab2 k) (Full.ctrlPathProj S) := rfl
example (b : Fin P.L → Bool) (y : Inputs k P.L) :
    Full.cook P S b y = Full.sandwich P S (rawRef b y.1) (rawOut P b y.1)
      (rawTests P S (weights b y)) := rfl
example (θ : ℝ) (b : Fin P.L → Bool) (y : Inputs k P.L) :
    Full.Unequal.cook P S θ b y = Full.sandwich P S (rawRef b y.1) (rawOut P b y.1)
      (rawTests P S (Unequal.weights P.pattern θ b y)) := rfl
end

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

/-- Only declarations of the unequal-budget variant may use transferred weights. They remain
in the graph, so a path from an equal-budget root through them is still detected. -/
def separate : List Name :=
  [`Indefinite.LApp.Haar.Full.ofWeight_MW_eq_unequal,
   `Indefinite.LApp.Haar.Full.aStar_eq_unequal,
   `Indefinite.LApp.Haar.Full.normW_bound_unequal,
   `Indefinite.LApp.Haar.regime_high,
   `Indefinite.LApp.Haar.transferred_Tθ_eq_sampled,
   `Indefinite.LApp.Haar.transferred_ET_eq_sampled,
   `Indefinite.LApp.Haar.transition_eq_ET_of_transferred,
   `Indefinite.LApp.highWeightData.congr_simp]

def isUnequal (raw : Name) : Bool :=
  let n := (privateToUserName? raw).getD raw
  (`Indefinite.LApp.Haar.Unequal).isPrefixOf n ||
    (`Indefinite.LApp.Haar.Full.Unequal).isPrefixOf n ||
    separate.any fun x => x.isPrefixOf n

def endpoints : List Name :=
  [`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.tests, `Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.recorded_branch, `Indefinite.LApp.Haar.Full.tests_eq_observed, `Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Full.corr, `Indefinite.LApp.Haar.Full.ctrlBotProj, `Indefinite.LApp.Haar.Full.ctrlPathProj, `Indefinite.LApp.Haar.Full.lemma17_physical, `Indefinite.LApp.Haar.Full.observedTest, `Indefinite.LApp.Haar.Full.observedTest_independent, `Indefinite.LApp.Haar.Full.OutputTest.operator_eq, `Indefinite.LApp.Haar.Full.VariationTest.operator_eq, `Indefinite.LApp.Haar.Full.OutputTest.path, `Indefinite.LApp.Haar.observedLaw, `Indefinite.LApp.Haar.observedLaw_isProbabilityMeasure, `Indefinite.LApp.Haar.integral_observedLaw, `Indefinite.LApp.Haar.Full.Unequal.kernel, `Indefinite.LApp.Haar.Full.Unequal.tests, `Indefinite.LApp.Haar.Full.Unequal.score_ge, `Indefinite.LApp.Haar.Full.Unequal.haar_norm_bounds, `Indefinite.LApp.Haar.Full.Unequal.tests_eq_observed, `Indefinite.LApp.Haar.Full.Unequal.observedTest, `Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.recordDensity, `Indefinite.LApp.Haar.Full.recordBase, `Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity, `Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.aStar_eq, `Indefinite.LApp.Haar.Full.weightedScoreBoth_ge, `Indefinite.LApp.Haar.Full.norm_bounds_finite, `Indefinite.LApp.Haar.Full.Unequal.norm_bounds_finite]

def pureHaar : List Name :=
  [`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.tests, `Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.recorded_branch, `Indefinite.LApp.Haar.Full.tests_eq_observed, `Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Full.corr, `Indefinite.LApp.Haar.Full.ctrlBotProj, `Indefinite.LApp.Haar.Full.ctrlPathProj, `Indefinite.LApp.Haar.Full.lemma17_physical, `Indefinite.LApp.Haar.Full.observedTest, `Indefinite.LApp.Haar.Full.observedTest_independent, `Indefinite.LApp.Haar.Full.OutputTest.operator_eq, `Indefinite.LApp.Haar.Full.VariationTest.operator_eq, `Indefinite.LApp.Haar.Full.OutputTest.path, `Indefinite.LApp.Haar.observedLaw, `Indefinite.LApp.Haar.observedLaw_isProbabilityMeasure, `Indefinite.LApp.Haar.integral_observedLaw, `Indefinite.LApp.Haar.Full.Unequal.kernel, `Indefinite.LApp.Haar.Full.Unequal.tests, `Indefinite.LApp.Haar.Full.Unequal.score_ge, `Indefinite.LApp.Haar.Full.Unequal.haar_norm_bounds, `Indefinite.LApp.Haar.Full.Unequal.tests_eq_observed, `Indefinite.LApp.Haar.Full.Unequal.observedTest, `Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.recordDensity, `Indefinite.LApp.Haar.Full.recordBase, `Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity, `Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.bellXorCorrected_split]

def requirements : List (Name × Name × Bool) :=
  [(`Indefinite.LApp.Haar.Full.tests, `Indefinite.LApp.Haar.Full.kernel, false),
   (`Indefinite.LApp.Haar.Full.tests, `Indefinite.LApp.Haar.unitLaw, false),
   (`Indefinite.LApp.Haar.Full.tests, `Indefinite.LC.haar, false),
   (`Indefinite.LApp.Haar.Full.tests, `QIT.unitaryHaarMeasure, false),
   (`Indefinite.LApp.Haar.Full.tests, `MeasureTheory.Measure.pi, false),
   (`Indefinite.LApp.Haar.Full.tests, `MeasureTheory.integral, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Full.ctrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Full.ctrlBotProj, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Full.sandwich, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Full.cook, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.inputs, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.rawTests, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.weights, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.rawEnv, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.filterInv, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.normU, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.rFilt, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.dirK, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.contribution, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.mark, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.first, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.second, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.varW, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.varU, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.varV, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.varG, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Weights.opU, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Weights.opD, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Weights.jOut, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Weights.jRef, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.Weights.ePair, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.calibScalar, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.normWeight, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.shadow, false),
   (`Indefinite.LApp.Haar.Full.corr, `Indefinite.LC.wtCorrTarget, false),
   (`Indefinite.LApp.Haar.Full.ctrlPathProj, `Indefinite.TC.Sectors.pathProj, false),
   (`Indefinite.LApp.Haar.Full.ctrlBotProj, `Indefinite.TC.Sectors.pathProj, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.kernel, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.aStar, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.normW, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.normFirst, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.normSecond, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.corrected, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.corr, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.TC.ErrLEOnFam2, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.aStar, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.corrected, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.corr, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.TC.ErrLEOnFam2, false),
   (`Indefinite.LApp.Haar.Full.weightedScoreBoth_ge, `Indefinite.LApp.Haar.Full.weightedScoreBothPt, false),
   (`Indefinite.LApp.Haar.Full.weightedScoreBoth_ge, `Indefinite.LApp.weightedMarkOpFull, false),
   (`Indefinite.LApp.Haar.Full.weightedScoreBoth_ge, `Indefinite.LApp.Haar.Full.corrected, false),
   (`Indefinite.LApp.Haar.Full.aStar_eq, `Indefinite.LApp.Haar.Full.weightedScoreBothPt, false),
   (`Indefinite.LApp.Haar.Full.aStar_eq, `Indefinite.LApp.Sampled.highWeightData, false),
   (`Indefinite.LApp.Haar.Full.aStar_eq, `Indefinite.LApp.Haar.Full.ofWeight, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.normW, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.normFirst, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.normSecond, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.corr, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorAStar, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorNormW, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorNormFirst, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorNormSecond, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorCorrected, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.controlXor, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorDU, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.corr, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.recordProtocol17, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.PhysicalOracleLaw17, false),
   (`Indefinite.LApp.Haar.Full.observedTest, `Indefinite.LApp.Haar.Full.cook, false),
   (`Indefinite.LApp.Haar.Full.observedTest, `Indefinite.LApp.Haar.recordedDraws, false),
   (`Indefinite.LApp.Haar.Full.observedTest, `Indefinite.LApp.Haar.recordedMask, false),
   (`Indefinite.LApp.Haar.Full.observedTest, `Indefinite.LApp.Haar.rawTests, false),
   (`Indefinite.LApp.Haar.Full.observedTest, `Indefinite.LApp.Haar.rawOut, false),
   (`Indefinite.LApp.Haar.Full.recorded_branch, `Indefinite.LApp.Haar.Full.observedTest, false),
   (`Indefinite.LApp.Haar.Full.recorded_branch, `Indefinite.LApp.Haar.observe, false),
   (`Indefinite.LApp.Haar.Full.recorded_branch, `Indefinite.LApp.Haar.Instrument.density, false),
   (`Indefinite.LApp.Haar.Full.tests_eq_observed, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.tests_eq_observed, `Indefinite.LApp.Haar.Full.observedTest, false),
   (`Indefinite.LApp.Haar.Full.tests_eq_observed, `Indefinite.LApp.Haar.observe, false),
   (`Indefinite.LApp.Haar.observedLaw, `Indefinite.LApp.Haar.observe, false),
   (`Indefinite.LApp.Haar.observedLaw, `Indefinite.LApp.Haar.sampleLaw, false),
   (`Indefinite.LApp.Haar.observedLaw, `Indefinite.LApp.Haar.Instrument.law, false),
   (`Indefinite.LApp.Haar.observedLaw, `Indefinite.LApp.Haar.rawOut, false),
   (`Indefinite.LApp.Haar.observedLaw, `Indefinite.LApp.Haar.unitLaw, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.OutputTest.path, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.sampleOut, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.sampleRef, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Instrument.isometry, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.testAction, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.outcomeOperator, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.weights, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.rawTests, false),
   (`Indefinite.LApp.Haar.Full.OutputTest.path, `Indefinite.LApp.Haar.Full.ctrlBotProj, false),
   (`Indefinite.LApp.Haar.Full.OutputTest.path, `Indefinite.LApp.Haar.Full.ctrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.recordDensity, `Indefinite.LApp.Haar.Instrument.density, false),
   (`Indefinite.LApp.Haar.Full.recordDensity, `Indefinite.LApp.Haar.rawOut, false),
   (`Indefinite.LApp.Haar.Full.recordDensity, `Indefinite.LApp.Haar.recordedDraws, false),
   (`Indefinite.LApp.Haar.Full.recordDensity, `Indefinite.LApp.Haar.recordedMask, false),
   (`Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity, `Indefinite.LApp.Haar.observedLaw, false),
   (`Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity, `Indefinite.LApp.Haar.Full.recordBase, false),
   (`Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity, `Indefinite.LApp.Haar.Full.recordDensity, false),
   (`Indefinite.LApp.Haar.Full.recordBase, `Indefinite.LApp.Haar.observe, false),
   (`Indefinite.LApp.Haar.Full.recordBase, `MeasureTheory.Measure.pi, false),
   (`Indefinite.LApp.Haar.Full.recordBase, `QIT.unitaryHaarMeasure, false),
   (`Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.observedTest, false),
   (`Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.recordBase, false),
   (`Indefinite.LApp.Haar.Full.tests_on_records, `MeasureTheory.integral, false),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.Unequal.observedTest, false),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.recordBase, false),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `MeasureTheory.integral, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.recordBase, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.recordDensity, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.observedTest, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.xorNormW, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.xorNormFirst, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.xorNormSecond, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.xorAStar, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.corr, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.ctrlBotProj, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.ctrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.observedLaw, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.PhysicalOracleLaw17, false),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.xorCorrected, false),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.bellXorCorrected, false),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.bellXorFinal, false),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.bellXor, false),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.bellUndo, false),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.corr, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.Unequal.cook, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Unequal.priorInputs, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.rawTests, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.rawEnv, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.weights, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.filterInv, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.rFilt, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.ctrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.ctrlBotProj, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.corr, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.transferWeight, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.transNormalizer, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `QIT.unitaryHaarMeasure, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `MeasureTheory.Measure.pi, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `MeasureTheory.integral, false),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_eq_observed, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_eq_observed, `Indefinite.LApp.Haar.Full.Unequal.observedTest, false),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_eq_observed, `Indefinite.LApp.Haar.observe, false),
   (`Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.Haar.testAction, false),
   (`Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.transferWeight, false),
   (`Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.transNormalizer, false),
   (`Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.Haar.testAction, false),
   (`Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.transferWeight, false),
   (`Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.transNormalizer, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.norm_bounds, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.score_ge, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.tests_integrable, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Sampled.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.aStar_eq, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.ofWeight_MW_eq, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.parity_markTestBoth, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.weightedScoreBoth_ge, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.weightedScoreBothPt_ge, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.abs_weightedScoreBothPt_sub_weightedScorePt_le_of_error, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.ctrl1_mass_eq, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.sampled_bot_mass_eq, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.tests_mem_closed, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.tests_design_tendsto, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.design_kernel_eq_weight, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Sampled.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.exists_design_approx, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.norm_bounds_finite, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.normW_bound, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.ofWeight_output_rms, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.ofWeight_derivative_rms, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.tests_mem_closed, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.design_kernel_eq_weight, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Sampled.derivU_le_equal, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Sampled.derivVG_le, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.lemma17, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.lemma17_physical, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorGood_tests_iff, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorNormSecond_eq, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.xorDU_eq, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.controlXor_commute_tests, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.controlXor_commute_kernel, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.physical17_protocol, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.physical17_oracleLaw, true),
   (`Indefinite.LApp.Haar.Full.recorded_branch, `Indefinite.LApp.Haar.density_eq_recorded, true),
   (`Indefinite.LApp.Haar.Full.recorded_branch, `Indefinite.LApp.Haar.Full.observedTest_observe, true),
   (`Indefinite.LApp.Haar.Full.observedTest_independent, `Indefinite.LApp.Haar.observe_recorded, true),
   (`Indefinite.LApp.Haar.Full.observedTest_independent, `Indefinite.LApp.Haar.Full.observedTest_observe, true),
   (`Indefinite.LApp.Haar.Full.tests_eq_observed, `Indefinite.LApp.Haar.Full.kernel_eq_observed, true),
   (`Indefinite.LApp.Haar.Full.tests_eq_observed, `Indefinite.LApp.Haar.Full.cook_eq_of_active, true),
   (`Indefinite.LApp.Haar.observedLaw_isProbabilityMeasure, `Indefinite.LApp.Haar.sampleLaw_isProbabilityMeasure, true),
   (`Indefinite.LApp.Haar.integral_observedLaw, `Indefinite.LApp.Haar.integral_sampleLaw, true),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.OutputTest.operator_eq, true),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.VariationTest.operator_eq, true),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.OutputTest.joint_operator, true),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.VariationTest.joint_operator, true),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.projected_sandwich, true),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.sampleOut_apply, true),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.sampleRef_apply, true),
   (`Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.integral_recordBase, true),
   (`Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.tests_eq_observed, true),
   (`Indefinite.LApp.Haar.Full.tests_on_records, `Indefinite.LApp.Haar.Full.observedTest_observe, true),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.integral_recordBase, true),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.Unequal.tests_eq_observed, true),
   (`Indefinite.LApp.Haar.Full.Unequal.tests_on_records, `Indefinite.LApp.Haar.Full.Unequal.observedTest_observe, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.lemma17_physical_xor, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.norm_bounds, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.tests_on_records, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.observedLaw_eq_withDensity, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.observedLaw_isProbabilityMeasure, true),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.bellXorFinal_split, true),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.controlXor_apply, true),
   (`Indefinite.LApp.Haar.Full.bellXorCorrected_split, `Indefinite.LApp.Haar.Full.undo_apply, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.Unequal.score_ge, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.Unequal.haar_norm_bounds, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.Unequal.norm_bounds_finite, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.Unequal.tests_mem_closed, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.Unequal.design_kernel_eq_weight, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.weightedScoreBoth_ge, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.Full.aStar_eq_unequal, true),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.Unequal.output_operator_eq, `Indefinite.LApp.Haar.projected_sandwich, true),
   (`Indefinite.LApp.Haar.Full.Unequal.variation_operator_eq, `Indefinite.LApp.Haar.projected_sandwich, true)]

def prohibitions : List (Name × Name × Bool) :=
  [(`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.TC.ErrLEOnFam2, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds_finite, `Indefinite.TC.ErrLEOnFam2, false),
   (`Indefinite.LApp.Haar.Full.Unequal.haar_norm_bounds, `Indefinite.TC.ErrLEOnFam2, false),
   (`Indefinite.LApp.Haar.Full.Unequal.norm_bounds_finite, `Indefinite.TC.ErrLEOnFam2, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.kernel, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LC.wtCtrlPathProj, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LC.alignGen, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LC.wtCorr, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LC.alignCorr, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.kernel, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.joint_operator, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.Unequal.kernel, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Full.Unequal.tests, false),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.Unequal.weights, false),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds_finite, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.Full.Unequal.haar_norm_bounds, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.Full.Unequal.norm_bounds_finite, `Indefinite.TC.ErrLEOnFam2, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.transferWeight, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.transNormalizer, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.transferWeight, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.transNormalizer, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.transferWeight, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.transNormalizer, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.transferWeight, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.transNormalizer, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.highWeightData, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.transferWeight, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.transNormalizer, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.lemma17, true),
   (`Indefinite.LApp.Haar.Full.lemma17, `Indefinite.LApp.Haar.Full.Unequal.weighted_tests_explicit, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.lemma17_physical, true),
   (`Indefinite.LApp.Haar.Full.lemma17_physical_xor, `Indefinite.LApp.Haar.lemma17, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.lemma17_physical, true),
   (`Indefinite.LApp.Haar.Full.lemma17_records, `Indefinite.LApp.Haar.lemma17, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.aStar_eq_unequal, true),
   (`Indefinite.LApp.Haar.Full.score_ge, `Indefinite.LApp.Haar.Full.ofWeight_MW_eq_unequal, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.normW_bound_unequal, true),
   (`Indefinite.LApp.Haar.Full.norm_bounds, `Indefinite.LApp.Haar.Full.score_ge, true)]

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
    let here := (m.toString.startsWith "Indefinite.V2Haar" || m.toString.startsWith "Indefinite.V2Record")
    if here || (`Indefinite).isPrefixOf m then
      if here then nMods := nMods + 1
      for c in data[i]!.constants do
        project := project.insert c.name
        if c matches .thmInfo _ then theoremNames := theoremNames.insert c.name
        if here then
          roots := roots.push c.name
          if isUnequal c.name then unequal := unequal.insert c.name
          if !(isPrivateName c.name || c.name.isInternal) &&
              ((c matches .defnInfo _) || (c matches .opaqueInfo _)) then
            publicDefs := publicDefs.insert c.name
  if roots.isEmpty then throwError "empty manuscript module set"
  for n in separate do
    unless unequal.contains n do throwError "missing unequal-budget declaration {n}"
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
  IO.println "CONTROL_IDENTITY target=.zero,.bot rotations=both selectors=mark,first,second weights=sampled,short-list"
  IO.println s!"SCOPE manuscript_modules={nMods} manuscript_decls={roots.size} public_defs={publicDefs.size} reachable_project_decls={seen.size} reachable_defs={nDefs} reachable_theorems={nThms}"
  IO.println s!"EDGES types={nTypes} data_values={nValues} proof_bodies={nProofs}"
  let targetNames := original.filter fun n => project.contains n
  IO.println s!"TRANSFER imported_blocked={targetNames}"
  IO.println s!"UNEQUAL scope=declaration namespaces=Haar.Unequal,Haar.Full.Unequal extra={separate} declarations={unequal.size} protected={roots.size - unequal.size}"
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
  if dataIssues + proofHits + pureIssues + controlFailures + forbiddenHits > 0 then
    throwError "definition audit flagged one or more paths for review"

end ManuscriptDependencyAudit
