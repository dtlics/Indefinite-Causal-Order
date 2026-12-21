import Indefinite.V2HaarCompressAnalytic
import Indefinite.V2HaarCompressRecords
import Batteries.Tactic.OpenPrivate

/-!
# The slot-level U coefficients of the continuous instrument

Each branch sandwiches the unsummed U coefficient between the Kraus density
and its adjoint. Integrate the slot-indexed array together so that a single
sample record is used throughout.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2800000

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar
noncomputable section

open LC
open private continuous_varU from Indefinite.V2HaarCook

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}
  {S : TC.Sectors k D} {p : ℝ}

def rawSlotU (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (z : Weights k P.L) (H : PIdx k) (t : Fin P.L) : CMatrix (RefEnv2 P.L k) :=
  if P.pattern t then varU P z H t else 0

/-- Full-record decomposition of a finite U slot before summing the slots. -/
theorem BU_eq_records (W : WeightData S p P) :
    W.BU = ∑ r, fun H t =>
      (W.sampRefEnv r)ᴴ * rawSlotU P (recordWeights W r) H t * W.sampRefEnv r := by
  funext H t
  rw [Finset.sum_apply, Finset.sum_apply]
  by_cases ht : P.pattern t = true
  · simp only [WeightData.BU, rawSlotU, ht, if_true]
    rfl
  · simp [WeightData.BU, rawSlotU, ht]

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

def cookSlotU (b : Fin P.L → Bool) (y : Inputs k P.L) (H : PIdx k) (t : Fin P.L) :
    CMatrix (RefEnv2 P.L k) :=
  (rawRef b y.1)ᴴ * rawSlotU P (weights b y) H t * rawRef b y.1

theorem continuous_cookSlotU (b : Fin P.L → Bool) : Continuous (cookSlotU (k := k) P b) := by
  refine continuous_pi fun H => continuous_pi fun t => ?_
  unfold cookSlotU
  apply continuous_compress ((continuous_rawRef b).comp continuous_fst)
  unfold rawSlotU
  split_ifs
  · exact (continuous_varU P H t).comp (continuous_weights b)
  · exact continuous_const

def kernelSlotU (a : ℝ) (x : Draws k P.L) :
    PIdx k → Fin P.L → CMatrix (RefEnv2 P.L k) :=
  branchKernel (cookSlotU P) P.pattern a x

/-- Every slot uses the same product Haar measure as the full test. -/
def slotTests (a : ℝ) (i₀ : TC.Dat k) : PIdx k → Fin P.L → CMatrix (RefEnv2 P.L k) :=
  ∫ x, kernelSlotU P a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)

local instance slotsContinuousENorm {L : ℕ} :
    ContinuousENorm (PIdx k → Fin L → CMatrix (RefEnv2 L k)) :=
  SeminormedAddGroup.toContinuousENorm

theorem integrable_slotTests {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k) :
    Integrable (kernelSlotU P HP.a)
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branchKernel (cookSlotU P) P.pattern HP hL hlam (continuous_cookSlotU P) i₀

end
end Indefinite.LApp.Haar
