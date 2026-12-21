import Indefinite.V2HaarRecordCompression
import Indefinite.V2HaarSelectTest
import Indefinite.V2HaarIsometry

/-!
# Seven tests as operators on one sample

A single continuous measurement isometry is fixed before the weights are
chosen. For every weight rule continuous in the bounded filter data at a
fixed mask, each observable is an outcome-wise multiplier between this
isometry and its adjoint.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

/-- Remove the identity output projector from a reference-space compression.
The generic lemma avoids rewriting through the complete measurement expression. -/
theorem Instrument.remove_identity {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {T R : EuclideanSpace ℂ Ω →L[ℂ] EuclideanSpace ℂ Ω}
    (h : T = Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (1 : CMatrix Ω) ∘L R) : T = R := by
  rw [map_one] at h
  exact h

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) (Y : (Fin P.L → Bool) → Inputs k P.L → Weights k P.L)
  (hY : ∀ b, Continuous (Y b))
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : P.L ≤ 2 * HP.m)
  (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k)

/-- Assemble one branch with all tests evaluated at one and the same record. -/
def jointCook (b : Fin P.L → Bool) (y : Inputs k P.L) : Coeff k P :=
  sandwich P S (rawRef b y.1) (rawOut P b y.1) (rawTests P S (Y b y))

include hY in
theorem continuous_jointCook (b : Fin P.L → Bool) :
    Continuous (jointCook P S Y b) :=
  continuous_sandwich P S ((continuous_rawRef b).comp continuous_fst)
    ((continuous_rawOut P b).comp continuous_fst)
    ((continuous_rawTests P S).comp (hY b))

/-- The selected uncompressed observable, acting on all L² outcome sections. -/
noncomputable def testAction {Ω : Type*} [Fintype Ω] (proj : Coeff k P →L[ℂ] CMatrix Ω) :=
  outcomeOperator (fun b y => proj (rawTests P S (Y b y))) P.pattern HP hL hlam i₀
    (fun b => proj.continuous.comp ((continuous_rawTests P S).comp (hY b)))

theorem OutputTest.joint_operator (t : OutputTest) :
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (t.select P k
      (∫ x, branchKernel (jointCook P S Y) P.pattern HP.a x
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀))) =
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (t.control P S) ∘L
      (ContinuousLinearMap.adjoint (sampleOut P i₀).toContinuousLinearMap) ∘L
      testAction P S Y hY HP hL hlam i₀ (t.select P k) ∘L
      (sampleOut P i₀).toContinuousLinearMap := by
  exact projected_sandwich P.pattern HP hL hlam i₀
    (rawOut P) (sampleOut P i₀) (sampleOut_apply P i₀)
    (t.control P S) (fun b y => t.select P k (rawTests P S (Y b y)))
    (fun b => (t.select P k).continuous.comp ((continuous_rawTests P S).comp (hY b)))
    (jointCook P S Y) (continuous_jointCook P S Y hY)
    (t.select P k) (fun b y => t.select_sandwich P S _ _ _)

theorem VariationTest.joint_operator (t : VariationTest) (H : LC.PIdx k) :
    Matrix.toEuclideanCLM (n := LC.RefEnv2 P.L k) (𝕜 := ℂ) (t.select P H
      (∫ x, branchKernel (jointCook P S Y) P.pattern HP.a x
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀))) =
    (ContinuousLinearMap.adjoint (sampleRef (L := P.L) i₀).toContinuousLinearMap) ∘L
      testAction P S Y hY HP hL hlam i₀ (t.select P H) ∘L
      (sampleRef (L := P.L) i₀).toContinuousLinearMap := by
  have he := projected_sandwich P.pattern HP hL hlam i₀
    rawRef (sampleRef (L := P.L) i₀) (sampleRef_apply (L := P.L) i₀)
    (1 : CMatrix (LC.RefEnv2 P.L k))
    (fun b y => t.select P H (rawTests P S (Y b y)))
    (fun b => (t.select P H).continuous.comp ((continuous_rawTests P S).comp (hY b)))
    (jointCook P S Y) (continuous_jointCook P S Y hY)
    (t.select P H) (fun b y => by
      rw [Matrix.one_mul]
      exact t.select_sandwich P S H _ _ _)
  exact Instrument.remove_identity he

end

end Indefinite.LApp.Haar
