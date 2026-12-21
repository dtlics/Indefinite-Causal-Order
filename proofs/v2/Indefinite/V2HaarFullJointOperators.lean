import Indefinite.V2HaarJointOperators
import Indefinite.V2HaarFullTransfer

/-!
# Joint compression for the path-only observables

The same measurement isometries and outcome multipliers act on all
returned-control values. The three output observables retain just the
designated path. The four Pauli families have no output projector.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) (Y : (Fin P.L → Bool) → Inputs k P.L → Weights k P.L)
  (hY : ∀ b, Continuous (Y b))
  {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : P.L ≤ 2 * HP.m)
  (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k)

/-- The output selector chooses the path, independently of the returned control. -/
def OutputTest.path (t : OutputTest) : CMatrix (LC.OmegaOut2 P k) :=
  LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (match t with
    | .mark => ctrlBotProj S
    | .first | .second => ctrlPathProj S)

theorem OutputTest.select_sandwich (t : OutputTest) (R : CMatrix (LC.RefEnv2 P.L k))
    (O : CMatrix (LC.OmegaOut2 P k)) (T : Coeff k P) :
    t.select P k (sandwich P S R O T) =
      OutputTest.path P S t * (Oᴴ * t.select P k T * O) := by
  cases t <;> rfl

theorem VariationTest.select_sandwich (t : VariationTest) (H : LC.PIdx k)
    (R : CMatrix (LC.RefEnv2 P.L k)) (O : CMatrix (LC.OmegaOut2 P k)) (T : Coeff k P) :
    t.select P H (sandwich P S R O T) = Rᴴ * t.select P H T * R := by
  cases t <;> rfl

/-- Assemble one branch with all tests evaluated at one and the same record. -/
def jointCook (b : Fin P.L → Bool) (y : Inputs k P.L) : Coeff k P :=
  sandwich P S (rawRef b y.1) (rawOut P b y.1) (rawTests P S (Y b y))

include hY in
theorem continuous_jointCook (b : Fin P.L → Bool) :
    Continuous (jointCook P S Y b) :=
  continuous_sandwich P S ((continuous_rawRef b).comp continuous_fst)
    ((continuous_rawOut P b).comp continuous_fst)
    ((continuous_rawTests P S).comp (hY b))

theorem OutputTest.joint_operator (t : OutputTest) :
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (t.select P k
      (∫ x, branchKernel (jointCook P S Y) P.pattern HP.a x
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀))) =
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (OutputTest.path P S t) ∘L
      (ContinuousLinearMap.adjoint (sampleOut P i₀).toContinuousLinearMap) ∘L
      testAction P S Y hY HP hL hlam i₀ (t.select P k) ∘L
      (sampleOut P i₀).toContinuousLinearMap := by
  exact projected_sandwich P.pattern HP hL hlam i₀
    (rawOut P) (sampleOut P i₀) (sampleOut_apply P i₀)
    (OutputTest.path P S t) (fun b y => t.select P k (rawTests P S (Y b y)))
    (fun b => (t.select P k).continuous.comp ((continuous_rawTests P S).comp (hY b)))
    (jointCook P S Y) (continuous_jointCook P S Y hY)
    (t.select P k) (fun b y => OutputTest.select_sandwich P S t _ _ _)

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
      exact VariationTest.select_sandwich P S t H _ _ _)
  exact Instrument.remove_identity he

/-- The mark, first-order and second-order output tests are Q W† X W,
where Q is the corresponding path projector. -/
theorem OutputTest.operator_eq (t : OutputTest) :
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ)
      (t.select P k (tests P S HP.a i₀)) =
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (OutputTest.path P S t) ∘L
      (ContinuousLinearMap.adjoint (sampleOut P i₀).toContinuousLinearMap) ∘L
      testAction P S weights continuous_weights HP hL hlam i₀ (t.select P k) ∘L
      (sampleOut P i₀).toContinuousLinearMap :=
  OutputTest.joint_operator P S weights continuous_weights HP hL hlam i₀ t

/-- Every Pauli coefficient of W, U, V and G equals W† X W, where W here
denotes the reference-environment measurement isometry. -/
theorem VariationTest.operator_eq (t : VariationTest) (H : LC.PIdx k) :
    Matrix.toEuclideanCLM (n := LC.RefEnv2 P.L k) (𝕜 := ℂ)
      (t.select P H (tests P S HP.a i₀)) =
    (ContinuousLinearMap.adjoint (sampleRef (L := P.L) i₀).toContinuousLinearMap) ∘L
      testAction P S weights continuous_weights HP hL hlam i₀ (t.select P H) ∘L
      (sampleRef (L := P.L) i₀).toContinuousLinearMap :=
  VariationTest.joint_operator P S weights continuous_weights HP hL hlam i₀ t H

/-- One tuple, one measurement, and the two common compression identities. -/
theorem joint_operator :
    (∀ t : OutputTest,
      Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ)
        (t.select P k (tests P S HP.a i₀)) =
      Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (OutputTest.path P S t) ∘L
        (ContinuousLinearMap.adjoint (sampleOut P i₀).toContinuousLinearMap) ∘L
        testAction P S weights continuous_weights HP hL hlam i₀ (t.select P k) ∘L
        (sampleOut P i₀).toContinuousLinearMap) ∧
    (∀ (t : VariationTest) (H : LC.PIdx k),
      Matrix.toEuclideanCLM (n := LC.RefEnv2 P.L k) (𝕜 := ℂ)
        (t.select P H (tests P S HP.a i₀)) =
      (ContinuousLinearMap.adjoint (sampleRef (L := P.L) i₀).toContinuousLinearMap) ∘L
        testAction P S weights continuous_weights HP hL hlam i₀ (t.select P H) ∘L
        (sampleRef (L := P.L) i₀).toContinuousLinearMap) :=
  ⟨OutputTest.operator_eq P S HP hL hlam i₀, VariationTest.operator_eq P S HP hL hlam i₀⟩

end
end Indefinite.LApp.Haar.Full
