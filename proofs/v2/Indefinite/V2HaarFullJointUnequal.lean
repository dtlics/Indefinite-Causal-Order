import Indefinite.V2HaarFullJointOperators
import Indefinite.V2HaarFullObserved
import Indefinite.V2HaarFullUnequalTransfer

/-!
# Records and joint compression for unequal budgets

Changing the filter on the short list preserves the measured record,
including every active pair and no inactive direction. The output
observables still act on both values of the returned control.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full.Unequal

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k)

/-- The mark, first-order and second-order output tests are Q W† X W,
where Q is the corresponding path projector. -/
theorem output_operator_eq (t : OutputTest) :
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ)
      (t.select P k (tests P S HP i₀)) =
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (Full.OutputTest.path P S t) ∘L
      (ContinuousLinearMap.adjoint (sampleOut P i₀).toContinuousLinearMap) ∘L
      testAction P S (Haar.Unequal.weights P.pattern (cs.lam / HP.β))
      (Haar.Unequal.continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀ (t.select P k) ∘L
      (sampleOut P i₀).toContinuousLinearMap :=
  Full.OutputTest.joint_operator P S (Haar.Unequal.weights P.pattern (cs.lam / HP.β))
      (Haar.Unequal.continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀ t

/-- Every Pauli coefficient of W, U, V and G equals W† X W, where W here
denotes the reference-environment measurement isometry. -/
theorem variation_operator_eq (t : VariationTest) (H : LC.PIdx k) :
    Matrix.toEuclideanCLM (n := LC.RefEnv2 P.L k) (𝕜 := ℂ)
      (t.select P H (tests P S HP i₀)) =
    (ContinuousLinearMap.adjoint (sampleRef (L := P.L) i₀).toContinuousLinearMap) ∘L
      testAction P S (Haar.Unequal.weights P.pattern (cs.lam / HP.β))
      (Haar.Unequal.continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀ (t.select P H) ∘L
      (sampleRef (L := P.L) i₀).toContinuousLinearMap :=
  Full.VariationTest.joint_operator P S (Haar.Unequal.weights P.pattern (cs.lam / HP.β))
      (Haar.Unequal.continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀ t H

variable (θ a : ℝ)

/-- The transferred factors depend on the directions only through the
original sampled weights. -/
theorem cook_eq_of_active (b : Fin P.L → Bool) (x x' : Draws k P.L)
    (h : ∀ j, b j = true → ∀ d, x (j, d) = x' (j, d)) :
    cook P S θ b (inputs P.pattern a b x) = cook P S θ b (inputs P.pattern a b x') := by
  unfold cook Haar.Unequal.weights
  rw [weights_eq_of_active P.pattern a b x x' h]
  simp only [rawOut, rawRef, inputs, rawEnv_eq_of_active b x x' h]

def observedTest (r : Observed k P.L) : Coeff k P :=
  cook P S θ (recordedMask r) (inputs P.pattern a (recordedMask r) (recordedDraws i₀ r))

theorem observedTest_observe (x : Draws k P.L) (b : Fin P.L → Bool) :
    observedTest P S i₀ θ a (observe (x, b)) = cook P S θ b (inputs P.pattern a b x) := by
  rw [observedTest, recordedMask_observe]
  exact cook_eq_of_active P S θ a b _ _ (recordedDraws_active i₀ x b)

theorem observedTest_independent (i₁ : TC.Dat k) (r : Observed k P.L) :
    observedTest P S i₀ θ a r = observedTest P S i₁ θ a r := by
  conv_lhs => rw [← observe_recorded i₁ r, observedTest_observe]
  rfl

theorem kernel_eq_observed (x : Draws k P.L) :
    kernel P S θ a x = ∑ b : Fin P.L → Bool, observedTest P S i₀ θ a (observe (x, b)) := by
  simp only [kernel, observedTest_observe]

theorem tests_eq_observed :
    tests P S HP i₀ = ∫ x, (∑ b : Fin P.L → Bool,
      observedTest P S i₀ (cs.lam / HP.β) HP.a (observe (x, b)))
      ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀) := by
  unfold tests
  simp only [kernel_eq_observed P S i₀]

end
end Indefinite.LApp.Haar.Full.Unequal
