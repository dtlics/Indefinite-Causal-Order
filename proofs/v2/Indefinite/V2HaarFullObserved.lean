import Indefinite.V2HaarObserved
import Indefinite.V2HaarFullTransfer

/-!
# Path-only tests from the measured record

The input slot record contains an empty entry or the two measured directions.
Neither the seven compressed tests nor the probability density requires any
inactive direction. Both operators on the control space retain both values.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full

noncomputable section

variable {k D : ℕ}

/-- Unused draws can be integrated out without changing any of the tests. -/
theorem cook_eq_of_active (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) (a : ℝ) (b : Fin P.L → Bool) (x x' : Draws k P.L)
    (h : ∀ j, b j = true → ∀ d, x (j, d) = x' (j, d)) :
    cook P S b (inputs P.pattern a b x) = cook P S b (inputs P.pattern a b x') := by
  unfold cook
  rw [weights_eq_of_active P.pattern a b x x' h]
  simp only [rawOut, rawRef, inputs, rawEnv_eq_of_active b x x' h]

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) (i₀ : TC.Dat k) (a : ℝ) (u : LC.OmegaOut2 P k → ℂ)

/-- Evaluation of all seven compressed matrices on just the recorded sample. -/
def observedTest (r : Observed k P.L) : Coeff k P :=
  cook P S (recordedMask r) (inputs P.pattern a (recordedMask r) (recordedDraws i₀ r))

theorem observedTest_observe (x : Draws k P.L) (b : Fin P.L → Bool) :
    observedTest P S i₀ a (observe (x, b)) = cook P S b (inputs P.pattern a b x) := by
  rw [observedTest, recordedMask_observe]
  exact cook_eq_of_active P S a b _ _ (recordedDraws_active i₀ x b)

theorem observedTest_independent (i₁ : TC.Dat k) (r : Observed k P.L) :
    observedTest P S i₀ a r = observedTest P S i₁ a r := by
  conv_lhs => rw [← observe_recorded i₁ r, observedTest_observe]
  rfl

/-- The full kernel factors through the recorded samples simultaneously. -/
theorem kernel_eq_observed (x : Draws k P.L) :
    kernel P S a x = ∑ b : Fin P.L → Bool, observedTest P S i₀ a (observe (x, b)) := by
  simp only [kernel, observedTest_observe]

/-- Equality on the physical outcome and on every test coefficient, simultaneously. -/
theorem recorded_branch (x : Draws k P.L) (b : Fin P.L → Bool) :
    Instrument.density (rawOut P) (WithLp.toLp 2 u)
      (recordedDraws i₀ (observe (x, b)), recordedMask (observe (x, b))) =
      Instrument.density (rawOut P) (WithLp.toLp 2 u) (x, b) ∧
    observedTest P S i₀ a (observe (x, b)) = cook P S b (inputs P.pattern a b x) :=
  ⟨density_eq_recorded P i₀ u x b, observedTest_observe P S i₀ a x b⟩

/-- All seven matrices used in the bounds depend only on observable records.
The Kraus factors are already included in the compressed integrand. -/
theorem tests_eq_observed :
    tests P S a i₀ = ∫ x, (∑ b : Fin P.L → Bool, observedTest P S i₀ a (observe (x, b)))
      ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀) := by
  unfold tests
  simp only [kernel_eq_observed P S i₀]

end
end Indefinite.LApp.Haar.Full
