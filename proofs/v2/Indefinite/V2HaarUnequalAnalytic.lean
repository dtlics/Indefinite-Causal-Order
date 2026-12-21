import Indefinite.V2HaarUnequalContinuity
import Indefinite.V2HaarCompressAnalytic

/-!
# Haar averages of the transferred short-list tests

The input bounds for the sampled filters apply unchanged to the long list and pooled
output. For each fixed mask, the remaining inputs are constants.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 600000
set_option maxHeartbeats 2200000

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

local instance coeffContinuousENorm {k D : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} : ContinuousENorm (Coeff k P) :=
  SeminormedAddGroup.toContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)

/-- The seven compressed matrix coefficients under independent Haar directions. -/
def tests (i₀ : TC.Dat k) : Coeff k P :=
  ∫ x, kernel P S (cs.lam / HP.β) HP.a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)

theorem stronglyMeasurable_kernel (θ a : ℝ) : StronglyMeasurable (kernel P S θ a) :=
  stronglyMeasurable_branchKernel (cook P S θ) P.pattern a (continuous_cook P S θ)

variable (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 8)

include hc in
theorem calls_le : P.L ≤ 2 * HP.m := by
  have := P.countA_add_countB
  have := HP.ℓ_le_m
  have := hc.countA_le
  have := hc.countB_le
  omega

include hc hlam in
theorem exists_kernel_bound :
    ∃ B : ℝ, ∀ x : Draws k P.L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖kernel P S (cs.lam / HP.β) HP.a x‖ ≤ B :=
  exists_branchKernel_bound (cook P S (cs.lam / HP.β)) P.pattern HP (calls_le P HP hc)
    hlam (continuous_cook P S (cs.lam / HP.β))

include hc hlam in
theorem integrable_kernel (i₀ : TC.Dat k) :
    Integrable (kernel P S (cs.lam / HP.β) HP.a)
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branchKernel (cook P S (cs.lam / HP.β)) P.pattern HP (calls_le P HP hc)
    hlam (continuous_cook P S (cs.lam / HP.β)) i₀

include hc hlam in
theorem tests_eq_sum (i₀ : TC.Dat k) :
    tests P S HP i₀ =
      ∑ b, ∫ x, cook P S (cs.lam / HP.β) b (inputs P.pattern HP.a b x)
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀) :=
  integral_branchKernel_eq_sum (cook P S (cs.lam / HP.β)) P.pattern HP (calls_le P HP hc)
    hlam (continuous_cook P S (cs.lam / HP.β)) i₀

end

end Indefinite.LApp.Haar.Unequal
