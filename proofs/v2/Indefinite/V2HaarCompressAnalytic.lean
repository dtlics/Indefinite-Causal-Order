import Indefinite.V2HaarCompressAnalyticCore
import Indefinite.V2HaarBounded
import Indefinite.V2HaarCook
import Indefinite.V2HaarMeasurable
import Indefinite.V2HaarLift
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The compressed tests are strongly measurable in the whole record of
directions. For a fixed mask the filters range in a compact ball, so the
continuous operations on those filters are uniformly bounded. Summing
over the finitely many masks preserves both properties.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2200000
open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

section Branches

variable {k L : ℕ} {E : Type*} [NormedAddCommGroup E]
  (A : (Fin L → Bool) → Inputs k L → E) (pat : Fin L → Bool)

theorem stronglyMeasurable_branchKernel (a : ℝ) (hc : ∀ b, Continuous (A b)) :
    StronglyMeasurable (branchKernel A pat a) :=
  stronglyMeasurable_branchKernel_of A pat a hc (measurable_inputs pat a)

variable {cs : TC.HighConsts} (HP : TC.HighParams cs k) (hL : L ≤ 2 * HP.m)
  (hlam : cs.lam ≤ 1 / 8) (hc : ∀ b, Continuous (A b))

include hL hlam hc in
theorem exists_branchKernel_bound :
    ∃ B : ℝ, ∀ x : Draws k L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖branchKernel A pat HP.a x‖ ≤ B :=
  exists_branchKernel_bound_of A pat HP.a 3 hc (norm_inputs_le HP hL hlam pat)

include hL hlam hc in
theorem integrable_branch (i₀ : TC.Dat k) (b : Fin L → Bool) :
    Integrable (fun x => A b (inputs pat HP.a b x))
      (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) := by
  obtain ⟨B, hb⟩ := exists_branch_bound_of A pat HP.a 3 b (hc b)
    (norm_inputs_le HP hL hlam pat b)
  exact integrable_unitLaw i₀
    (stronglyMeasurable_branch_of A pat HP.a b (hc b) (measurable_inputs pat HP.a b)) B hb

include hL hlam hc in
theorem integrable_branchKernel (i₀ : TC.Dat k) :
    Integrable (branchKernel A pat HP.a) (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) := by
  obtain ⟨B, hb⟩ := exists_branchKernel_bound A pat HP hL hlam hc
  exact integrable_unitLaw i₀ (stronglyMeasurable_branchKernel A pat HP.a hc) B hb

variable [NormedSpace ℝ E]

include hL hlam hc in
theorem integral_branchKernel_eq_sum (i₀ : TC.Dat k) :
    (∫ x, branchKernel A pat HP.a x ∂Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)) =
      ∑ b, ∫ x, A b (inputs pat HP.a b x) ∂Measure.pi (fun _ : Fin L × Bool => unitLaw i₀) :=
  integral_finsetSum Finset.univ
    (f := fun b x => A b (inputs pat HP.a b x))
    (fun b _ => integrable_branch A pat HP hL hlam hc i₀ b)

end Branches

local instance coeffContinuousENorm {k D : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} : ContinuousENorm (Coeff k P) :=
  SeminormedAddGroup.toContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D)

/-- Composition with the measurable filters suffices even at the reset threshold. -/
theorem stronglyMeasurable_kernel_of (a : ℝ)
    (hc : ∀ b, Continuous (cook P S b))
    (hm : ∀ b, Measurable (inputs (k := k) P.pattern a b)) :
    StronglyMeasurable (kernel P S a) :=
  stronglyMeasurable_branchKernel_of (cook P S) P.pattern a hc hm

/-- A uniform bound on the inputs gives a bound for the seven tests together. -/
theorem exists_kernel_bound_of (a R : ℝ)
    (hc : ∀ b, Continuous (cook P S b))
    (hi : ∀ b, ∀ x : Draws k P.L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖inputs P.pattern a b x‖ ≤ R) :
    ∃ B : ℝ, ∀ x : Draws k P.L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖kernel P S a x‖ ≤ B :=
  exists_branchKernel_bound_of (cook P S) P.pattern a R hc hi

/-- The full record kernel, including all branches at once, is strongly measurable. -/
theorem stronglyMeasurable_kernel (a : ℝ) : StronglyMeasurable (kernel P S a) :=
  stronglyMeasurable_kernel_of P S a (continuous_cook P S) (measurable_inputs P.pattern a)

/-- On unit vectors the full record kernel is bounded, uniformly in the record. -/
theorem exists_kernel_bound {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) :
    ∃ B : ℝ, ∀ x : Draws k P.L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖kernel P S HP.a x‖ ≤ B :=
  exists_kernel_bound_of P S HP.a 3 (continuous_cook P S)
    (norm_inputs_le HP hL hlam P.pattern)

/-- The seven coefficients have genuine Bochner integrals under the independent
Haar sampling law, with no convention for nonintegrable functions needed. -/
theorem integrable_kernel {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k) :
    Integrable (kernel P S HP.a) (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP hL hlam
  exact integrable_unitLaw i₀ (stronglyMeasurable_kernel P S HP.a) B hb

/-- Every individual mask defines an integrable compressed test. -/
theorem integrable_cook {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k) (b : Fin P.L → Bool) :
    Integrable (fun x => cook P S b (inputs P.pattern HP.a b x))
      (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) :=
  integrable_branch (cook P S) P.pattern HP hL hlam (continuous_cook P S) i₀ b

/-- The compressed coefficients can equivalently be integrated separately on
each branch of the classical measurement and then summed over the mask. -/
theorem integral_kernel_eq_sum {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k) :
    (∫ x, kernel P S HP.a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)) =
      ∑ b, ∫ x, cook P S b (inputs P.pattern HP.a b x)
        ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀) :=
  integral_branchKernel_eq_sum (cook P S) P.pattern HP hL hlam (continuous_cook P S) i₀

end

end Indefinite.LApp.Haar
