import Indefinite.V2HaarFullTransfer

/-!
# The four derivative coefficients are unchanged

The returned-control projector is absent from the derivative terms.
Projection onto the four derivative coefficients commutes with the
Bochner integral of the joint measurement. This proves equality with
the original derivative fields for every hidden-gate realization.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full
noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

private abbrev VarCoeff (k : ℕ) := LC.PIdx k → CMatrix (LC.RefEnv2 P.L k)

private def variations (k : ℕ) : Coeff k P →L[ℝ]
    VarCoeff P k × VarCoeff P k × VarCoeff P k × VarCoeff P k :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z.2.2.2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The projection agrees on each full direction record, before integration. -/
theorem kernel_variations_eq (a : ℝ) (x : Draws k P.L) :
    (kernel P S a x).2.2.2 = (Haar.kernel P S a x).2.2.2 := by
  change variations P k (kernel P S a x) = variations P k (Haar.kernel P S a x)
  rw [kernel, Haar.kernel, map_sum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

variable {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

include hlam hc in
theorem tests_variations_eq :
    (tests P S HP.a i₀).2.2.2 = (Haar.tests P S HP.a i₀).2.2.2 := by
  refine ((variations P k).integral_comp_comm (tests_integrable P S HP hlam hc i₀)).symm.trans ?_
  refine Eq.trans ?_ ((variations P k).integral_comp_comm (Haar.tests_integrable P S HP hlam hc i₀))
  exact integral_congr_ae (Filter.Eventually.of_forall (kernel_variations_eq P S HP.a))

include hlam hc in
/-- Equality of the four pointwise derivative fields, with no loss in constants. -/
theorem tests_derivatives_eq (p : ℝ) :
    let X := tests P S HP.a i₀
    let Y := Haar.tests P S HP.a i₀
    X.DW S p = Y.DW S p ∧ X.DU S p = Y.DU S p ∧ X.DV S p = Y.DV S p ∧ X.DG S p = Y.DG S p := by
  intro X Y
  have he : X.2.2.2 = Y.2.2.2 := tests_variations_eq P S HP hlam hc i₀
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext θ
  · rw [Coeff.DW, Coeff.DW, Coeff.BL, Coeff.BL, he]
  · rw [Coeff.DU, Coeff.DU, Coeff.BUsum, Coeff.BUsum, he]
  · rw [Coeff.DV, Coeff.DV, Coeff.BVsum, Coeff.BVsum, he]
  · rw [Coeff.DG, Coeff.DG, Coeff.BGsum, Coeff.BGsum, he]

end
end Indefinite.LApp.Haar.Full
