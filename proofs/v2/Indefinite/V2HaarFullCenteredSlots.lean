import Indefinite.V2HaarFullTransfer
import Indefinite.V2HaarCenteredTransfer

/-!
# Full correction and the U slots

Removing the control projection on the output test leaves the U coefficient
unchanged. This follows before taking the Haar integral and also after
integration by projection onto the coefficient component.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 600000

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Full
noncomputable section
open LC

attribute [local instance] coeffContinuousENorm

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k)

private def selectU (k : ℕ) : Coeff k P →L[ℝ] (PIdx k → CMatrix (RefEnv2 P.L k)) :=
  LinearMap.toContinuousLinearMap {
    toFun := Coeff.BUsum
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem kernel_BUsum (a : ℝ) (x : Draws k P.L) :
    (kernel P S a x).BUsum = (Haar.kernel P S a x).BUsum := by
  simp only [kernel, Haar.kernel, Coeff.BUsum, Prod.snd_sum, Prod.fst_sum]
  rfl

include hlam hc in
theorem tests_BUsum :
    (tests P S HP.a i₀).BUsum = (Haar.tests P S HP.a i₀).BUsum := by
  refine ((selectU P k).integral_comp_comm (tests_integrable P S HP hlam hc i₀)).symm.trans ?_
  refine Eq.trans ?_ ((selectU P k).integral_comp_comm (Haar.tests_integrable P S HP hlam hc i₀))
  exact integral_congr_ae (Filter.Eventually.of_forall (kernel_BUsum P S _))

include hk hlam hc in
theorem sum_slotTests_eq (H : PIdx k) :
    (∑ t, slotTests P HP.a i₀ H t) = (tests P S HP.a i₀).BUsum H := by
  rw [tests_BUsum P S HP hlam hc i₀]
  exact (centeredU_tests P S HP hk hlam hc i₀).total H

end
end Indefinite.LApp.Haar.Full
