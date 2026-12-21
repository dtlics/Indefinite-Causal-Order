import Indefinite.V2HaarFullScore
import Indefinite.V2HaarFullMarkCompare

/-!
# Finite score with the order-dependent correction on both returned controls

The comparison to the same control-zero component permits averaging over
the hidden Haar pairs only after the pointwise score estimate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Full
noncomputable section

/-- The lower bound holds at every hidden tuple, uniformly in the design. -/
theorem weightedScoreBothPt_ge :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k → ∀ (des : Design (TC.Dat k)) (θ : LC.Theta2 k),
      HP.p / 2 ≤ weightedScoreBothPt P S des HP.a HP.p θ := by
  obtain ⟨n₀, h⟩ := full_score_pointwise_ge_of_close
  refine ⟨n₀, ?_⟩
  intro k D _ HP P hc S ε hP he hn des θ
  refine h HP P hc S hP he hn des θ _ (fun hε => ?_)
  exact abs_weightedScoreBothPt_sub_weightedScorePt_le_of_error P S HP hc des
    lemma10Consts_lam_le_8 hε θ
    (hP.boxA2 (LC.highP_mem_Icc HP) 0 ⟨by norm_num, by norm_num⟩ 0 0 θ)
    (hP.mixA2 (LC.highP_mem_Icc HP) θ)

/-- Path-only lower score bound, with no postselection of the control. -/
theorem weightedScoreBoth_ge :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k → ∀ (des : Design (TC.Dat k)),
      HP.p / 2 ≤ ∫ θ, weightedScoreBothPt P S des HP.a HP.p θ ∂(LC.haar2 k) := by
  obtain ⟨n₀, h⟩ := weightedScoreBothPt_ge
  refine ⟨n₀, ?_⟩
  intro k D _ HP P hc S ε hP he hn des
  have hint := integrable_weightedScoreBothPt P S des HP.a HP.p
  have hle := MeasureTheory.integral_mono (integrable_const _) hint (h HP P hc S hP he hn des)
  simpa [MeasureTheory.integral_const] using hle

end
end Indefinite.LApp.Haar.Full
