import Indefinite.V2HaarFullFiniteOrders
import Indefinite.V2HaarFullOutputsUnequal
import Indefinite.V2HaarFullMark

/-!
# Simultaneous path-only estimates for unequal budgets

The shorter list uses its transferred inverse. The marked input and pooled output
keep the original sample. Both corrected outputs accept all control values.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Indefinite.LApp.Haar.Full.Unequal

noncomputable section

/-- The path-only matrices retain the derivative coefficients of the short-list tests. -/
theorem ofWeight_derivative_rms {k D : ℕ} (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    let W := LApp.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc
    let z := Full.ofWeight W
    LC.L2 (LC.haar2 k) (z.DU S HP.p) ≤
        (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) ∧
      LC.L2 (LC.haar2 k) (z.DVG S HP.p) ≤
        (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) := by
  intro W z
  change LC.L2 (LC.haar2 k) W.DU ≤ _ ∧ LC.L2 (LC.haar2 k) W.DVG ≤ _
  have hDU : W.DU = LApp.derivDU P S des HP.a (lemma10Consts.lam / HP.β) HP.p :=
    funext fun θ => LApp.highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
  have hDVG : W.DVG = fun θ =>
      LApp.derivDV P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ +
        derivDG P S des HP.a HP.p θ :=
    funext fun θ => LApp.highWeightData_DVG_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
  rw [hDU, hDVG]
  exact ⟨LApp.derivU_le P S des HP hk hc lemma10Consts_lam_le_160
    (LC.highP_mem_Icc HP), LApp.derivVG_le P S des HP hk hc lemma10Consts_lam_le_1024
    (LC.highP_mem_Icc HP)⟩

/-- The three path-only variation bounds with scale b√β on the two order tests. -/
theorem norm_bounds_finite {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hc : P.CountLE HP.m HP.ℓ) (S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    let z := Full.ofWeight (LApp.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc)
    Full.normW S HP.p z ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
    Full.normSecond S HP.p z ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
    Full.normFirst S HP.p z ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  intro z
  obtain ⟨_, _, hFirst, hSecond⟩ :=
    ofWeight_output_rms P S HP des hk lemma10Consts_lam_le_160 hc
  obtain ⟨hU, hVG⟩ := ofWeight_derivative_rms HP P hc S des hk
  exact ⟨Full.normW_bound_unequal HP P hc S des hk,
    Full.norm_orders_of_rms HP P S z hFirst hSecond hU hVG⟩

end

end Indefinite.LApp.Haar.Full.Unequal
