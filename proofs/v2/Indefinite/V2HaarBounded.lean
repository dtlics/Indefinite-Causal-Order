import Indefinite.V2HaarBoundedBase
import Indefinite.V2HaarCompressBase

/-!
# Uniform bound on the three sampled filters and directions

The compact input ball for the test matrices uses the coordinate norm. Its
radius is independent of the directions, coins, slot count and dimensions.
-/

set_option autoImplicit false
open Matrix QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

/-- Every measured coordinate, both input inverses and their scalar
calibrations, and the pooled normalized output inverse are bounded by 3.
This includes the threshold reset and holds for every choice of unit vectors. -/
theorem norm_inputs_le {k L : ℕ} {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (pat b : Fin L → Bool)
    (x : Draws k L) (hx : ∀ i, star (x i) ⬝ᵥ x i = 1) :
    ‖inputs pat HP.a b x‖ ≤ 3 := by
  obtain ⟨D, j, hj⟩ := Design.exists_contains x hx
  have he : (fun i => D.g (j i)) = x := funext hj
  have hv := inputs_of_design D pat HP.a b j
  dsimp only at hv
  rw [← he, hv]
  let r := pickRec D b j
  have hbd := a_mul_length_le HP hL
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  simp only [Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg h3, Matrix.norm_le_iff h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z i
    exact (unit_entry_le_one _ (D.g_unit (j z)) i).trans (by norm_num)
  · intro i s t
    exact (norm_entry_le_op _ s t).trans ((norm_Cu_le D pat HP.a i r).trans (by norm_num))
  · intro i
    rw [Real.norm_of_nonneg (ci_nonneg D pat HP.a i r)]
    exact c_le D pat HP.a HP.a_pos.le cs.lam_pos.le hlam hbd i r
  · intro i s t
    exact (norm_entry_le_op _ s t).trans
      ((norm_Rv_le D pat HP.a HP.a_pos.le cs.lam_pos.le hbd i r).trans (by linarith))

end

end Indefinite.LApp.Haar
