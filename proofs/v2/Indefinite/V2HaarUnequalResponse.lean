import Indefinite.V2HaarUnequal
import Indefinite.V2HaarResponse

/-!
# Unequal-budget lower bound obtained from continuous measurement responses

The four response estimates require the error hypothesis only at zero bias.
The additional hypotheses for reading the mark enter at the last step.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

/-- Four estimates of the same Haar-compressed tests, at zero mark bias. -/
theorem response {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) {ε : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε)
    (i₀ : TC.Dat k) (hk : 2 ≤ k) :
    Coeff.Response S HP.p ε (lemma10C * Real.sqrt (HP.p * HP.b))
      (lemma10C * (HP.b * Real.sqrt HP.β)) (tests P S HP i₀) := by
  obtain ⟨hcv, hcl⟩ := Coeff.response_set (P := P) S HP.p ε
    (lemma10C * Real.sqrt (HP.p * HP.b)) (lemma10C * (HP.b * Real.sqrt HP.β))
  refine tests_mem P S HP hk lemma10Consts_lam_le_8 hc i₀ hcv hcl ?_
  intro des
  obtain ⟨hw, hu, hv⟩ := norm_bounds HP P hc S des hk
  exact Coeff.response_ofWeight_norms _ HP.p_pos
    (lt_of_le_of_lt HP.p_le_half (by norm_num)) hP hw hu hv

/-- The lower-bound constant accounts for both the mark-reading threshold and
the inequality from the responses. -/
def lowerC : ℝ := min lemma10C0 (lemma10Consts.δ / (64 * ((32 / 3) * lemma10C) ^ 2))

theorem lowerC_pos : 0 < lowerC := by
  have hd := lemma10Consts.δ_pos
  have hc := lemma10C_pos
  exact lt_min lemma10C0_pos (by positivity)

/-- High-regime lower bound proved with the continuous Haar tests. -/
theorem bound :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE HP.m HP.ℓ →
      ∀ (S : TC.Sectors k D) {ε : ℝ}, TC.ErrLEOnFam2 P S HP.p ε →
      n₀ ≤ 2 ^ k → lowerC / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨n₀, hn⟩ := weighted_tests
  refine ⟨max n₀ 4, ?_⟩
  intro k D _ HP P hc S ε hP hn₀
  have hn₁ : n₀ ≤ 2 ^ k := (le_max_left _ _).trans hn₀
  have hn₄ : 4 ≤ 2 ^ k := (le_max_right _ _).trans hn₀
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hn₄
  have hden : 0 ≤ HP.β * HP.b ^ 2 := mul_nonneg HP.β_pos.le (sq_nonneg _)
  by_cases hεb : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)
  · have hε := hP.nonneg (LC.highP_mem_Icc HP)
    let i₀ : TC.Dat k := fun _ => 0
    have hg := hn HP P hc S hε hP hεb (by exact_mod_cast hn₁) i₀
    have hr := response HP P hc S hP.toZero i₀ hk
    have h := Coeff.bound_of_response HP (tests P S HP i₀) (by omega) lemma10C_pos hε hg hr
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hden).trans h
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hden).trans (not_le.mp hεb).le

/-- In the original ordering of the appendix the longer, marked list belongs to B. -/
theorem bound_relabel :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE HP.ℓ HP.m →
      ∀ (S : TC.Sectors k D) {ε : ℝ}, TC.ErrLEOnFam2Swap P S HP.p ε →
      n₀ ≤ 2 ^ k → lowerC / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨n₀, hn⟩ := bound
  refine ⟨n₀, ?_⟩
  intro k D _ HP P hc S ε hP hn₀
  exact hn HP P.relabel hc.relabel S hP.relabel hn₀

end

end Indefinite.LApp.Haar.Unequal
