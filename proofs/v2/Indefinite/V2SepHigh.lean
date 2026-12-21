import Indefinite.LAppParamsSep
import Indefinite.V2HaarFullUnequal
import Indefinite.V2HaarFullUnequalAgreement
import Indefinite.V2HaarUnequalAgreement
import Indefinite.V2HaarFullStarLoss
import Indefinite.V2HaarUnequalResponse

/-!
# Separate budgets in the high range from the path-only Haar tests

The full path score is read on both values of the returned control. Passing
to the projected phase response costs one copy of the marked norm times
the square root of the error. The order responses bound the same transition
from above. Padding and exchanging the boxes restore the original budgets.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Indefinite.V2

open Indefinite.LApp Indefinite.LApp.Haar

noncomputable section

/-- Changing the short-list input filter leaves the comparison of marked
scores unchanged. Both measurements use the same input and pooled records. -/
theorem unequal_path_score_loss {k D : ℕ} [NeZero D] {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hc : P.CountLE HP.m HP.ℓ) (S : TC.Sectors k D) (i₀ : TC.Dat k) (hk : 2 ≤ k)
    (hlam : cs.lam ≤ 1 / 8) {ε : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε) :
    |Full.aStar S HP.p (Full.Unequal.tests P S HP i₀) -
      (Haar.Unequal.tests P S HP i₀).aStar S HP.p| ≤
      Real.sqrt ε * Full.normW S HP.p (Full.Unequal.tests P S HP i₀) := by
  obtain ⟨hf, hw, _⟩ := Full.Unequal.mark_agreement P S HP hlam hc i₀ HP.p
  obtain ⟨ha, _, _⟩ := Haar.Unequal.mark_agreement P S HP hlam hc i₀ HP.p
  rw [hf, ha, hw]
  exact Full.abs_star_loss P S HP hk hlam hc i₀ hP

/-- The mark score and the three response comparisons imply a uniform
lower bound on the error. The factor 2 in the phase constant absorbs
the loss due to projection onto the intended control. -/
theorem unequal_path_response_bound {k D : ℕ} [NeZero D]
    (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (hc : P.CountLE HP.m HP.ℓ) (S : TC.Sectors k D) (i₀ : TC.Dat k) (hk : 2 ≤ k)
    {ε : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε)
    (hg : Full.Good S HP.p (lemma10C * Real.sqrt (HP.p * HP.b))
      (lemma10C * (HP.b * Real.sqrt HP.β)) (Full.Unequal.tests P S HP i₀)) :
    lemma10Consts.δ / (64 * ((32 / 3) * lemma10C) ^ 2) / (HP.β * HP.b ^ 2) ≤ ε := by
  let x := Haar.Unequal.tests P S HP i₀
  let A := Full.aStar S HP.p (Full.Unequal.tests P S HP i₀)
  have hC := lemma10C_pos
  have hε := hP.nonneg (LC.highP_mem_Icc HP)
  have hp1 : HP.p < 1 := by linarith [HP.p_le_half]
  have hL : |A - x.aStar S HP.p| ≤ Real.sqrt ε * (lemma10C * Real.sqrt (HP.p * HP.b)) :=
    (unequal_path_score_loss HP P hc S i₀ hk lemma10Consts_lam_le_8 hP).trans
      (mul_le_mul_of_nonneg_left hg.2.1 (Real.sqrt_nonneg _))
  have hr : Coeff.Response S HP.p ε (lemma10C * Real.sqrt (HP.p * HP.b))
      (lemma10C * (HP.b * Real.sqrt HP.β)) x :=
    Haar.Unequal.response HP P hc S hP i₀ hk
  have hw : |A - (HP.p / (1 - HP.p)) * x.transition S HP.p| ≤
      2 * Real.sqrt ε * ((2 * lemma10C) * Real.sqrt (HP.p * HP.b)) := by
    have ht := abs_sub_le A (x.aStar S HP.p) ((HP.p / (1 - HP.p)) * x.transition S HP.p)
    have hn : 0 ≤ Real.sqrt ε * (lemma10C * Real.sqrt (HP.p * HP.b)) := by positivity
    linarith only [ht, hL, hr.1, hn]
  have hphase := phase_scalar HP.p_pos hp1 HP.b_pos.le hε hg.1 hw
  have hsize : 2 ≤ 2 ^ k := by
    calc 2 ≤ 2 ^ 2 := by norm_num
         _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hrot := Coeff.transition_abs_le x (LC.highP_mem_Icc HP) hsize hr
  apply HP.h34_arith (by positivity) hε
  calc
    _ ≤ (1 - HP.p) * (1 / 2 - 2 * (2 * lemma10C) * Real.sqrt (HP.b * ε / HP.p)) := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_right
          (by linarith : 2 * (2 * lemma10C) ≤ (32 / 3) * lemma10C)
          (Real.sqrt_nonneg _)) _) (sub_nonneg.mpr hp1.le)
    _ ≤ x.transition S HP.p := hphase
    _ ≤ |x.transition S HP.p| := le_abs_self _
    _ ≤ (32 / 3) * (lemma10C * (HP.b * Real.sqrt HP.β)) * Real.sqrt ε := hrot
    _ = _ := by ring

/-- The high-regime bound comes from the full path-only Haar experiment
at the unequal budgets. The score is required only in the small-error case. -/
theorem unequal_bound_from_paths :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.CountLE HP.m HP.ℓ →
      ∀ (S : TC.Sectors k D) {ε : ℝ}, TC.ErrLEOnFam2 P S HP.p ε →
      n₀ ≤ 2 ^ k → Haar.Unequal.lowerC / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨n₀, htests⟩ := Full.Unequal.weighted_tests_integrable
  refine ⟨max n₀ 4, ?_⟩
  intro k D _ HP P hc S ε hP hn
  have hn₀ : n₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have h4 : 4 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hk : 2 ≤ k := by
    by_contra! hlt
    interval_cases k <;> norm_num at h4
  have hd : 0 ≤ HP.β * HP.b ^ 2 := mul_nonneg HP.β_pos.le (sq_nonneg _)
  by_cases he : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)
  · let i₀ : TC.Dat k := fun _ => 0
    have hg := (htests HP P hc S hP he hn₀ i₀).2
    exact (div_le_div_of_nonneg_right (min_le_right _ _) hd).trans
      (unequal_path_response_bound HP P hc S i₀ hk hP.toZero hg)
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) hd).trans (not_le.mp he).le

/-- Separate-budget high-regime bound for the original ordering of the boxes. -/
theorem regime_high_sep_from_paths :
    ∃ (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ {α : ℝ}, 0 < α → α ≤ 1 →
        ∀ (k d MA MB : ℕ) [NeZero d], 6 * 2 ^ k ≤ d → n_high ≤ 2 ^ k → MA ≤ MB →
          ((4 : ℝ) ^ k < Sep.β k MA * Sep.b k MB ∨ α * 2 ^ k / 2 < Sep.β k MA) →
          ∀ (P : TC.Protocol d (Fin 2 × Fin d) (Fin 2 × Fin d)),
            P.CountLE (Sep.slotsA k MA) (Sep.slotsB k MB) →
            ∀ ε : ℝ, P.ErrLE ε →
            c_high * (α / 2) ^ 3 / (Sep.β k MA * Sep.b k MB ^ 2) ≤ ε := by
  obtain ⟨n₀, hhigh⟩ := unequal_bound_from_paths
  refine ⟨Haar.Unequal.lowerC, n₀, Haar.Unequal.lowerC_pos, ?_⟩
  intro α hα hα1 k d MA MB _ hd hn hMAB h2 P hcount ε hε
  let HP := Sep.highParams lemma10Consts hα1 k hMAB h2
  have hcount' : P.relabel.CountLE HP.m HP.ℓ :=
    hcount.relabel.mono (Sep.slotsB_le_highParams_m lemma10Consts hα1 k hMAB h2)
      (Sep.slotsA_le_highParams_ℓ lemma10Consts hα1 k hMAB h2)
  have herr : TC.ErrLEOnFam2 P.relabel (TC.Sectors.std hd) HP.p ε :=
    TC.ErrLEOnFam2.of_errLE hε.relabel
  exact Sep.le_of_highParams lemma10Consts hα1 k hMAB h2 hα Haar.Unequal.lowerC_pos.le
    (hhigh HP P.relabel hcount' (TC.Sectors.std hd) herr hn)

end

end Indefinite.V2
