import Indefinite.V2HaarUnequalResponse
import Indefinite.V2HaarCompressTransition

/-!
# Input correlation for the unequal-budget construction

The phase variation reads the input score on the long list. The transfer on the
short list does not affect this expectation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

theorem transition_eq_ET {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hlam : cs.lam ≤ 1 / 8) (hc : P.CountLE HP.m HP.ℓ) (i₀ : TC.Dat k) :
    Coeff.transition S HP.p (tests P S HP i₀) = (ET P S HP.p (inputTests P HP.a i₀)).re := by
  obtain ⟨B, hb⟩ := exists_kernel_bound P S HP hc hlam
  exact transition_eq_ET_of_transferred P S HP hk hlam hc i₀ (kernel P S (cs.lam / HP.β) HP.a)
    (stronglyMeasurable_kernel P S _ _) B hb
    (fun des => design_kernel_eq_weight P S HP des hk hlam hc)

/-- The Haar test coefficients are independent of the chosen basis column. -/
theorem tests_eq {k D : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    {cs : TC.HighConsts} (HP : TC.HighParams cs k) (i₀ i₁ : TC.Dat k) :
    tests P S HP i₀ = tests P S HP i₁ := by
  unfold tests
  rw [unitLaw_eq i₀ i₁]

/-- Phase and order estimates in terms of the direct sample correlation.
Both statements use the same input observable and the same continuous record. -/
theorem phase_rotation {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) {ε : ℝ} (hP : TC.ErrLEOnFam2Zero P S HP.p ε)
    (i₀ : TC.Dat k) (hk : 2 ≤ k) :
    let x := tests P S HP i₀
    let t := (ET P S HP.p (inputTests P HP.a i₀)).re
    (HP.p / 2 ≤ x.aStar S HP.p →
      (1 - HP.p) * (1 / 2 - 2 * lemma10C * Real.sqrt (HP.b * ε / HP.p)) ≤ t) ∧
    |t| ≤ (32 / 3) * (lemma10C * (HP.b * Real.sqrt HP.β)) * Real.sqrt ε := by
  intro x t
  have hr := response HP P hc S hP i₀ hk
  have ht : x.transition S HP.p = t :=
    transition_eq_ET P S HP hk lemma10Consts_lam_le_8 hc i₀
  have hp := LC.highP_mem_Icc HP
  have hdim : 2 ≤ 2 ^ k := by
    calc 2 = (2 : ℕ) ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← ht]
  exact ⟨fun ha => Coeff.transition_ge x HP.p_pos
    (lt_of_le_of_lt HP.p_le_half (by norm_num)) HP.b_pos.le (hP.nonneg hp) ha hr,
    Coeff.transition_abs_le x hp hdim hr⟩

end

end Indefinite.LApp.Haar.Unequal
