import Indefinite.TCRegimeHigh

/-!
Scalar consequences of the mark and order responses. No sampling model
enters these implications, so they apply directly to integrated observables.
-/

set_option autoImplicit false

namespace Indefinite.LApp.Haar

noncomputable section

variable {p ε b C A F G T B κ : ℝ}

/-- Solve the mark response for the common input correlation. -/
theorem phase_scalar (hp0 : 0 < p) (hp1 : p < 1) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (ha : p / 2 ≤ A)
    (hw : |A - (p / (1 - p)) * T| ≤ 2 * Real.sqrt ε * (C * Real.sqrt (p * b))) :
    (1 - p) * (1 / 2 - 2 * C * Real.sqrt (b * ε / p)) ≤ T := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hm : p / 2 - 2 * C * Real.sqrt (p * b * ε) ≤ (p / (1 - p)) * T := by
    rw [Real.sqrt_mul' (p * b) hε]
    linarith only [ha, (le_abs_self _).trans hw]
  have hq : Real.sqrt (p * b * ε) / p = Real.sqrt (b * ε / p) := by
    have hpbe : 0 ≤ p * b * ε := mul_nonneg (mul_nonneg hp0.le hb) hε
    calc
      _ = Real.sqrt (p * b * ε) / Real.sqrt (p ^ 2) := by rw [Real.sqrt_sq hp0.le]
      _ = Real.sqrt (p * b * ε / p ^ 2) := (Real.sqrt_div hpbe (p ^ 2)).symm
      _ = Real.sqrt (b * ε / p) := by congr 1; field_simp [hp0.ne']
  calc
    _ = ((1 - p) / p) * (p / 2 - 2 * C * Real.sqrt (p * b * ε)) := by
      rw [← hq]
      field_simp [hp0.ne']
    _ ≤ ((1 - p) / p) * ((p / (1 - p)) * T) :=
      mul_le_mul_of_nonneg_left hm (div_nonneg h1p.le hp0.le)
    _ = T := by field_simp [hp0.ne', h1p.ne']

/-- The two order responses and their transfer bound the same correlation from above. -/
theorem rotation_scalar (hp : p ∈ Set.Icc (0 : ℝ) 1) (hk : (3 : ℝ) / 4 ≤ κ)
    (hf : |F - κ * T| ≤ 2 * B * Real.sqrt ε)
    (htr : |F - (1 - p) * G| ≤ 4 * B * Real.sqrt ε)
    (hg : |G| ≤ 2 * B * Real.sqrt ε) :
    |T| ≤ (32 / 3) * B * Real.sqrt ε := by
  have hgs : |(1 - p) * G| ≤ 2 * B * Real.sqrt ε := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp.2)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hp.1)).trans hg
  have hκ : 0 ≤ κ := by linarith
  have he : |κ * T| ≤ 8 * B * Real.sqrt ε := by
    have h1 := abs_le.mp hf
    have h2 := abs_le.mp htr
    have h3 := abs_le.mp hgs
    exact abs_le.mpr ⟨by linarith only [h1.2, h2.1, h3.1],
      by linarith only [h1.1, h2.2, h3.2]⟩
  rw [abs_mul, abs_of_nonneg hκ] at he
  linarith only [he, mul_le_mul_of_nonneg_right hk (abs_nonneg T)]

/-- The lower estimate for the second score uses only the phase, the first
response and the order comparison. It is independent of the upper estimate
for the second score. -/
theorem second_scalar (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hk : (3 : ℝ) / 4 ≤ κ)
    (ht : (1 : ℝ) / 8 ≤ T)
    (hf : |F - κ * T| ≤ 2 * B * Real.sqrt ε)
    (htr : |F - (1 - p) * G| ≤ 4 * B * Real.sqrt ε)
    (hord : B * Real.sqrt ε ≤ 1 / 128) : (3 : ℝ) / 64 ≤ G := by
  have hkT : (3 : ℝ) / 32 ≤ κ * T := by
    have h := mul_le_mul hk ht (by norm_num) (by linarith)
    linarith only [h]
  have hg : (3 : ℝ) / 64 ≤ (1 - p) * G := by
    linarith only [hkT, (abs_le.mp hf).1, (abs_le.mp htr).2, hord]
  have hg0 : 0 ≤ G := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (show 0 < 1 - p by linarith) h
    linarith
  exact hg.trans (mul_le_of_le_one_left hg0 (sub_le_self _ hp0.le))

end

end Indefinite.LApp.Haar
