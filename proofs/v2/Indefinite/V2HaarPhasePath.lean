import Indefinite.V2HaarFollow
import Indefinite.V2HaarFullLemma17
import Indefinite.V2HaarFullStarLoss

/-!
# From the path-only score in Lemma 17 to the centered tests of Lemma 8

The wrong returned-control component contributes at most the square root of
the error times the W norm. The phase estimate below pays this cost once
before using the two response inequalities. The final comparison of signed
means in the U experiment restores both control values.
-/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 600000

namespace Indefinite.LApp.Haar

open Indefinite.TC
noncomputable section

/-- A path-only score suffices for the projected transition estimate. -/
theorem Coeff.a_second_of_path_score {k D : ℕ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {S : TC.Sectors k D}
    {p ε b u C A : ℝ} (x : Coeff k P) (hk : 2 ≤ 2 ^ k) (hC : 0 < C)
    (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (ha : p / 2 ≤ A) (hloss : |A - x.aStar S p| ≤ Real.sqrt ε * (C * Real.sqrt (p * b)))
    (hr : Coeff.Response S p ε (C * Real.sqrt (p * b)) u x)
    (hphase : 2 * (2 * C) * Real.sqrt (b * ε / p) ≤ 1 / 4)
    (hord : u * Real.sqrt ε ≤ 1 / 128) : (3 : ℝ) / 64 ≤ x.aSecond S p := by
  have hw : |A - (p / (1 - p)) * x.transition S p| ≤
      2 * Real.sqrt ε * ((2 * C) * Real.sqrt (p * b)) := by
    have htri := abs_sub_le A (x.aStar S p) ((p / (1 - p)) * x.transition S p)
    have hnn : 0 ≤ Real.sqrt ε * (C * Real.sqrt (p * b)) := by positivity
    linarith only [htri, hloss, hr.1, hnn]
  have ht := phase_scalar hp0 (by linarith) hb hε ha hw
  have hlo : (1 : ℝ) / 8 ≤ x.transition S p := by
    have hm := mul_le_mul (show (1 : ℝ) / 2 ≤ 1 - p by linarith)
      (show (1 : ℝ) / 4 ≤ 1 / 2 - 2 * (2 * C) * Real.sqrt (b * ε / p) by linarith)
      (by norm_num) (by linarith)
    linarith only [ht, hm]
  exact second_scalar hp0 hp_half (TC.three_quarters_le_one_sub_inv_four_pow hk)
    hlo hr.2.1 hr.2.2.1 hord

/-- The centered instance in the high range uses the integrated slot
coefficients of the sampled U derivative. -/
theorem regime2_from_path17 :
    ∃ (δ c₂ C₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ) (hb : (2 : ℝ) ^ k ≤ b) (hm : (m : ℝ) = b * 4 ^ k),
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hAlt : P.Alternating m),
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε → b ^ 3 * ε ≤ c₂ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              I.fam.ErrOn P ε ∧
              (∀ (hp : δ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam2 (Sectors.std hD) (δ / b ^ 2) 0 0 0 hp ⟨by norm_num, by norm_num⟩) ∧
              (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b ^ ((3 : ℝ) / 2) ∧
              ∃ hk2 : 2 ≤ k, I = U_centeredTestInstance P (Sectors.std hD)
                (HighParams.equal lemma10Consts k b m hb hm) hk2 lemma10Consts_lam_le_8
                hAlt.countLE (fun _ => 0) := by
  obtain ⟨n₁₀, hmain⟩ := Full.lemma17
  let δ := lemma10Consts.δ
  let c₀ := lemma10C0
  let C := lemma10C
  let Cw := 2 * C
  have hδ0 : 0 < δ := lemma10Consts.δ_pos
  have hδhalf : δ ≤ 1 / 2 := lemma10Consts.δ_le_half
  have hc₀ : 0 < c₀ := lemma10C0_pos
  have hC : 0 < C := lemma10C_pos
  have hCw : 0 < Cw := by unfold Cw; positivity
  refine ⟨δ, min c₀ (min (δ / (64 * Cw ^ 2)) ((1 / (128 * C)) ^ 2)), C, max n₁₀ 4,
    hδ0, hδhalf, lt_min hc₀ (lt_min (div_pos hδ0 (by positivity)) (by positivity)), hC, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hP hsmall
  have hn10 : n₁₀ ≤ 2 ^ k := (le_max_left _ _).trans hn
  have hn4 : 4 ≤ 2 ^ k := (le_max_right _ _).trans hn
  have hk : 2 ≤ 2 ^ k := by omega
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at hn4
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb1 : 1 ≤ b := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hb
  have hp0 : 0 < δ / b ^ 2 := div_pos hδ0 (pow_pos hb0 2)
  have hp_half : δ / b ^ 2 ≤ 1 / 2 := (div_le_self hδ0.le (one_le_pow₀ hb1)).trans hδhalf
  have hpIcc : δ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, by linarith⟩
  have hε : 0 ≤ ε := hP.nonneg hpIcc
  have hεc0 : ε ≤ c₀ / b ^ 3 :=
    (le_div_iff₀' (pow_pos hb0 3)).2 (hsmall.trans (min_le_left _ _))
  let HP := HighParams.equal lemma10Consts k b m hb hm
  let S := Sectors.std hD
  let i₀ : Dat k := fun _ => 0
  have hp : HP.p = δ / b ^ 2 := HighParams.equal_p
  have hP' : ErrLEOnFam2Zero P S HP.p ε := by rw [hp]; exact hP.toZero
  obtain ⟨_, hA, hw, _, _⟩ := hmain k D hD hn10 b m hb hm P hAlt ε hε hP hεc0 i₀
  have hr := response HP rfl P hAlt.countLE S hP' i₀ hk2
  have hu : HP.b * Real.sqrt HP.β = b ^ ((3 : ℝ) / 2) :=
    TCParamsAux.mul_sqrt_self_eq_rpow hb0.le
  have hr' : Coeff.Response S (δ / b ^ 2) ε (C * Real.sqrt (δ / b ^ 2 * b))
      (C * b ^ ((3 : ℝ) / 2)) (tests P S HP.a i₀) := by
    rw [hu, hp] at hr
    exact hr
  have hphase : 2 * Cw * Real.sqrt (b * ε / (δ / b ^ 2)) ≤ 1 / 4 := by
    have hδ : b ^ 3 * ε ≤ δ / (64 * Cw ^ 2) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hratio : b * ε / (δ / b ^ 2) = b ^ 3 * ε / δ := by field_simp [hδ0.ne', hb0.ne']
    have hsq : (2 * Cw * Real.sqrt (b * ε / (δ / b ^ 2))) ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hb0.le hε) hp0.le), hratio]
      have hdiv : b ^ 3 * ε / δ ≤ 1 / (64 * Cw ^ 2) := by
        rw [div_le_div_iff₀ hδ0 (by positivity : (0 : ℝ) < 64 * Cw ^ 2), one_mul]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * Cw ^ 2)).mp hδ
      calc (2 * Cw) ^ 2 * (b ^ 3 * ε / δ)
          ≤ (2 * Cw) ^ 2 * (1 / (64 * Cw ^ 2)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((1 : ℝ) / 4) ^ 2 := by field_simp [hCw.ne']; norm_num
    exact le_of_sq_le_sq hsq (by norm_num)
  have hord : C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε ≤ 1 / 128 := by
    have h128 : b ^ 3 * ε ≤ (1 / (128 * C)) ^ 2 :=
      hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq32 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      rw [← TCParamsAux.mul_sqrt_self_eq_rpow hb0.le, mul_pow, Real.sq_sqrt hb0.le]
      ring
    have hsq : (C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε) ^ 2 ≤ ((1 : ℝ) / 128) ^ 2 := by
      calc (C * b ^ ((3 : ℝ) / 2) * Real.sqrt ε) ^ 2
          = C ^ 2 * ((b ^ ((3 : ℝ) / 2)) ^ 2 * (Real.sqrt ε) ^ 2) := by ring
        _ = C ^ 2 * (b ^ 3 * ε) := by rw [hsq32, Real.sq_sqrt hε]
        _ ≤ C ^ 2 * (1 / (128 * C)) ^ 2 := mul_le_mul_of_nonneg_left h128 (by positivity)
        _ = ((1 : ℝ) / 128) ^ 2 := by field_simp [hC.ne']
    exact le_of_sq_le_sq hsq (by norm_num)
  have hLoss := Full.abs_star_loss P S HP hk2 lemma10Consts_lam_le_8 hAlt.countLE i₀ hP'
  rw [hp] at hLoss
  have hL := hLoss.trans (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg ε))
  have ha₂ := Coeff.a_second_of_path_score (tests P S HP.a i₀) hk hC hp0 hp_half hb0.le
    hε hA hL hr' hphase hord
  have hS := (norm_bounds HP rfl P hAlt.countLE S hk2 i₀).2.1
  rw [hu, hp] at hS
  refine ⟨U_centeredTestInstance P S HP hk2 lemma10Consts_lam_le_8 hAlt.countLE i₀,
    U_centeredTestInstance_errOn P S HP hk2 lemma10Consts_lam_le_8 hAlt.countLE i₀ hP',
    ?_, ?_, ?_, ⟨hk2, rfl⟩⟩
  · intro hp'
    have hf : ∀ p q : ℝ, p = q → ∀ (h : p ∈ Set.Icc (0 : ℝ) 1) (h' : q ∈ Set.Icc (0 : ℝ) 1),
        LC.fam2 S p 0 0 0 h ⟨by norm_num, by norm_num⟩ =
        LC.fam2 S q 0 0 0 h' ⟨by norm_num, by norm_num⟩ := by
      rintro _ _ rfl _ _
      rfl
    exact hf _ _ hp (LC.highP_mem_Icc HP) hp'
  · rw [U_centeredTestInstance_mean, hp]
    exact ha₂
  · rw [U_centeredTestInstance_normD_add_normM, hp]
    exact hS

end
end Indefinite.LApp.Haar
