import Indefinite.V2HaarFollow
import Indefinite.V2HaarUnequalResponse

/-!
# High-budget lower bounds from the continuous measured record

This module connects the explicit Haar construction to the centered-test
interface used by the lower bound, including the full error quantifiers.
The equal-budget branch uses two sampled input inverses. The unequal-budget
appendix retains the operator inverse on the short list.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 600000

namespace Indefinite.LApp.Haar

open Indefinite.TC
noncomputable section

/-- The centered instance in the high range uses the integrated slot
coefficients of the sampled U derivative. -/
theorem regime2_instance_explicit :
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
  obtain ⟨n₁₀, hmain⟩ := lemma17
  let δ := lemma10Consts.δ
  let c₀ := lemma10C0
  let C := lemma10C
  have hδ0 : 0 < δ := lemma10Consts.δ_pos
  have hδhalf : δ ≤ 1 / 2 := lemma10Consts.δ_le_half
  have hc₀ : 0 < c₀ := lemma10C0_pos
  have hC : 0 < C := lemma10C_pos
  refine ⟨δ, min c₀ (min (δ / (64 * C ^ 2)) ((1 / (128 * C)) ^ 2)), C, max n₁₀ 4,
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
  obtain ⟨_, hA, _, hS, _⟩ := hmain k D hD hn10 b m hb hm P hAlt ε hε hP hεc0 i₀
  have hr := response HP rfl P hAlt.countLE S hP' i₀ hk2
  have hu : HP.b * Real.sqrt HP.β = b ^ ((3 : ℝ) / 2) :=
    TCParamsAux.mul_sqrt_self_eq_rpow hb0.le
  have hr' : Coeff.Response S (δ / b ^ 2) ε (C * Real.sqrt (δ / b ^ 2 * b))
      (C * b ^ ((3 : ℝ) / 2)) (tests P S HP.a i₀) := by
    rw [hu, hp] at hr
    exact hr
  have hphase : 2 * C * Real.sqrt (b * ε / (δ / b ^ 2)) ≤ 1 / 4 := by
    have hδ : b ^ 3 * ε ≤ δ / (64 * C ^ 2) :=
      hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hratio : b * ε / (δ / b ^ 2) = b ^ 3 * ε / δ := by field_simp [hδ0.ne', hb0.ne']
    have hsq : (2 * C * Real.sqrt (b * ε / (δ / b ^ 2))) ^ 2 ≤ ((1 : ℝ) / 4) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg hb0.le hε) hp0.le), hratio]
      have hdiv : b ^ 3 * ε / δ ≤ 1 / (64 * C ^ 2) := by
        rw [div_le_div_iff₀ hδ0 (by positivity : (0 : ℝ) < 64 * C ^ 2), one_mul]
        exact (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * C ^ 2)).mp hδ
      calc (2 * C) ^ 2 * (b ^ 3 * ε / δ)
          ≤ (2 * C) ^ 2 * (1 / (64 * C ^ 2)) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = ((1 : ℝ) / 4) ^ 2 := by field_simp [hC.ne']; norm_num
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
  have ha₂ := Coeff.a_second_ge_of_response (tests P S HP.a i₀) hk hp0 hp_half hb0.le
    hε hA hr' hphase hord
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

/-- Forget the identity of the witness to match the general centered-test interface. -/
theorem regime2_instance :
    ∃ (δ c₂ C₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧ 0 < C₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε → b ^ 3 * ε ≤ c₂ →
            ∃ I : CenteredTestInstance (Sectors.std hD) P,
              I.fam.ErrOn P ε ∧
              (∀ (hp : δ / b ^ 2 ∈ Set.Icc (0 : ℝ) 1),
                I.fam = LC.fam2 (Sectors.std hD) (δ / b ^ 2) 0 0 0 hp ⟨by norm_num, by norm_num⟩) ∧
              (3 : ℝ) / 64 ≤ I.mean ∧ I.normD + I.normM ≤ C₂ * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨δ, c, C, n, hδ, hδ', hc, hC, h⟩ := regime2_instance_explicit
  refine ⟨δ, c, C, n, hδ, hδ', hc, hC, ?_⟩
  intro k D _ hD hn b m hb hm P ha ε hP he
  obtain ⟨I, herr, hfam, hmean, hnorm, _⟩ := h k D hD hn b m hb hm P ha ε hP he
  exact ⟨I, herr, hfam, hmean, hnorm⟩

/-- Equal alternating budgets, with accuracy restricted to the regime-2 family. -/
theorem regime2 :
    ∃ (δ c₂ : ℝ) (n₂ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₂ ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₂ ≤ 2 ^ k →
        ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
          ∀ (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
            ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) (δ / b ^ 2) ε → c₂ ≤ b ^ 3 * ε := by
  obtain ⟨δ, c₂, C₂, n₂, hδ0, hδhalf, hc₂, hC₂, hinst⟩ := regime2_instance
  refine ⟨δ, min c₂ (((3 : ℝ) / 64 / (2 * C₂)) ^ 2), n₂,
    hδ0, hδhalf, lt_min hc₂ (by positivity), ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hP
  rcases le_or_gt (b ^ 3 * ε) c₂ with hle | hgt
  · obtain ⟨I, hIerr, -, hmean, hnorm⟩ := hinst k D hD hn b m hb hm P hAlt ε hP hle
    have hbnd := bound_of_instance_of_error I hIerr (by norm_num) hmean hnorm
    have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
    have hsq32 : (b ^ ((3 : ℝ) / 2)) ^ 2 = b ^ 3 := by
      rw [← TCParamsAux.mul_sqrt_self_eq_rpow hb0.le, mul_pow, Real.sq_sqrt hb0.le]
      ring
    have hdiv : ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 ≤ b ^ 3 * ε := by
      have h1 : ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 / b ^ 3 ≤ ε := by
        calc ((3 : ℝ) / 64 / (2 * C₂)) ^ 2 / b ^ 3
            = ((3 : ℝ) / 64 / (2 * (C₂ * b ^ ((3 : ℝ) / 2)))) ^ 2 := by
              rw [← hsq32]; ring
          _ ≤ ε := hbnd
      exact (div_le_iff₀' (pow_pos hb0 3)).mp h1
    exact (min_le_right _ _).trans hdiv
  · exact (min_le_left _ _).trans hgt.le

/-- The asymmetric-budget estimate for the same family, using the
short-list rule of the unequal-budget appendix. -/
theorem regime_high :
    ∃ (cs : HighConsts) (c_high : ℝ) (n_high : ℕ), 0 < c_high ∧
      ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n_high ≤ 2 ^ k →
        ∀ (HP : HighParams cs k) (P : Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)),
          P.CountLE HP.m HP.ℓ → ∀ ε : ℝ, ErrLEOnFam2 P (Sectors.std hD) HP.p ε →
          c_high / (HP.β * HP.b ^ 2) ≤ ε := by
  obtain ⟨n₀, h⟩ := Unequal.bound
  refine ⟨lemma10Consts, Unequal.lowerC, n₀, Unequal.lowerC_pos, ?_⟩
  intro k D _ hD hn HP P hc ε hP
  exact h HP P hc (Sectors.std hD) hP hn

end

end Indefinite.LApp.Haar
