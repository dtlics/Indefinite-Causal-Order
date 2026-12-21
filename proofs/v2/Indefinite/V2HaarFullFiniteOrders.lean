import Indefinite.V2HaarFinite
import Indefinite.V2HaarFullDefs

/-!
# Variation bounds with full returned-control support

The output matrices and output corrections act on both returned-control values.
The four derivative coefficients are unchanged by this choice. We combine the
path-only output estimates with the estimates of the sampled derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

open Matrix QIT

namespace Indefinite.LApp.Haar.Full

noncomputable section

private theorem add_bounds {a b c x y u v : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hc : a + b ≤ c) (hu : u ≤ a * x) (hv : v ≤ b * y) : u + v ≤ c * y := by
  calc
    u + v ≤ a * y + b * y := add_le_add (hu.trans (mul_le_mul_of_nonneg_left hxy ha)) hv
    _ = (a + b) * y := (add_mul _ _ _).symm
    _ ≤ c * y := mul_le_mul_of_nonneg_right hc (hx.trans hxy)

private theorem first_constants :
    16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam +
       (10 : ℝ) ^ 14 / lemma10Consts.lam ≤ lemma10C := by
  have h₀ := lemma10Consts.lam_pos
  have h₁ : lemma10Consts.lam ≤ 1 := lemma10Consts_lam_le_8.trans (by norm_num)
  have hs : lemma10Consts.lam ≤ Real.sqrt lemma10Consts.lam :=
    (Real.le_sqrt h₀.le h₀.le).2 (by nlinarith)
  calc
    _ ≤ 16 * (10 : ℝ) ^ 8 / lemma10Consts.lam + (10 : ℝ) ^ 14 / lemma10Consts.lam :=
      add_le_add (div_le_div_of_nonneg_left (by positivity) h₀ hs) le_rfl
    _ ≤ lemma10C := by norm_num [lemma10C, lemma10Consts]

private theorem second_constants :
    2 * (10 : ℝ) ^ 8 / lemma10Consts.lam +
      (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 ≤ lemma10C := by
  norm_num [lemma10C, lemma10Consts]

variable {k D : ℕ} (HP : TC.HighParams lemma10Consts k)
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D)

/-- Combine bounds on the two output vectors with the U and combined V,G derivatives. -/
theorem norm_orders_of_rms (z : Coeff k P)
    (hFirst : LC.L2 (LC.haar2 k) (fun θ => z.Mfirst *ᵥ corrected S HP.p P false θ) ≤
      (16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam) * HP.b)
    (hSecond : LC.L2 (LC.haar2 k) (fun θ => z.Msecond *ᵥ corrected S HP.p P true θ) ≤
      (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam) * HP.b)
    (hU : LC.L2 (LC.haar2 k) (z.DU S HP.p) ≤
      (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β))
    (hVG : LC.L2 (LC.haar2 k) (z.DVG S HP.p) ≤
      (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β)) :
    normSecond S HP.p z ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
    normFirst S HP.p z ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  have h₀ := lemma10Consts.lam_pos
  have hβ : 1 ≤ Real.sqrt HP.β := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt HP.one_le_β)
  have hb := HP.b_pos.le
  have hxy := le_mul_of_one_le_right hb hβ
  exact ⟨add_bounds (by positivity) hb hxy second_constants hSecond hU,
    add_bounds (by positivity) hb hxy first_constants hFirst hVG⟩

/-- Both derivative estimates for the actual full-control coefficient tuple. -/
theorem ofWeight_derivative_rms (hβ : HP.β = HP.b) (hc : P.CountLE HP.m HP.ℓ)
    (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    let W := Sampled.highWeightData P S HP des hk lemma10Consts_lam_le_8 hc
    let z := Full.ofWeight W
    LC.L2 (LC.haar2 k) (z.DU S HP.p) ≤
        (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) ∧
      LC.L2 (LC.haar2 k) (z.DVG S HP.p) ≤
        (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) := by
  intro W z
  change LC.L2 (LC.haar2 k) W.DU ≤ _ ∧ LC.L2 (LC.haar2 k) W.DVG ≤ _
  have hDU : W.DU = Sampled.derivDU P S des HP.a HP.a HP.p :=
    funext fun θ => Sampled.highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
  have hDVG : W.DVG = fun θ => Sampled.derivDV P S des HP.a HP.a HP.p θ +
      derivDG P S des HP.a HP.p θ :=
    funext fun θ => Sampled.highWeightData_DVG_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
  rw [hDU, hDVG]
  exact ⟨Sampled.derivU_le_equal P S des HP hk hc lemma10Consts_lam_le_160 hβ
    (LC.highP_mem_Icc HP), Sampled.derivVG_le P S des HP hk hc lemma10Consts_lam_le_1024
    (LC.highP_mem_Icc HP)⟩

end

end Indefinite.LApp.Haar.Full
