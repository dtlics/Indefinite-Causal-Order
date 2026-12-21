import Indefinite.LAppDerivG
import Indefinite.V2HaarDerivVIntegrals
import Indefinite.V2HaarDerivVGt
import Indefinite.V2HaarDerivVEq
import Indefinite.V2HaarDerivVLt

/-!
# Combined sampled V and G variation

The V estimate uses the same scalar-normalized inverse and the same sample on
both sides. The two remaining G contributions are unchanged, so their bounds are
reused directly from Indefinite.LAppDerivG.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

section DerivV

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

set_option maxHeartbeats 1200000 in
/-- Squared L² bound for V combined with the early G terms. -/
theorem derivV_add_derivG_B_lt_sq_le (des : Design (TC.Dat k)) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∫ θ, ∑ ω,
        ‖(derivDV P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 25 / cs.lam * (HP.β * HP.b ^ 2) := by
  have hsq : ∀ θ : LC.Theta2 k,
      ∑ ω, ‖(derivDV P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ≤
        3 * (∑ ω, ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2) +
        3 * (∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2) +
        3 * (∑ ω, ‖(derivDV_eq P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2) := by
    intro θ
    rw [derivDV_eq_add]
    have hpt : ∀ ω,
        ‖(derivDV_lt P S des HP.a HP.a p θ +
            derivDV_gt P S des HP.a HP.a p θ +
            derivDV_eq P S des HP.a HP.a p θ +
            derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ≤
          3 * ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2 +
          3 * ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2 +
          3 * ‖(derivDV_eq P S des HP.a HP.a p θ +
            derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 := by
      intro ω
      set a := derivDV_lt P S des HP.a HP.a p θ ω
      set b := derivDV_gt P S des HP.a HP.a p θ ω
      set c := (derivDV_eq P S des HP.a HP.a p θ +
        derivDG_B_lt P S des HP.a p θ) ω
      have heq : (derivDV_lt P S des HP.a HP.a p θ +
            derivDV_gt P S des HP.a HP.a p θ +
            derivDV_eq P S des HP.a HP.a p θ +
            derivDG_B_lt P S des HP.a p θ) ω = a + b + c := by
        simp only [a, b, c, Pi.add_apply]; ring
      rw [heq]
      have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      have h2 : (‖a‖ + ‖b‖ + ‖c‖) ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
      have h3 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      linarith
    calc ∑ ω, _ ≤ ∑ ω, (3 * ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2 +
            3 * ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2 +
            3 * ‖(derivDV_eq P S des HP.a HP.a p θ +
              derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2) := Finset.sum_le_sum fun ω _ => hpt ω
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

  obtain ⟨hint_lt, hint_gt, hint_eq, hint, _, _, _⟩ := integrable_derivVG_terms P S des HP.a p
  have hadd1 : Integrable (fun θ =>
      3 * ∑ ω, ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2 +
      3 * ∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2) (LC.haar2 k) :=
    (hint_lt.const_mul 3).add (hint_gt.const_mul 3)
  have h1 := integral_mono hint (hadd1.add (hint_eq.const_mul 3)) hsq
  change ∫ θ, _ ∂(LC.haar2 k) ≤
    ∫ θ, ((3 * ∑ ω, ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2 +
        3 * ∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2) +
      3 * ∑ ω, ‖(derivDV_eq P S des HP.a HP.a p θ +
        derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2) ∂(LC.haar2 k) at h1
  rw [integral_add hadd1 (hint_eq.const_mul 3),
    integral_add (hint_lt.const_mul 3) (hint_gt.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul] at h1
  have hlt := derivV_lt_sq_le P S des HP hk hc hlam hp
  have hgt := derivV_gt_sq_le P S des HP hk hc hlam hp
  have heq := derivV_eq_add_derivG_B_lt_sq_le P S des HP hk hc hlam hp
  have hpos : 0 < HP.β * HP.b ^ 2 / cs.lam :=
    div_pos (mul_pos HP.β_pos (pow_pos HP.b_pos 2)) cs.lam_pos
  have hc1 : (3 * (10 : ℝ) ^ 24 + 3 * (10 : ℝ) ^ 20 + 3 * (10 : ℝ) ^ 20) ≤ (10 : ℝ) ^ 25 := by
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hc1 hpos.le
  calc ∫ θ, ∑ ω, ‖(derivDV P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k)
      ≤ 3 * ∫ θ, ∑ ω, ‖derivDV_lt P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) +
        3 * ∫ θ, ∑ ω, ‖derivDV_gt P S des HP.a HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) +
        3 * ∫ θ, ∑ ω, ‖(derivDV_eq P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k) := h1
    _ ≤ 3 * ((10 : ℝ) ^ 24 / cs.lam * (HP.β * HP.b ^ 2)) +
        3 * ((10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2)) +
        3 * ((10 : ℝ) ^ 20 / cs.lam * (HP.β * HP.b ^ 2)) := by linarith
    _ = (3 * (10 : ℝ) ^ 24 + 3 * (10 : ℝ) ^ 20 + 3 * (10 : ℝ) ^ 20) * (HP.β * HP.b ^ 2 / cs.lam) := by ring
    _ ≤ (10 : ℝ) ^ 25 * (HP.β * HP.b ^ 2 / cs.lam) := hmul
    _ = (10 : ℝ) ^ 25 / cs.lam * (HP.β * HP.b ^ 2) := by ring

/-- **Combined `[H27](b)` bound** (consumer bridge for `LAppDerivG.derivVG_le`):
`‖𝒟_V v_first + 𝒟G_{B, s < t} v_first‖₂ ≤ (10¹³ / λ) (b √β)`. -/
theorem derivV_add_derivG_B_lt_le (des : Design (TC.Dat k)) {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (∫ θ, ∑ ω,
        ‖(derivDV P S des HP.a HP.a p θ +
          derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (10 : ℝ) ^ 13 / cs.lam * (HP.b * Real.sqrt HP.β) := by
  refine (Real.sqrt_le_sqrt (derivV_add_derivG_B_lt_sq_le P S des HP hk hc hlam hp)).trans ?_
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hlam1 : cs.lam ≤ 1 := by linarith
  have hβ0 : 0 ≤ HP.β := HP.β_pos.le
  have hb0 : 0 ≤ HP.b := HP.b_pos.le
  have hpow : (10 : ℝ) ^ 25 / cs.lam * (HP.β * HP.b ^ 2) ≤
      ((10 : ℝ) ^ 13 / cs.lam * (HP.b * Real.sqrt HP.β)) ^ 2 := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hβ0]
    have h1 : (10 : ℝ) ^ 25 ≤ ((10 : ℝ) ^ 13) ^ 2 := by norm_num
    have h2 : 1 / cs.lam ≤ 1 / cs.lam ^ 2 := by
      rw [div_le_div_iff₀ hlam0 (pow_pos hlam0 2)]
      nlinarith
    calc (10 : ℝ) ^ 25 / cs.lam * (HP.β * HP.b ^ 2)
        = (10 : ℝ) ^ 25 * (1 / cs.lam) * (HP.b ^ 2 * HP.β) := by ring
      _ ≤ ((10 : ℝ) ^ 13) ^ 2 * (1 / cs.lam ^ 2) * (HP.b ^ 2 * HP.β) := by
          gcongr
      _ = ((10 : ℝ) ^ 13) ^ 2 / cs.lam ^ 2 * (HP.b ^ 2 * HP.β) := by ring
  exact (Real.sqrt_le_sqrt hpow).trans_eq (Real.sqrt_sq (by positivity))

end DerivV

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (des : Design (TC.Dat k))

set_option maxHeartbeats 1200000 in
/-- Combined (V, G) bound with sampled inverse weights on both lists. -/
theorem derivVG_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 1024)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (∫ θ, ∑ ω,
        ‖(derivDV P S des HP.a HP.a p θ +
          derivDG P S des HP.a p θ) ω‖ ^ 2 ∂(LC.haar2 k)) ≤
      (10 : ℝ) ^ 14 / cs.lam * (HP.b * Real.sqrt HP.β) := by
  have hRHS_nn : 0 ≤ (10 : ℝ) ^ 14 / cs.lam * (HP.b * Real.sqrt HP.β) := by
    positivity [cs.lam_pos, HP.b_pos]
  have hlam0 : 0 < cs.lam := cs.lam_pos
  have hlam160 : cs.lam ≤ 1 / 160 := by linarith
  have hlam1 : cs.lam ≤ 1 := by linarith
  have hβ0 : 0 ≤ HP.β := HP.β_pos.le
  have hb0 : 0 ≤ HP.b := HP.b_pos.le
  refine (Real.sqrt_le_iff.2 ⟨hRHS_nn, ?_⟩)
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hβ0]
  have hpt : ∀ θ : LC.Theta2 k,
      ∑ ω, ‖(derivDV P S des HP.a HP.a p θ + derivDG P S des HP.a p θ) ω‖ ^ 2 ≤
        3 * (∑ ω, ‖(derivDV P S des HP.a HP.a p θ +
            derivDG_B_lt P S des HP.a p θ) ω‖ ^ 2) +
        3 * (∑ ω, ‖derivDG_B_gt P S des HP.a p θ ω‖ ^ 2) +
        3 * (∑ ω, ‖derivDG_A P S des HP.a p θ ω‖ ^ 2) := fun θ => by
    rw [derivDG_eq_add P S des HP.a p θ,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    set a := (derivDV P S des HP.a HP.a p θ + derivDG_B_lt P S des HP.a p θ) ω
    set b := derivDG_B_gt P S des HP.a p θ ω
    set c := derivDG_A P S des HP.a p θ ω
    have heq : (derivDV P S des HP.a HP.a p θ +
        (derivDG_B_lt P S des HP.a p θ + derivDG_B_gt P S des HP.a p θ +
          derivDG_A P S des HP.a p θ)) ω = a + b + c := by
      simp only [a, b, c, Pi.add_apply]; ring
    rw [heq]
    have hn : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsq : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]

  obtain ⟨_, _, _, hint_1, hint_2, hint_3, hint_tot⟩ := integrable_derivVG_terms P S des HP.a p
  have hmono := integral_mono hint_tot (((hint_1.const_mul 3).add (hint_2.const_mul 3)).add
    (hint_3.const_mul 3)) hpt
  have hadd1 := integral_add ((hint_1.const_mul 3).add (hint_2.const_mul 3)) (hint_3.const_mul 3)
  have hadd2 := integral_add (hint_1.const_mul 3) (hint_2.const_mul 3)
  dsimp only [Pi.add_apply] at hmono hadd1 hadd2
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have h1 := derivV_add_derivG_B_lt_sq_le P S des HP hk hc hlam160 hp
  have h2 : ∫ θ, ∑ ω, ‖derivDG_B_gt P S des HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 20 / cs.lam ^ 2 * (HP.β * HP.b ^ 2) := by
    refine (integral_mono hint_2 (integrable_const _) fun θ =>
      derivG_B_le P S des HP hk hc hlam hp θ).trans_eq ?_
    simp [integral_const]
  have h3 : ∫ θ, ∑ ω, ‖derivDG_A P S des HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k) ≤
      (10 : ℝ) ^ 13 / cs.lam ^ 2 * (HP.β * HP.b ^ 2) := by
    refine (integral_mono hint_3 (integrable_const _) fun θ =>
      derivGdag_A_le P S des HP hk hc hlam hp θ).trans_eq ?_
    simp [integral_const]
  have hinv : 1 / cs.lam ≤ 1 / cs.lam ^ 2 := by
    rw [div_le_div_iff₀ hlam0 (pow_pos hlam0 2)]; nlinarith
  have hβb : 0 ≤ HP.β * HP.b ^ 2 := mul_nonneg hβ0 (sq_nonneg HP.b)
  have h1' : (10 : ℝ) ^ 25 / cs.lam * (HP.β * HP.b ^ 2) ≤
      (10 : ℝ) ^ 25 / cs.lam ^ 2 * (HP.β * HP.b ^ 2) := by
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 10 ^ 25)) hβb
    simpa [div_eq_mul_inv, mul_assoc] using this
  have hfac : 0 ≤ HP.β * HP.b ^ 2 / cs.lam ^ 2 := by positivity
  simp only [Pi.add_apply] at h1 hmono ⊢
  calc ∫ θ, ∑ ω, ‖derivDV P S des HP.a HP.a p θ ω + derivDG P S des HP.a p θ ω‖ ^ 2 ∂(LC.haar2 k)
      ≤ 3 * ((10 : ℝ) ^ 25 / cs.lam ^ 2 * (HP.β * HP.b ^ 2)) +
        3 * ((10 : ℝ) ^ 20 / cs.lam ^ 2 * (HP.β * HP.b ^ 2)) +
        3 * ((10 : ℝ) ^ 13 / cs.lam ^ 2 * (HP.β * HP.b ^ 2)) := by linarith
    _ = 3 * ((10 : ℝ) ^ 25 + (10 : ℝ) ^ 20 + (10 : ℝ) ^ 13) * (HP.β * HP.b ^ 2 / cs.lam ^ 2) := by
        ring
    _ ≤ ((10 : ℝ) ^ 14) ^ 2 * (HP.β * HP.b ^ 2 / cs.lam ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hfac
    _ = ((10 : ℝ) ^ 14) ^ 2 / cs.lam ^ 2 * (HP.b ^ 2 * HP.β) := by ring

end

end Indefinite.LApp.Sampled
