import Indefinite.LAppLemma10

/-!
# The weighted flag score with both returned control values

We keep the flag projector tensored with the identity on the control.
The intermediate estimate `replace_by_J_pt_of_alpha_of_error` already
compares this observable directly with the slope. No projection to a
particular returned control value is needed here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar
noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- The full flag test is continuous in the four hidden Haar pairs. -/
theorem continuous_weightedScoreFullPt (des : Design (TC.Dat k)) (a p : ℝ) :
    Continuous (weightedScoreFullPt P S des a p) := by
  have hc := LC.continuous_markW P S p 0 0 0
  have hcoord : ∀ ω, Continuous fun θ : LC.Theta2 k => LC.markW P S p 0 0 0 θ ω :=
    fun ω => (continuous_apply ω).comp hc
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine continuous_finsetSum _ fun ω _ => ?_
  exact (continuous_star.comp (hcoord ω)).mul
    (continuous_finsetSum _ fun ω' _ => continuous_const.mul (hcoord ω'))

theorem integrable_weightedScoreFullPt (des : Design (TC.Dat k)) (a p : ℝ) :
    Integrable (weightedScoreFullPt P S des a p) (LC.haar2 k) :=
  LC.integrable_compact_of_continuous (LC.haar2 k)
    (continuous_weightedScoreFullPt P S des a p)

/-- Keep the stronger estimate before the projection to correct control.
The bound on the square root in the direct slope comparison leaves room for
changing the final correction on the wrong-control part of the flag. -/
private theorem fullPointwiseBounds [NeZero D] {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hlam8 : cs.lam ≤ 1 / 8) (θ : LC.Theta2 k)
    (hP_box : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k),
      P.error (TC.krausOf (LC.boxA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
        (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
        (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (good : Set (SampleSeq P.L des)) {α : ℝ}
    (hα0 : 0 ≤ α) (ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2)
    (hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α)
    (hε : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2))
    (hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k)
    (hbad : badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b)) :
    5 * HP.p / 8 ≤ weightedScoreFullPt P S des HP.a HP.p θ := by
  have hb1 : 1 ≤ HP.b := HP.one_le_b
  have hb0 : 0 < HP.b := HP.b_pos
  have hβ0 : 0 < HP.β := HP.β_pos
  have hp0 : 0 < HP.p := HP.p_pos
  have hε0 : 0 ≤ ε := LC.nonneg_of_error_le hP_mix
  have hbe : HP.b * ε ≤ HP.p / 3000 := by
    calc HP.b * ε
        ≤ HP.b * ((cs.δ / 3000) / (HP.β * HP.b ^ 2)) :=
          mul_le_mul_of_nonneg_left hε hb0.le
      _ = HP.p / 3000 := by
          rw [TC.HighParams.p]
          field_simp [hb0.ne', hβ0.ne']
  have hε_half : ε ≤ HP.p / 2 := by
    have : ε ≤ HP.b * ε := le_mul_of_one_le_left hε0 hb1
    linarith
  have hP0 := hP_box 0 ⟨by norm_num, by norm_num⟩ 0 0
  have hslope := LC.slope_sum_high_of_error HP hc S θ hP_box
  have hrep := replace_by_J_pt_of_alpha_of_error P S HP hc des hlam8 hε_half θ hP0 hP_mix good hα0 hα
  have hbot : botProb P S HP.p 0 0 0 θ ≤ (3 / 2 : ℝ) * HP.p := by
    have hf := bot_mass_le_of_error P S (LC.highP_mem_Icc HP) (τ := 0) ⟨by norm_num, by norm_num⟩
      0 0 θ hP0
    linarith
  have hterm1 : (1 / (4 : ℝ) ^ k) * HP.p ≤ HP.p / 16 := by
    have h4 : 1 / (4 : ℝ) ^ k ≤ 1 / 16 := by
      have : 1 / (4 : ℝ) ^ k ≤ α + cs.δ + 1 / (4 : ℝ) ^ k := by linarith [cs.δ_pos]
      linarith [show (1 : ℝ) / (1326 : ℝ) ^ 2 ≤ 1 / 16 by norm_num]
    nlinarith
  let u := cs.δ + 1 / (4 : ℝ) ^ k
  have hu : 0 ≤ u := by unfold u; positivity [cs.δ_pos]
  have hsmall : α + u ≤ 1 / (1326 : ℝ) ^ 2 := by simpa only [u, add_assoc] using ht
  have hprod : (1 + 3 * u) * (α + 75 * u) ≤ (1 / 40 : ℝ) ^ 2 := by
    have hu1 : 1 + 3 * u ≤ 4 := by linarith
    have hαu : α + 75 * u ≤ 75 / (1326 : ℝ) ^ 2 := by linarith
    exact (mul_le_mul hu1 hαu (by positivity) (by norm_num)).trans (by norm_num)
  have hrad : Real.sqrt ((1 + 3 * u) * (α + 75 * u)) ≤ (1 / 40 : ℝ) :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, hprod⟩
  have hterm2 : (2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u)) *
      botProb P S HP.p 0 0 0 θ ≤ HP.p / 8 := by
    have h1 : 2 * Real.sqrt ((1 + 3 * u) * (α + 75 * u)) + (α + 114 * u) ≤ (1 / 12 : ℝ) := by linarith
    have hf0 : 0 ≤ botProb P S HP.p 0 0 0 θ := botProb_nonneg P S HP.p 0 0 0 θ
    exact (mul_le_mul_of_nonneg_right h1 hf0).trans (by linarith)
  dsimp only [u] at hterm2
  have hterm3 : LC.C38 * (HP.b * ε) ≤ HP.p / 16 := by
    rw [LC.C38_eq]
    have : ε ≤ HP.b * ε := le_mul_of_one_le_left hε0 hb1
    linarith
  have hterm4 : LC.C38 * (HP.b ^ 3 * Real.exp (-HP.b)) ≤ HP.p / 16 := by
    rw [LC.C38_eq]
    have hexp_ge : HP.b ^ 6 / 720 ≤ Real.exp HP.b := by
      have hs := Real.sum_le_exp_of_nonneg hb0.le 7
      have hterm : HP.b ^ 6 / (Nat.factorial 6 : ℝ) ≤
          ∑ i ∈ Finset.range 7, HP.b ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hb0.le i) (Nat.cast_nonneg _))
          (Finset.mem_range.2 (by norm_num))
      have hfac : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
      rw [hfac] at hterm
      exact hterm.trans hs
    have hinv : Real.exp (-HP.b) ≤ 720 / HP.b ^ 6 := by
      rw [Real.exp_neg, le_div_iff₀ (pow_pos hb0 6), ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos HP.b)]
      linarith
    have hb_ge : 1728000 / cs.δ ≤ HP.b := hn.trans HP.n_le_b
    have hδ_ge : 1728000 / HP.b ≤ cs.δ := by
      rw [div_le_iff₀ hb0]
      have := (div_le_iff₀ cs.δ_pos).1 hb_ge
      linarith
    have hp_ge : cs.δ / HP.b ^ 2 ≤ HP.p := by
      rw [TC.HighParams.p]
      refine div_le_div_of_nonneg_left cs.δ_pos.le (mul_pos hβ0 hb0) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right HP.β_le_b hb0.le
    calc 150 * (HP.b ^ 3 * Real.exp (-HP.b))
        ≤ 150 * (HP.b ^ 3 * (720 / HP.b ^ 6)) := by
          gcongr
      _ = (1728000 / HP.b) / (16 * HP.b ^ 2) := by field_simp [hb0.ne']; ring
      _ ≤ cs.δ / (16 * HP.b ^ 2) := by
          exact div_le_div_of_nonneg_right hδ_ge (by positivity)
      _ = (cs.δ / HP.b ^ 2) / 16 := by ring
      _ ≤ HP.p / 16 := by linarith
  have hterm5 : 96 * HP.b * badSampleMass P S des HP.p θ good ≤ HP.p / 16 := by
    calc 96 * HP.b * badSampleMass P S des HP.p θ good
        ≤ 96 * HP.b * (HP.p / (1536 * HP.b)) :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
      _ = HP.p / 16 := by field_simp [hb0.ne']; ring
  have hdiff := (abs_sub_le_iff.1 hrep).1
  change (1 - 1 / (4 : ℝ) ^ k) * HP.p -
      LC.C38 * (HP.b * ε + HP.b ^ 3 * Real.exp (-HP.b)) ≤ slopeScorePt P S HP.p θ at hslope
  linarith
/-- The same absolute threshold works for each hidden input and every finite design. -/
private theorem fullScoreThreshold {cs : TC.HighConsts} {K_g C_bad c_bad c₀ : ℝ}
    (hKg0 : 0 ≤ K_g) (hCbad : 0 ≤ C_bad) (hcbad : 0 < c_bad)
    (hlam : 108 * cs.lam * (1 + K_g) ≤ 1 / (3 * (1326 : ℝ) ^ 2))
    (hδ : cs.δ ≤ 1 / (3 * (1326 : ℝ) ^ 2))
    (hc0 : c₀ ≤ cs.δ / 3000) :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams cs k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) (des : Design (TC.Dat k)) {ε : ℝ}
      (_ : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) (H Y : LC.PIdx k) (θ : LC.Theta2 k),
        P.error (TC.krausOf (LC.boxA2 S HP.p τ H Y θ)) (TC.krausOf (LC.boxB2 S θ))
          (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) hτ H Y θ))
          (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
      (_ : ∀ (θ : LC.Theta2 k),
        P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
          (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
          (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
      (_ : ε ≤ c₀ / (HP.β * HP.b ^ 2)) (good : Set (SampleSeq P.L des))
      (_ : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
        -((K_g * HP.T₀ : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) ≤ Si des P.pattern .uA s r)
      (_ : ∀ θ : LC.Theta2 k,
        badSampleMass P S des HP.p θ good ≤ C_bad * HP.b ^ 3 * Real.exp (-c_bad * HP.b)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      ∀ θ : LC.Theta2 k, 5 * HP.p / 8 ≤ weightedScoreFullPt P S des HP.a HP.p θ := by
  refine ⟨max 16080 (max ⌈1728000 / cs.δ⌉₊ ⌈1536 * 5040 * C_bad / (cs.δ * c_bad ^ 7)⌉₊), ?_⟩
  intro k D _ HP P hc S des ε hP_box hP_mix hε good hS hbad hn₀
  have hL : P.L ≤ 2 * HP.m := by
    have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
  have hlam8 : cs.lam ≤ 1 / 8 := by nlinarith [cs.lam_pos]
  have hlamKg : cs.lam * K_g ≤ 1 / 4 := by nlinarith [cs.lam_pos]
  set α : ℝ := 108 * cs.lam * (1 + K_g) + 48 / (4 : ℝ) ^ k
  have hα0 : 0 ≤ α := by positivity [cs.lam_pos]
  have h16080 : (16080 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_left 16080 _ : (16080 : ℝ) ≤ _).trans hn₀
  have h4k_ge : (16080 : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    exact pow_le_pow_left₀ (by norm_num) h16080 2
  have ht : α + cs.δ + 1 / (4 : ℝ) ^ k ≤ 1 / (1326 : ℝ) ^ 2 := by
    have h49 : 49 / (4 : ℝ) ^ k ≤ 1 / (3 * (1326 : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsum : α + cs.δ + 1 / (4 : ℝ) ^ k =
        108 * cs.lam * (1 + K_g) + cs.δ + 49 / (4 : ℝ) ^ k := by simp only [α]; ring
    linarith
  have hα : ∀ r ∈ good, ∀ s ∈ markSlotsA P,
      (avg (markDiff des P.pattern HP.a s r * (markDiff des P.pattern HP.a s r)ᴴ)).re ≤ α := by
    intro r hr s hs
    have hsA : P.pattern s = false := (Finset.mem_filter.1 hs).2
    exact avg_markDiff_sq_le_of_lower HP des P.pattern hL hlam8 hKg0 hlamKg hsA r (hS r hr s hs)
  have hε' : ε ≤ (cs.δ / 3000) / (HP.β * HP.b ^ 2) :=
    hε.trans (div_le_div_of_nonneg_right hc0 (by positivity [HP.β_pos, HP.b_pos]))
  have hn : 1728000 / cs.δ ≤ (2 : ℝ) ^ k :=
    (Nat.le_ceil _).trans
      ((by exact_mod_cast (le_max_left _ _).trans (le_max_right 16080 _) : _ ≤ _).trans hn₀)
  have hb_bad : 1536 * 5040 * C_bad / (cs.δ * c_bad ^ 7) ≤ HP.b :=
    (Nat.le_ceil _).trans
      ((by exact_mod_cast (le_max_right _ _).trans (le_max_right 16080 _) : _ ≤ _).trans
        (hn₀.trans HP.n_le_b))
  have hbad' : ∀ θ : LC.Theta2 k, badSampleMass P S des HP.p θ good ≤ HP.p / (1536 * HP.b) := by
    intro θ
    have hb0 : 0 < HP.b := HP.b_pos
    have hβ0 : 0 < HP.β := HP.β_pos
    have hcb : 0 ≤ c_bad * HP.b := by positivity
    have hexp_ge : (c_bad * HP.b) ^ 7 / 5040 ≤ Real.exp (c_bad * HP.b) := by
      have hs := Real.sum_le_exp_of_nonneg hcb 8
      have hterm : (c_bad * HP.b) ^ 7 / (Nat.factorial 7 : ℝ) ≤
          ∑ i ∈ Finset.range 8, (c_bad * HP.b) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hcb i) (Nat.cast_nonneg _))
          (Finset.mem_range.2 (by norm_num))
      have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
      rw [hfac] at hterm
      exact hterm.trans hs
    have hinv : Real.exp (-c_bad * HP.b) ≤ 5040 / (c_bad * HP.b) ^ 7 := by
      rw [show -c_bad * HP.b = -(c_bad * HP.b) by ring, Real.exp_neg,
        le_div_iff₀ (pow_pos (mul_pos hcbad hb0) 7), ← div_eq_inv_mul,
        div_le_iff₀ (Real.exp_pos (c_bad * HP.b))]
      linarith
    have hp_ge : cs.δ / HP.b ^ 2 ≤ HP.p := by
      rw [TC.HighParams.p]
      refine div_le_div_of_nonneg_left cs.δ_pos.le (mul_pos hβ0 hb0) ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right HP.β_le_b hb0.le
    have hcoef : C_bad * 5040 / (c_bad ^ 7 * HP.b) ≤ cs.δ / 1536 := by
      have h1 := (div_le_iff₀ (by positivity [cs.δ_pos] : 0 < cs.δ * c_bad ^ 7)).1 hb_bad
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc badSampleMass P S des HP.p θ good
        ≤ C_bad * HP.b ^ 3 * Real.exp (-c_bad * HP.b) := hbad θ
      _ ≤ C_bad * HP.b ^ 3 * (5040 / (c_bad * HP.b) ^ 7) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (C_bad * 5040 / (c_bad ^ 7 * HP.b)) / HP.b ^ 3 := by
          rw [mul_pow]; field_simp [hb0.ne', hcbad.ne']
      _ ≤ (cs.δ / 1536) / HP.b ^ 3 := div_le_div_of_nonneg_right hcoef (by positivity)
      _ = (cs.δ / HP.b ^ 2) / (1536 * HP.b) := by ring
      _ ≤ HP.p / (1536 * HP.b) := div_le_div_of_nonneg_right hp_ge (by positivity)
  intro θ
  exact fullPointwiseBounds P S HP hc des hlam8 θ
    (fun τ hτ H Y => hP_box τ hτ H Y θ) (hP_mix θ) good hα0 ht hα hε' hn (hbad' θ)

/-- A pointwise score bound with margin for the full-control correction. -/
theorem full_score_pointwise_ge :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k → ∀ (des : Design (TC.Dat k)) (θ : LC.Theta2 k),
      5 * HP.p / 8 ≤ weightedScoreFullPt P S des HP.a HP.p θ := by
  obtain ⟨n_mark, hn_mark⟩ := fullScoreThreshold (cs := lemma10Consts)
    (K_g := 40) (C_bad := 10) (c_bad := 5 / 2) (c₀ := lemma10C0)
    (by norm_num) (by norm_num) (by norm_num)
    lemma10Consts_lam_markScore lemma10Consts_δ_markScore le_rfl
  refine ⟨n_mark, ?_⟩
  intro k D _ HP P hc S ε hP hεb hn_m des
  refine hn_mark HP P hc S des
    (fun τ hτ H Y θ => hP.boxA2 (LC.highP_mem_Icc HP) τ hτ H Y θ)
    (fun θ => hP.mixA2 (LC.highP_mem_Icc HP) θ)
    hεb (Good des P.pattern HP.T₀ 40) ?_ ?_ hn_m
  · intro r hr s _
    simpa [Complex.ofReal_neg] using hr.1 .uA s
  · intro θ
    have hbad_enn : ENNReal.ofReal (badSampleMass P S des HP.p θ
          (Good des P.pattern HP.T₀ 40)) ≤
        ENNReal.ofReal (10 * Real.exp (-(1 / 16 : ℝ) * 40 * HP.b)) := by
      rw [badSampleMass_eq_toOuterMeasure P S des (LC.highP_mem_Icc HP) θ]
      exact bad_mass_le_exp_countLE P des (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ)
        (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ)
        (LC.boxB2_iso S θ) (LC.basisInput S false) (LC.basisInput_norm S false)
        HP hc (by norm_num : (40 : ℝ) ≤ 40)
    have hbad1 : badSampleMass P S des HP.p θ (Good des P.pattern HP.T₀ 40) ≤
        10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
      have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbad_enn
      exact h.trans_eq (by congr 1; ring_nf)
    have hb3 : 1 ≤ HP.b ^ 3 := one_le_pow₀ HP.one_le_b
    calc badSampleMass P S des HP.p θ (Good des P.pattern HP.T₀ 40)
        ≤ 10 * Real.exp (-(5 / 2 : ℝ) * HP.b) := hbad1
      _ ≤ 10 * HP.b ^ 3 * Real.exp (-(5 / 2 : ℝ) * HP.b) := by
          have : 0 ≤ Real.exp (-(5 / 2 : ℝ) * HP.b) := (Real.exp_pos _).le
          nlinarith

/-- Averaging the bound over the four independent hidden pairs. -/
theorem full_score_ge :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k → ∀ (des : Design (TC.Dat k)),
      5 * HP.p / 8 ≤ ∫ θ, weightedScoreFullPt P S des HP.a HP.p θ ∂(LC.haar2 k) := by
  obtain ⟨n₀, h⟩ := full_score_pointwise_ge
  refine ⟨n₀, ?_⟩
  intro k D _ HP P hc S ε hP he hn des
  have hint := integrable_weightedScoreFullPt P S des HP.a HP.p
  have hle := MeasureTheory.integral_mono (integrable_const _) hint (h HP P hc S hP he hn des)
  simpa [MeasureTheory.integral_const] using hle

/-- A change of correction on the control-one part of the flag is harmless if
its score differs from the control-zero contribution by the same error as in
the original flag estimate. This statement is pointwise in the hidden pairs. -/
theorem full_score_pointwise_ge_of_close :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_ : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k → ∀ (des : Design (TC.Dat k)) (θ : LC.Theta2 k) (score : ℝ),
      (ε ≤ HP.p / 2 →
        |score - weightedScorePt P S des HP.a HP.p θ| ≤
          12 * ε + 72 * (lemma10Consts.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ) →
      HP.p / 2 ≤ score := by
  obtain ⟨n₀, h⟩ := full_score_pointwise_ge
  refine ⟨max n₀ 1000, ?_⟩
  intro k D _ HP P hc S ε hP he hn des θ score hscore
  have hn₀ : (n₀ : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_left n₀ 1000 : (n₀ : ℝ) ≤ _).trans hn
  have h1000 : (1000 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_right n₀ 1000 : (1000 : ℝ) ≤ _).trans hn
  have h4 : (1000 : ℝ) ^ 2 ≤ (4 : ℝ) ^ k := by
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    exact pow_le_pow_left₀ (by norm_num) h1000 2
  have hP0 := hP.boxA2 (LC.highP_mem_Icc HP) 0 ⟨by norm_num, by norm_num⟩ 0 0 θ
  have hPm := hP.mixA2 (LC.highP_mem_Icc HP) θ
  have hb0 : 0 < HP.b := HP.b_pos
  have hβ0 : 0 < HP.β := HP.β_pos
  have hp0 : 0 < HP.p := HP.p_pos
  have hε0 : 0 ≤ ε := LC.nonneg_of_error_le hPm
  have hε : ε ≤ HP.p / 3000 := by
    calc ε
          ≤ HP.b * ε := le_mul_of_one_le_left hε0 HP.one_le_b
        _ ≤ HP.b * (lemma10C0 / (HP.β * HP.b ^ 2)) := mul_le_mul_of_nonneg_left he hb0.le
        _ = HP.p / 3000 := by
          rw [TC.HighParams.p, lemma10C0]
          field_simp [hb0.ne', hβ0.ne']
  have hε_half : ε ≤ HP.p / 2 := by linarith
  have hbot : botProb P S HP.p 0 0 0 θ ≤ (3 / 2 : ℝ) * HP.p := by
    have hf := bot_mass_le_of_error P S (LC.highP_mem_Icc HP) (τ := 0) ⟨by norm_num, by norm_num⟩
      0 0 θ hP0
    linarith
  have hcoef : 72 * (lemma10Consts.δ + 1 / (4 : ℝ) ^ k) ≤ 1 / 40 := by
    have hsmall := one_div_le_one_div_of_le (by norm_num : 0 < (1000 : ℝ) ^ 2) h4
    unfold lemma10Consts
    dsimp
    linarith
  have hterm := mul_le_mul hcoef hbot (botProb_nonneg P S HP.p 0 0 0 θ) (by norm_num)
  have hfull := abs_weightedScoreFullPt_sub_weightedScorePt_le_of_error P S HP hc des
    lemma10Consts_lam_le_8 hε_half θ hP0 hPm
  linarith only [hp0, hε, hterm, (abs_sub_le_iff.1 hfull).1,
    (abs_sub_le_iff.1 (hscore hε_half)).2, h HP P hc S hP he hn₀ des θ]

end
end Indefinite.LApp.Haar
