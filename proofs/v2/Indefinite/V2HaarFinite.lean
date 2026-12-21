import Indefinite.V2HaarFiniteDerivatives
import Indefinite.V2HaarFiniteOutputs
import Indefinite.V2HaarDerivU
import Indefinite.V2HaarDerivV

/-!
# The common-record weighted tests for every finite design

For equal budgets, the two lists use the same input filtering rule. The constants and the
threshold are independent of the number of points and the weights of the projective design.
This uniformity allows the passage to independent Haar observations.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

/-- The three variation estimates hold without a protocol error premise or an
asymptotic threshold. The only dimension requirement is k ≥ 2. -/
theorem norm_bounds {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k) (hβ : HP.β = HP.b)
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
    (S : TC.Sectors k D) (des : Design (TC.Dat k)) (hk : 2 ≤ k) :
    let W := highWeightData P S HP des hk lemma10Consts_lam_le_8 hc
    W.normW ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
      W.normSecond ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
      W.normFirst ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  intro W
  have hlam0 : 0 < lemma10Consts.lam := lemma10Consts.lam_pos
  have hlam1 : lemma10Consts.lam ≤ 1 := lemma10Consts_lam_le_8.trans (by norm_num)
  have hinv_le : 1 / lemma10Consts.lam ≤ 1 / lemma10Consts.lam ^ 2 := by
    rw [div_le_div_iff₀ hlam0 (pow_pos hlam0 2)]; nlinarith
  have hsqrt_inv_le : 1 / Real.sqrt lemma10Consts.lam ≤ 1 / lemma10Consts.lam ^ 2 := by
    have hs0 : 0 < Real.sqrt lemma10Consts.lam := Real.sqrt_pos.2 hlam0
    have hs1 : Real.sqrt lemma10Consts.lam ≤ 1 := by
      have : (Real.sqrt lemma10Consts.lam) ^ 2 ≤ 1 ^ 2 := by
        rw [Real.sq_sqrt hlam0.le]; linarith
      nlinarith
    rw [div_le_div_iff₀ hs0 (pow_pos hlam0 2)]
    have hlam_sq_le : lemma10Consts.lam ^ 2 ≤ Real.sqrt lemma10Consts.lam := by
      calc lemma10Consts.lam ^ 2 ≤ lemma10Consts.lam := by nlinarith
        _ = Real.sqrt lemma10Consts.lam * Real.sqrt lemma10Consts.lam :=
            (Real.mul_self_sqrt hlam0.le).symm
        _ ≤ 1 * Real.sqrt lemma10Consts.lam := mul_le_mul_of_nonneg_right hs1 hs0.le
        _ = Real.sqrt lemma10Consts.lam := one_mul _
    linarith
  have hsqrtβ : 1 ≤ Real.sqrt HP.β := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt HP.β := Real.sqrt_le_sqrt HP.one_le_β
  refine ⟨?_, ?_, ?_⟩
  · rw [LC.WeightData.normW]
    have hMW := highWeightData_MW_eq P S HP des hk lemma10Consts_lam_le_8 hc
    have hDW : W.DW = markDW P S des HP.a HP.p :=
      funext fun θ => highWeightData_DW_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hMW, hDW]
    have hW := normW_le_of_unitary P S des HP hc lemma10Consts_lam_le_768
      (LC.wtCorrOut S false) (LAppLemma10Aux.wtCorrOut_unitary S false)
    refine hW.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    unfold lemma10C
    have h1 : 2600 / lemma10Consts.lam ≤ 2600 / lemma10Consts.lam ^ 2 := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 2600)
    have h2 : 2600 / lemma10Consts.lam ^ 2 ≤ 2 * (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact h1.trans h2
  · rw [LC.WeightData.normSecond]
    have hM2 : (fun θ => W.Msecond *ᵥ W.wSecond θ) = fun θ =>
        MsecondOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des HP.a HP.a
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S true θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S true)) :=
      funext fun θ => highWeightData_Msecond_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDU : W.DU = derivDU P S des HP.a HP.a HP.p :=
      funext fun θ => highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hM2, hDU]
    have h1 := output_second_le_L2_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc lemma10Consts_lam_le_160
      S (LC.highP_mem_Icc HP) 0 0 (LC.basisInput S true) (LC.basisInput_norm S true)
      (LC.wtCtrlPathProj S 1) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 1)
      (LC.wtCorrOut S true) (LAppLemma10Aux.wtCorrOut_unitary S true)
    have h2 := derivU_le_equal P S des HP hk hc lemma10Consts_lam_le_160 hβ (LC.highP_mem_Icc HP)
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have h1' : (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam) * HP.b ≤
        (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc1 : 2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ≤ 2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 8)
      have hb1 : HP.b ≤ HP.b * Real.sqrt HP.β := le_mul_of_one_le_right hb0 hsqrtβ
      exact mul_le_mul hc1 hb1 hb0 (by positivity)
    calc _ ≤ (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam) * HP.b +
            (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) := add_le_add h1 h2
      _ ≤ (2 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) +
            (10 : ℝ) ^ 16 / lemma10Consts.lam ^ 2 * (HP.b * Real.sqrt HP.β) :=
          add_le_add h1' le_rfl
      _ = ((2 * (10 : ℝ) ^ 8 + (10 : ℝ) ^ 16) / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
          ring
      _ ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold lemma10C
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  · rw [LC.WeightData.normFirst]
    have hM1 : (fun θ => W.Mfirst *ᵥ W.wFirst θ) = fun θ =>
        MfirstOp P (uvOutDataLens S) (uvRefDataLens k) S.lens_lawful.snd.fst
          TC.Lens.Lawful.whole.fst.snd des HP.a HP.a
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S false θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) :=
      funext fun θ => highWeightData_Mfirst_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDVG : W.DVG = fun θ =>
        derivDV P S des HP.a HP.a HP.p θ +
          derivDG P S des HP.a HP.p θ :=
      funext fun θ => highWeightData_DVG_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hM1, hDVG]
    have h1 := output_first_le_L2_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc lemma10Consts_lam_le_160
      S (LC.highP_mem_Icc HP) 0 0 (LC.basisInput S false) (LC.basisInput_norm S false)
      (LC.wtCtrlPathProj S 0) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 0)
      (LC.wtCorrOut S false) (LAppLemma10Aux.wtCorrOut_unitary S false)
    have h2 := derivVG_le P S des HP hk hc lemma10Consts_lam_le_1024 (LC.highP_mem_Icc HP)
    have hb0 : 0 ≤ HP.b := HP.b_pos.le
    have h1' : (16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam) * HP.b ≤
        (16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc1 : 16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam ≤
          16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hsqrt_inv_le (by positivity : (0 : ℝ) ≤ 16 * 10 ^ 8)
      have hb1 : HP.b ≤ HP.b * Real.sqrt HP.β := le_mul_of_one_le_right hb0 hsqrtβ
      exact mul_le_mul hc1 hb1 hb0 (by positivity)
    have h2' : (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) ≤
        ((10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) := by
      have hc2 : (10 : ℝ) ^ 14 / lemma10Consts.lam ≤ (10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2 := by
        simpa [div_eq_mul_inv] using
          mul_le_mul_of_nonneg_left hinv_le (by positivity : (0 : ℝ) ≤ 10 ^ 14)
      exact mul_le_mul_of_nonneg_right hc2 (by positivity)
    calc _ ≤ (16 * (10 : ℝ) ^ 8 / Real.sqrt lemma10Consts.lam) * HP.b +
            (10 : ℝ) ^ 14 / lemma10Consts.lam * (HP.b * Real.sqrt HP.β) := add_le_add h1 h2
      _ ≤ (16 * (10 : ℝ) ^ 8 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) +
            ((10 : ℝ) ^ 14 / lemma10Consts.lam ^ 2) * (HP.b * Real.sqrt HP.β) :=
          add_le_add h1' h2'
      _ = ((16 * (10 : ℝ) ^ 8 + (10 : ℝ) ^ 14) / lemma10Consts.lam ^ 2) *
            (HP.b * Real.sqrt HP.β) := by ring
      _ ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          unfold lemma10C
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- The four quantitative bounds share one design and one sample device. -/
theorem lemma10_concrete_design :
    ∃ n₀ : ℕ, ∀ {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k) (_ : HP.β = HP.b)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hc : P.CountLE HP.m HP.ℓ)
      (S : TC.Sectors k D) {ε : ℝ} (_ : 0 ≤ ε) (_ : TC.ErrLEOnFam2 P S HP.p ε)
      (_ : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2)),
      (n₀ : ℝ) ≤ (2 : ℝ) ^ k →
      ∀ des : Design (TC.Dat k),
      ∃ (hk : 2 ≤ k) (W : LC.WeightData S HP.p P),
        W = highWeightData P S HP des hk lemma10Consts_lam_le_8 hc ∧
        W.aStar = aStarMark P S des HP.a HP.p ∧
        W.MW = weightedMarkTest P S des HP.a ∧
        (∀ θ : LC.Theta2 k, W.DW θ = markDW P S des HP.a HP.p θ) ∧
        (∀ θ : LC.Theta2 k, W.DU θ = derivDU P S des HP.a HP.a HP.p θ) ∧
        (∀ θ : LC.Theta2 k,
          W.DVG θ = derivDV P S des HP.a HP.a HP.p θ +
            derivDG P S des HP.a HP.p θ) ∧
        HP.p / 2 ≤ W.aStar ∧
        W.normW ≤ lemma10C * Real.sqrt (HP.p * HP.b) ∧
        W.normSecond ≤ lemma10C * (HP.b * Real.sqrt HP.β) ∧
        W.normFirst ≤ lemma10C * (HP.b * Real.sqrt HP.β) := by
  obtain ⟨n_mark, hn_mark⟩ := weighted_score_ge_of_error (cs := lemma10Consts)
    (K_g := 40) (C_bad := 10) (c_bad := 5 / 2) (c₀ := lemma10C0)
    (by norm_num) (by norm_num) (by norm_num)
    lemma10Consts_lam_markScore lemma10Consts_δ_markScore le_rfl
  refine ⟨max n_mark 4, ?_⟩
  intro k D _ HP hβ P hc S ε _ hP hεb hn₀ des
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_right n_mark 4 : (4 : ℝ) ≤ _).trans hn₀
  have hk : 2 ≤ k := by
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have hle : (2 : ℝ) ^ k ≤ 2 := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hk1
        _ = 2 := by norm_num
    linarith
  have hn_m : (n_mark : ℝ) ≤ (2 : ℝ) ^ k :=
    (by exact_mod_cast le_max_left n_mark 4 : (n_mark : ℝ) ≤ _).trans hn₀
  let W := highWeightData P S HP des hk lemma10Consts_lam_le_8 hc
  refine ⟨hk, W, rfl,
    highWeightData_aStar_eq P S HP des hk lemma10Consts_lam_le_8 hc,
    highWeightData_MW_eq P S HP des hk lemma10Consts_lam_le_8 hc,
    fun θ => highWeightData_DW_eq P S HP des hk lemma10Consts_lam_le_8 hc θ,
    fun θ => highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ,
    fun θ => highWeightData_DVG_eq P S HP des hk lemma10Consts_lam_le_8 hc θ,
    ?_, norm_bounds HP hβ P hc S des hk⟩
  · rw [highWeightData_aStar_eq P S HP des hk lemma10Consts_lam_le_8 hc]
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

/-- The manuscript normalization with equal budgets and a uniform threshold. -/
theorem weighted_tests_equal_design :
  ∃ n₀ : ℕ, ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₀ ≤ 2 ^ k →
    ∀ (b : ℝ) (m : ℕ) (hb : (2 : ℝ) ^ k ≤ b) (hm : (m : ℝ) = b * 4 ^ k)
      (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (hAlt : P.Alternating m)
      (ε : ℝ), 0 ≤ ε → TC.ErrLEOnFam2 P (TC.Sectors.std hD) (lemma10Consts.δ / b ^ 2) ε →
      ε ≤ lemma10C0 / b ^ 3 →
      let HP := TC.HighParams.equal lemma10Consts k b m hb hm
      ∃ hk : 2 ≤ k, ∀ des : Design (TC.Dat k),
        let W := highWeightData P (TC.Sectors.std hD) HP des hk lemma10Consts_lam_le_8 hAlt.countLE
        (lemma10Consts.δ / b ^ 2) / 2 ≤ W.aStar ∧
          W.normW ≤ lemma10C * Real.sqrt (lemma10Consts.δ / b) ∧
          W.normSecond ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
          W.normFirst ≤ lemma10C * b ^ ((3 : ℝ) / 2) := by
  obtain ⟨n₀, hn₀⟩ := lemma10_concrete_design
  refine ⟨n₀, ?_⟩
  intro k D _ hD hn b m hb hm P hAlt ε hε hP hεb HP
  have hε' : ε ≤ lemma10C0 / (HP.β * HP.b ^ 2) := by
    rw [show HP.β * HP.b ^ 2 = b ^ 3 from TC.HighParams.equal_βb2]
    exact hεb
  have hp : HP.p = lemma10Consts.δ / b ^ 2 := TC.HighParams.equal_p
  have hP' : TC.ErrLEOnFam2 P (TC.Sectors.std hD) HP.p ε := hp.symm ▸ hP
  have hn' : (n₀ : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hn
  have hmain := hn₀ HP rfl P hAlt.countLE (TC.Sectors.std hD) hε hP' hε' hn'
  obtain ⟨hk, _⟩ := hmain (Design.std (TC.Dat k))
  refine ⟨hk, ?_⟩
  intro des
  obtain ⟨_, W, rfl, _, _, _, _, _, hscore, hw, hu, hvg⟩ := hmain des
  have hb0 : (0 : ℝ) ≤ b := (by positivity : (0 : ℝ) ≤ 2 ^ k).trans hb
  have hpb : HP.p * HP.b = lemma10Consts.δ / b := TC.HighParams.equal_pb
  have h32 : HP.b * Real.sqrt HP.β = b ^ ((3 : ℝ) / 2) :=
    TC.TCParamsAux.mul_sqrt_self_eq_rpow hb0
  rw (occs := .pos [1]) [hp] at hscore
  rw [hpb] at hw
  rw [h32] at hu hvg
  exact ⟨hscore, hw, hu, hvg⟩

/-- The existential formulation follows by taking any one finite projective design. -/
theorem weighted_tests_equal_budget :
  ∃ (δ c₀ C : ℝ) (n₁₀ : ℕ), 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c₀ ∧ 0 < C ∧
    ∀ (k D : ℕ) [NeZero D] (hD : 6 * 2 ^ k ≤ D), n₁₀ ≤ 2 ^ k →
      ∀ (b : ℝ) (m : ℕ), (2 : ℝ) ^ k ≤ b → (m : ℝ) = b * 4 ^ k →
        ∀ (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)), P.Alternating m →
          ∀ ε : ℝ, 0 ≤ ε → TC.ErrLEOnFam2 P (TC.Sectors.std hD) (δ / b ^ 2) ε →
            ε ≤ c₀ / b ^ 3 →
          ∃ W : LC.WeightData (TC.Sectors.std hD) (δ / b ^ 2) P,
            (δ / b ^ 2) / 2 ≤ W.aStar ∧ W.normW ≤ C * Real.sqrt (δ / b) ∧
            W.normSecond ≤ C * b ^ ((3 : ℝ) / 2) ∧ W.normFirst ≤ C * b ^ ((3 : ℝ) / 2) :=
  by
    obtain ⟨n₀, hn₀⟩ := weighted_tests_equal_design
    refine ⟨lemma10Consts.δ, lemma10C0, lemma10C, n₀, lemma10Consts.δ_pos,
      lemma10Consts.δ_le_half, lemma10C0_pos, lemma10C_pos, ?_⟩
    intro k D _ hD hn b m hb hm P hAlt ε hε hP hεb
    obtain ⟨hk, hk'⟩ := hn₀ k D hD hn b m hb hm P hAlt ε hε hP hεb
    let HP := TC.HighParams.equal lemma10Consts k b m hb hm
    let des := Design.std (TC.Dat k)
    let W := highWeightData P (TC.Sectors.std hD) HP des hk lemma10Consts_lam_le_8 hAlt.countLE
    have hp : HP.p = lemma10Consts.δ / b ^ 2 := TC.HighParams.equal_p
    obtain ⟨ha, hw, hu, hv⟩ := hk' des
    have hcast : ∀ (p₀ : ℝ), p₀ = lemma10Consts.δ / b ^ 2 →
        ∀ W₀ : LC.WeightData (TC.Sectors.std hD) p₀ P,
          (lemma10Consts.δ / b ^ 2) / 2 ≤ W₀.aStar →
          W₀.normW ≤ lemma10C * Real.sqrt (lemma10Consts.δ / b) →
          W₀.normSecond ≤ lemma10C * b ^ ((3 : ℝ) / 2) →
          W₀.normFirst ≤ lemma10C * b ^ ((3 : ℝ) / 2) →
        ∃ W' : LC.WeightData (TC.Sectors.std hD) (lemma10Consts.δ / b ^ 2) P,
          (lemma10Consts.δ / b ^ 2) / 2 ≤ W'.aStar ∧
          W'.normW ≤ lemma10C * Real.sqrt (lemma10Consts.δ / b) ∧
          W'.normSecond ≤ lemma10C * b ^ ((3 : ℝ) / 2) ∧
          W'.normFirst ≤ lemma10C * b ^ ((3 : ℝ) / 2) := by
      rintro _ rfl W' ha' hw' hu' hv'
      exact ⟨W', ha', hw', hu', hv'⟩
    exact hcast HP.p hp W ha hw hu hv

end

end Indefinite.LApp.Sampled
