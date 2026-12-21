import Indefinite.LAppLemma10

/-!
# Uniform finite-design bounds with the transferred short-list input

The original high-regime three norm estimates do not use an approximation assumption.
Their uniformity in the finite design will also apply to the Haar measurements.
-/

set_option autoImplicit false

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

/-- The three variation estimates hold without a protocol error premise or an
asymptotic threshold. The only dimension requirement is k ≥ 2. -/
theorem norm_bounds {k D : ℕ} [NeZero D] (HP : TC.HighParams lemma10Consts k)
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
          TC.Lens.Lawful.whole.fst.snd des HP.a (lemma10Consts.lam / HP.β)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 1)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S true θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S true)) :=
      funext fun θ => highWeightData_Msecond_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDU : W.DU = derivDU P S des HP.a (lemma10Consts.lam / HP.β) HP.p :=
      funext fun θ => highWeightData_DU_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    rw [hM2, hDU]
    have h1 := output_second_le_L2_of_unitary P (uvOutDataLens S) (uvRefDataLens k)
      S.lens_lawful.snd.fst TC.Lens.Lawful.whole.fst.snd des HP hk hc lemma10Consts_lam_le_160
      S (LC.highP_mem_Icc HP) 0 0 (LC.basisInput S true) (LC.basisInput_norm S true)
      (LC.wtCtrlPathProj S 1) (LAppLemma10Aux.norm_wtCtrlPathProj_le S 1)
      (LC.wtCorrOut S true) (LAppLemma10Aux.wtCorrOut_unitary S true)
    have h2 := derivU_le P S des HP hk hc lemma10Consts_lam_le_160 (LC.highP_mem_Icc HP)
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
          TC.Lens.Lawful.whole.fst.snd des HP.a (lemma10Consts.lam / HP.β)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.wtCtrlPathProj S 0)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k)
            (LC.wtCorrOut S false θ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)) :=
      funext fun θ => highWeightData_Mfirst_mulVec_eq P S HP des hk lemma10Consts_lam_le_8 hc θ
    have hDVG : W.DVG = fun θ =>
        derivDV P S des HP.a (lemma10Consts.lam / HP.β) HP.p θ +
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

end

end Indefinite.LApp.Haar.Unequal
