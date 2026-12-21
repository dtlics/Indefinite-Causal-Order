import Indefinite.V2HaarFullMarkMass

/-!
# Quantitative comparison of the two marked scores

Decompose the difference by the set of marked slots. The sector estimate
charges 12 times the wrong-control mass and 24 times its normalized mark count.
The new correction preserves both quantities by the sampled mass identities.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Full
noncomputable section

variable {k D : ℕ}
variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

open private
  LAppMarkScoreAux.bot_weight_sum_high_of_error
  LAppMarkScoreAux.commute_ctrl1BotOut_parityZ
  LAppMarkScoreAux.commute_markSetProj_devOut
  LAppMarkScoreAux.commute_markSetProj_outRefOp
  LAppMarkScoreAux.commute_markSetProj_weightedMarkSum
  LAppMarkScoreAux.commute_outRefOp_devOut
  LAppMarkScoreAux.commute_outRefOp_weightedMarkSum_of_comm
  LAppMarkScoreAux.commute_pathProj_lens_op
  LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero
  LAppMarkScoreAux.normSq_ctrl1BotOut_le_botOut
  LAppMarkScoreAux.normSq_outRefOp_unitary
  LAppMarkScoreAux.parityZ_mul_ctrlBotOut_add_ctrl1
  LAppMarkScoreAux.parityZ_unitary
  LAppMarkScoreAux.sector_sum_inner_eq
  LAppMarkScoreAux.sum_devOut_normSq
  LAppMarkScoreAux.sum_markSetProj_normSq
  from Indefinite.LAppMarkScore

/-- Pointwise cost of the additional returned-control sector. The two error
hypotheses involve only the family members used at this hidden-gate draw. -/
theorem abs_weightedScoreBothPt_sub_weightedScorePt_le_of_error [NeZero D] {cs : TC.HighConsts}
    (HP : TC.HighParams cs k) (hc : P.CountLE HP.m HP.ℓ) (des : Design (TC.Dat k)) {ε : ℝ}
    (hlam8 : cs.lam ≤ 1 / 8) (hε : ε ≤ HP.p / 2) (θ : LC.Theta2 k)
    (hP_box : P.error (TC.krausOf (LC.boxA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.boxA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε)
    (hP_mix : P.error (TC.krausOf (LC.mixA2 S HP.p 0 0 0 θ)) (TC.krausOf (LC.boxB2 S θ))
      (TC.krausOf_complete (LC.mixA2_iso S (LC.highP_mem_Icc HP) ⟨by norm_num, by norm_num⟩ 0 0 θ))
      (TC.krausOf_complete (LC.boxB2_iso S θ)) ≤ ε) :
    |weightedScoreBothPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ| ≤
      12 * ε + 72 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
  have hbd : HP.a * (P.L : ℝ) ≤ 2 * cs.lam * (2 : ℝ) ^ k := by
    have hL : P.L ≤ 2 * HP.m := by
      have := hc.countA_le; have := hc.countB_le; have := HP.ℓ_le_m; have := P.countA_add_countB; omega
    have hL' : (P.L : ℝ) ≤ 2 * (HP.b * 4 ^ k) := by
      calc (P.L : ℝ) ≤ 2 * (HP.m : ℝ) := by exact_mod_cast hL
        _ = 2 * (HP.b * 4 ^ k) := by rw [HP.hm]
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    refine (mul_le_mul_of_nonneg_left hL' HP.a_pos.le).trans_eq ?_
    rw [TC.HighParams.a, TC.HighParams.T₀, h4]
    field_simp [HP.b_pos.ne', h2.ne']
  set w := corrected S HP.p P false θ
  set wBot := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w
  set w1 := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ w
  have hdiff : weightedScoreBothPt P S des HP.a HP.p θ - weightedScorePt P S des HP.a HP.p θ =
      ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
        (star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
            (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
          (weightedMarkSum P S des HP.a r *ᵥ
            (markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))).re := by
    have hpref : weightedMarkOpFull P S des HP.a -
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) * weightedMarkTest P S des HP.a =
        LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
          ∑ r : SampleSeq P.L des,
            (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
              weightedMarkSum P S des HP.a r *
              devOut P (LC.Ref k) (sampleDevice P.L des) r := by
      have hsub_op : ∀ A B : CMatrix ((Fin 2 × Fin D) × LC.Ref k),
          LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) A - LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) B =
            LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (A - B) := fun A B => by
        ext ω ω'; simp only [Matrix.sub_apply, LC.outRefOp_apply]; split_ifs <;> simp
      rw [weightedMarkOpFull, weightedMarkTest, ← Matrix.mul_assoc, LC.outRefOp_mul,
        ← Matrix.sub_mul, hsub_op, LAppMarkScoreAux.parityZ_mul_ctrlBotOut_add_ctrl1]
    rw [weightedScoreBothPt, ← weightedScorePt_eq_of_corr P S des HP.a HP.p θ
      (corr S false θ) (ctrlBotOut_mul_corr_conjTranspose S θ)]
    change (star w ⬝ᵥ (weightedMarkOpFull P S des HP.a *ᵥ w)).re -
      (star w ⬝ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *
        weightedMarkTest P S des HP.a) *ᵥ w)).re = _
    rw [← Complex.sub_re, ← dotProduct_sub,
      ← Matrix.sub_mulVec, hpref, Matrix.mul_sum, Matrix.sum_mulVec,
      dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    set D_r := devOut P (LC.Ref k) (sampleDevice P.L des) r
    set Q₁ := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S)
    set Zp := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S)
    have hterm_eq : star w ⬝ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
            D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w) =
        ∑ M : Finset (Fin P.L),
          star (Zp *ᵥ (markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ (markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1))) := by
      have hQ₁_sq : Q₁ * Q₁ = Q₁ := by rw [LC.outRefOp_mul, ctrl1BotOut_mul_self]
      have hQ₁_h : Q₁ᴴ = Q₁ := by rw [LC.outRefOp_conjTranspose, (ctrl1BotOut_isHermitian S).eq]
      have hZp_h : Zpᴴ = Zp := by rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
      have hcQ₁D : Q₁ * D_r = D_r * Q₁ := (LAppMarkScoreAux.commute_outRefOp_devOut P des _ r).eq
      have hcZpD : Zp * D_rᴴ = D_rᴴ * Zp := by
        have h := congrArg Matrix.conjTranspose (LAppMarkScoreAux.commute_outRefOp_devOut P des (LC.parityZ S) r).eq
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZp_h] at h
        exact h.symm
      have hcQ₁Dh : Q₁ * D_rᴴ = D_rᴴ * Q₁ := by
        have h := congrArg Matrix.conjTranspose hcQ₁D
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ₁_h] at h
        exact h.symm
      have hcQ₁W : Q₁ * weightedMarkSum P S des HP.a r = weightedMarkSum P S des HP.a r * Q₁ :=
        (LAppMarkScoreAux.commute_outRefOp_weightedMarkSum_of_comm P S (ctrl1BotOut S)
          (fun A => by
            rw [Commute, SemiconjBy, ctrl1BotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul])
          (fun A => by
            rw [Commute, SemiconjBy, ctrl1BotOut, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.one_mul, (LAppMarkScoreAux.commute_pathProj_lens_op S .bot A).eq])
          des HP.a r).eq
      have hrew : star w ⬝ᵥ
            ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
              D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w) =
          star (Zp *ᵥ (D_r *ᵥ w1)) ⬝ᵥ (weightedMarkSum P S des HP.a r *ᵥ (D_r *ᵥ w1)) := by
        have hmat : LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
              D_rᴴ * weightedMarkSum P S des HP.a r * D_r =
            Q₁ᴴ * D_rᴴ * Zpᴴ * weightedMarkSum P S des HP.a r * D_r * Q₁ := by
          rw [hQ₁_h, hZp_h, ← (LAppMarkScoreAux.commute_ctrl1BotOut_parityZ S).eq, ← LC.outRefOp_mul]
          calc Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * D_r
              = Q₁ * Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by rw [hQ₁_sq]
            _ = Q₁ * (Q₁ * Zp) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by
                  simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * (Q₁ * D_rᴴ) * weightedMarkSum P S des HP.a r * D_r := by
                  have hQZ : Q₁ * Zp = Zp * Q₁ := by
                    rw [LC.outRefOp_mul, LC.outRefOp_mul,
                      (LAppMarkScoreAux.commute_ctrl1BotOut_parityZ S).eq]
                  calc Q₁ * (Q₁ * Zp) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r
                      = Q₁ * (Zp * Q₁) * D_rᴴ * weightedMarkSum P S des HP.a r * D_r := by rw [hQZ]
                    _ = Q₁ * Zp * (Q₁ * D_rᴴ) * weightedMarkSum P S des HP.a r * D_r := by
                          simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * D_rᴴ * (Q₁ * weightedMarkSum P S des HP.a r) * D_r := by
                  rw [hcQ₁Dh]; simp only [Matrix.mul_assoc]
            _ = Q₁ * Zp * D_rᴴ * weightedMarkSum P S des HP.a r * (Q₁ * D_r) := by
                  rw [hcQ₁W]; simp only [Matrix.mul_assoc]
            _ = Q₁ * D_rᴴ * Zp * weightedMarkSum P S des HP.a r * D_r * Q₁ := by
                  rw [hcQ₁D]
                  have : Q₁ * Zp * D_rᴴ = Q₁ * D_rᴴ * Zp := by
                    rw [Matrix.mul_assoc, hcZpD, ← Matrix.mul_assoc]
                  rw [this]; simp only [Matrix.mul_assoc]
        calc star w ⬝ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S * ctrl1BotOut S) *
                D_rᴴ * weightedMarkSum P S des HP.a r * D_r) *ᵥ w)
            = star w ⬝ᵥ ((Q₁ᴴ * D_rᴴ * Zpᴴ * weightedMarkSum P S des HP.a r * D_r * Q₁) *ᵥ w) := by
                rw [hmat]
          _ = star w ⬝ᵥ (Q₁ᴴ *ᵥ (D_rᴴ *ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ (Q₁ *ᵥ w)))))) := by
                simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
          _ = star (Q₁ *ᵥ w) ⬝ᵥ (D_rᴴ *ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1)))) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = star (D_r *ᵥ w1) ⬝ᵥ (Zpᴴ *ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1))) := by
                rw [show Q₁ *ᵥ w = w1 from rfl, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
          _ = star (Zp *ᵥ (D_r *ᵥ w1)) ⬝ᵥ (weightedMarkSum P S des HP.a r *ᵥ
                (D_r *ᵥ w1)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      rw [hrew]
      have hrew_M := LAppMarkScoreAux.sector_sum_inner_eq P S (weightedMarkSum P S des HP.a r)
        (fun M => LAppMarkScoreAux.commute_markSetProj_weightedMarkSum P S M des HP.a r)
        (D_r *ᵥ w1)
      simpa only [Zp] using hrew_M
    simp only [Matrix.mul_assoc] at hterm_eq ⊢
    rw [hterm_eq, Complex.re_sum]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun M _ hM => ?_
    have hsub : ¬ M ⊆ markSlotsA P := fun h => hM (Finset.mem_powerset.2 h)
    have h0 : markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1) = 0 := by
      have hc1 : Commute (markSetProj (k := k) P M) D_r :=
        LAppMarkScoreAux.commute_markSetProj_devOut P des M r
      have hc2 : Commute (markSetProj (k := k) P M) Q₁ :=
        LAppMarkScoreAux.commute_markSetProj_outRefOp P M (ctrl1BotOut S)
      have hc3 : Commute (markSetProj (k := k) P M)
          (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (corr S false θ))ᴴ := by
        rw [LC.outRefOp_conjTranspose]
        exact LAppMarkScoreAux.commute_markSetProj_outRefOp P M _
      calc markSetProj (k := k) P M *ᵥ (D_r *ᵥ w1)
          = D_r *ᵥ (markSetProj (k := k) P M *ᵥ w1) := by
              rw [Matrix.mulVec_mulVec, hc1.eq, ← Matrix.mulVec_mulVec]
        _ = D_r *ᵥ (Q₁ *ᵥ (markSetProj (k := k) P M *ᵥ w)) := by
              congr 1
              rw [show w1 = Q₁ *ᵥ w from rfl, Matrix.mulVec_mulVec, hc2.eq, ← Matrix.mulVec_mulVec]
        _ = D_r *ᵥ (Q₁ *ᵥ ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (corr S false θ))ᴴ *ᵥ
              (markSetProj (k := k) P M *ᵥ
                LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)))) := by
              congr 2
              rw [show w = _ *ᵥ _ from rfl, Matrix.mulVec_mulVec, hc3.eq, ← Matrix.mulVec_mulVec]
        _ = 0 := by
              rw [LAppMarkScoreAux.markSetProj_mul_eq_of_subset_zero P _ _ _ hsub,
                Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
    simp [h0]
  rw [hdiff]
  calc |∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          (star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
              (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))).re|
      ≤ ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          ‖star (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
              (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1))) ⬝ᵥ
            (weightedMarkSum P S des HP.a r *ᵥ
              (markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)))‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M _ =>
            Complex.abs_re_le_norm _))
    _ ≤ ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
          (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) *
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun M hM => ?_
        set z := markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)
        set z' := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ z
        refine weighted_mark_on_sector_le P S des HP.a_pos.le cs.lam_pos.le hlam8 hbd r M
          (Finset.mem_powerset.1 hM) z z' ?_ ?_ ?_
        · intro ω hω; dsimp only [z]; rw [markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
        · intro ω hω
          have hc := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (LC.parityZ S)).symm.eq
          have : z' = markSetProj (k := k) P M *ᵥ
              (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (LC.parityZ S) *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) := by
            simp only [z', z, Matrix.mulVec_mulVec, Matrix.mul_assoc, hc]
          rw [this, markSetProj, Matrix.mulVec_diagonal, if_neg hω, zero_mul]
        · rw [LAppMarkScoreAux.normSq_outRefOp_unitary P (LAppMarkScoreAux.parityZ_unitary S) z]
    _ = 12 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
            ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
              (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
          24 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
            ((M.card : ℝ) / (4 : ℝ) ^ k) *
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
        calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                (12 + 24 * (M.card : ℝ) / (4 : ℝ) ^ k) *
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
            = ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                (12 * ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
                  24 * (((M.card : ℝ) / (4 : ℝ) ^ k) * ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = 12 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                  (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 +
              24 * ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                ((M.card : ℝ) / (4 : ℝ) ^ k) *
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 12 * ε + 24 * (3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
              ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
                  ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                    (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun r _ => Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            _ = ∑ ω, ‖w1 ω‖ ^ 2 := by
                simp_rw [LAppMarkScoreAux.sum_markSetProj_normSq P]
                exact LAppMarkScoreAux.sum_devOut_normSq P des w1
            _ ≤ ε := (ctrl1_mass_eq P S HP.p θ).trans_le
                (ctrl1_bot_mass_le_of_error P S (LC.highP_mem_Icc HP) θ hP_box)
        · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          have hle_bot : ∀ (r : SampleSeq P.L des) (M : Finset (Fin P.L)),
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2 ≤
              ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 := by
            intro r M
            have h1 : markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1) =
                LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                  (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
              have hc1 := (LAppMarkScoreAux.commute_outRefOp_devOut P des (ctrl1BotOut S) r).symm.eq
              have hc2 := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (ctrl1BotOut S)).eq
              calc markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ w))
                  = markSetProj (k := k) P M *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hc1, ← Matrix.mulVec_mulVec]
                _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
                      (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hc2, ← Matrix.mulVec_mulVec]
            have h2 : markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot) =
                LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                  (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
              have hc1 := (LAppMarkScoreAux.commute_outRefOp_devOut P des (botOut S) r).symm.eq
              have hc2 := (LAppMarkScoreAux.commute_markSetProj_outRefOp P M (botOut S)).eq
              calc markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ w))
                  = markSetProj (k := k) P M *ᵥ
                      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                        (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      congr 1; rw [Matrix.mulVec_mulVec, hc1, ← Matrix.mulVec_mulVec]
                _ = LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ
                      (markSetProj (k := k) P M *ᵥ (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w)) := by
                      rw [Matrix.mulVec_mulVec, hc2, ← Matrix.mulVec_mulVec]
            rw [h1, h2]
            exact LAppMarkScoreAux.normSq_ctrl1BotOut_le_botOut P S _
          calc ∑ r : SampleSeq P.L des, ∑ M ∈ (markSlotsA P).powerset,
                  ((M.card : ℝ) / (4 : ℝ) ^ k) *
                    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ w1)) ω‖ ^ 2
              ≤ ∑ r : SampleSeq P.L des, ∑ M : Finset (Fin P.L),
                  ((M.card : ℝ) / (4 : ℝ) ^ k) *
                    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
                      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ wBot)) ω‖ ^ 2 :=
                Finset.sum_le_sum fun r _ =>
                  (Finset.sum_le_sum fun M _ =>
                    mul_le_mul_of_nonneg_left (hle_bot r M) (by positivity)).trans
                  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
                    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            _ ≤ 3 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by
                dsimp only [wBot, w]
                simp_rw [sampled_bot_mass_eq P S HP.p θ des]
                exact LAppMarkScoreAux.bot_weight_sum_high_of_error P S HP hc des hε θ hP_box hP_mix
    _ = 12 * ε + 72 * (cs.δ + 1 / (4 : ℝ) ^ k) * botProb P S HP.p 0 0 0 θ := by ring

end
end Indefinite.LApp.Haar.Full
