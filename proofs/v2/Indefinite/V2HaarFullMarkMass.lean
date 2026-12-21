import Indefinite.V2HaarFullMarkBase
import Indefinite.V2HaarFullFacts
import Indefinite.V2HaarFullClosed

/-!
# How the returned control affects the marked test

The old correction and the path-only correction act identically on
the control-zero marked sector. On the other sector the new correction
can rotate the data. It preserves each sampled sector's mass.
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

open private LAppLemma10Aux.pathProj_mul_wtRot_self LAppLemma10Aux.wtRot_mul_pathProj_of_ne
  LAppLemma10Aux.pathProj_mul_wtRot_of_ne from Indefinite.LAppLemma10
open private LAppMarkScoreAux.commute_markCorr_botOut LAppMarkScoreAux.normSq_outRefOp_unitary
  LAppMarkScoreAux.commute_markSetProj_outRefOp LAppMarkScoreAux.commute_outRefOp_devOut
  from Indefinite.LAppMarkScore

theorem continuous_weightedScoreBothPt (des : Design (TC.Dat k)) (a p : ℝ) :
    Continuous (weightedScoreBothPt P S des a p) := by
  have hc := continuous_corrected S p P false
  have hcoord : ∀ ω, Continuous fun θ : LC.Theta2 k => corrected S p P false θ ω :=
    fun ω => (continuous_apply ω).comp hc
  refine Complex.continuous_re.comp ?_
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  refine continuous_finsetSum _ fun ω _ => ?_
  exact (continuous_star.comp (hcoord ω)).mul
    (continuous_finsetSum _ fun ω' _ => continuous_const.mul (hcoord ω'))

theorem integrable_weightedScoreBothPt (des : Design (TC.Dat k)) (a p : ℝ) :
    Integrable (weightedScoreBothPt P S des a p) (LC.haar2 k) :=
  LC.integrable_compact_of_continuous (LC.haar2 k)
    (continuous_weightedScoreBothPt P S des a p)

/-- Only the control-zero marked subspace is used in the filtered score. -/
theorem ctrlBotOut_mul_corr_conjTranspose (θ : LC.Theta2 k) :
    ctrlBotOut S * (corr S false θ)ᴴ = ctrlBotOut S * (LC.markCorr S θ)ᴴ := by
  rw [← LAppLemma10Aux.ctrlBotOut_mul_wtCorr_conjTranspose]
  rw [ctrlBotOut, corr, LC.wtCorr, LC.wtCorrOut, LC.wtAtCtrl, LC.orderCtrl]
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_single, star_one, ← Matrix.mul_kronecker_mul,
    mul_add, mul_sub, Matrix.single_mul_single_same, mul_one, sub_self,
    Matrix.zero_kronecker, add_zero]

private theorem commute_target (θ : LC.Theta2 k) :
    Commute (LC.wtCorrTarget S false θ) (S.pathProj .bot) := by
  have hW : LC.wtRot S .bot (LC.gate2 θ.W) * S.pathProj .bot =
      LC.wtRot S .bot (LC.gate2 θ.W) := by
    rw [LC.wtRot, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
      mul_one, Matrix.mul_one]
  simp only [Commute, SemiconjBy, LC.wtCorrTarget, add_mul, mul_add, sub_mul, mul_sub, one_mul,
    mul_one, LAppLemma10Aux.pathProj_mul_wtRot_self, hW,
    LAppLemma10Aux.wtRot_mul_pathProj_of_ne S (show TC.Path.zero ≠ .bot by decide),
    LAppLemma10Aux.pathProj_mul_wtRot_of_ne S (show TC.Path.bot ≠ .zero by decide),
    S.pathProj_mul_pathProj_of_ne (show TC.Path.zero ≠ .bot by decide),
    S.pathProj_mul_pathProj_of_ne (show TC.Path.bot ≠ .zero by decide)]

private theorem commute_corr_path (θ : LC.Theta2 k) (A : CMatrix (Fin 2)) :
    Commute (corr S false θ) ((A ⊗ₖ S.pathProj .bot) ⊗ₖ (1 : CMatrix (LC.Ref k))) := by
  rw [Commute, SemiconjBy, corr, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    (commute_target S θ).eq, Matrix.mul_one]

private theorem commute_markCorr_ctrl1 (θ : LC.Theta2 k) :
    Commute (LC.markCorr S θ) (ctrl1BotOut S) := by
  rw [Commute, SemiconjBy, LC.markCorr, ctrl1BotOut, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, add_mul, mul_add]
  simp only [← Matrix.mul_kronecker_mul,
    Matrix.single_mul_single_of_ne _ _ _ _ (show (0 : Fin 2) ≠ 1 by decide) _,
    Matrix.single_mul_single_of_ne _ _ _ _ (show (1 : Fin 2) ≠ 0 by decide) _,
    Matrix.zero_kronecker, zero_add, Matrix.one_mul, Matrix.mul_one]

private theorem projected_sq (B : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) (hB : B.IsHermitian)
    (T : CMatrix (LC.OmegaOut2 P k))
    (hT : ∀ U, Commute T (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U : CMatrix ((Fin 2 × Fin D) × LC.Ref k))))
    (U : CMatrix ((Fin 2 × Fin D) × LC.Ref k)) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hc : Commute U B) (v : LC.OmegaOut2 P k → ℂ) :
    ∑ ω, ‖(T *ᵥ (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) B *ᵥ
      ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) U)ᴴ *ᵥ v))) ω‖ ^ 2 =
    ∑ ω, ‖(T *ᵥ (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) B *ᵥ v)) ω‖ ^ 2 := by
  have hUB : B * Uᴴ = Uᴴ * B := by
    simpa only [Matrix.conjTranspose_mul, hB.eq] using congrArg Matrix.conjTranspose hc.eq
  have hU' : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  rw [LC.outRefOp_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, LC.outRefOp_mul, hUB, ← LC.outRefOp_mul, ← Matrix.mul_assoc, (hT _).eq,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, LAppMarkScoreAux.normSq_outRefOp_unitary P hU',
    ← Matrix.mulVec_mulVec]

theorem ctrl1_mass_eq (p : ℝ) (θ : LC.Theta2 k) :
    ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
      corrected S p P false θ) ω‖ ^ 2 =
    ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (ctrl1BotOut S) *ᵥ
      LC.markW P S p 0 0 0 θ) ω‖ ^ 2 := by
  have h := projected_sq P (ctrl1BotOut S) (ctrl1BotOut_isHermitian S) 1
    (fun _ => Commute.one_left _)
  let v := LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)
  simpa only [Matrix.one_mulVec] using
    (h _ (corr_unitary S false θ) (commute_corr_path S θ _) v).trans
      (h _ (LC.markCorr_mem_unitaryGroup S θ) (commute_markCorr_ctrl1 S θ) v).symm

theorem sampled_bot_mass_eq (p : ℝ) (θ : LC.Theta2 k) (des : Design (TC.Dat k))
    (r : SampleSeq P.L des) (M : Finset (Fin P.L)) :
    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ corrected S p P false θ))) ω‖ ^ 2 =
    ∑ ω, ‖(markSetProj (k := k) P M *ᵥ
      (devOut P (LC.Ref k) (sampleDevice P.L des) r *ᵥ
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ LC.markW P S p 0 0 0 θ))) ω‖ ^ 2 := by
  have h := projected_sq P (botOut S) (ctrlBotProj_isHermitian S)
    (markSetProj (k := k) P M * devOut P (LC.Ref k) (sampleDevice P.L des) r)
    (fun U => (LAppMarkScoreAux.commute_markSetProj_outRefOp P M U).mul_left
      (LAppMarkScoreAux.commute_outRefOp_devOut P des U r).symm)
  let v := LC.final P (LC.boxA2 S p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false)
  simpa only [← Matrix.mulVec_mulVec] using
    (h _ (corr_unitary S false θ) (commute_corr_path S θ _) v).trans
      (h _ (LC.markCorr_mem_unitaryGroup S θ) (LAppMarkScoreAux.commute_markCorr_botOut S θ) v).symm

end
end Indefinite.LApp.Haar.Full
