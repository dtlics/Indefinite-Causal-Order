import Indefinite.LAppDerivUSupport
import Indefinite.V2HaarSampled

/-! # Lifting and bounding the sampled B test in the A-supply calculation -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
open Indefinite.LApp.LAppDerivUVAAux hiding supA_liftSupRE_transJRef norm_transJRef_le_eight comm_envRegOp_transJ_Lt_uva

namespace Indefinite.LApp.Sampled.LAppDerivUVAAux
noncomputable section

variable {k D : ℕ}

open Classical in
/-- Adding the unused counter and Bell pairs preserves the sampled test.
Only the reference and the tested B input occur in the register action. -/
theorem supA_liftSupRE_transJRef {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m)) TC.Lens.Lawful.empty hrL.fst
    supA_liftSupRE (m := m) (X := X) P (transJRef P rL hrL des θ_val t r) =
      Ji ℛ_s des P.pattern θ_val t r .ref := by
  intro rL hrL ℛ_s
  change supA_liftSupRE (m := m) (X := X) P
    (Ji (uvRefEnvRegs P.L k) des P.pattern θ_val t r .ref) = _
  unfold Ji sampleJ
  rw [supA_liftSupRE_smul,
    supA_liftSupRE_op2 P (a := .ref) (b := .slotIn t) (by simp) (by simp) (by simp)]

/-- Uniform norm bound, including reset records. -/
theorem norm_transJRef_le_eight {cs : TC.HighConsts}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (des : Design (TC.Dat k))
    (HP : TC.HighParams cs k) (hk : 2 ≤ k) (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 160)
    (t : Fin P.L) (r : SampleSeq P.L des) :
    ‖transJRef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des HP.a t r‖ ≤ 8 := by
  have hL : P.L ≤ 2 * HP.m := by
    have := P.countA_add_countB; have := HP.ℓ_le_m; have := hc.countA_le; have := hc.countB_le; omega
  exact norm_transJRef_le P _ _ des HP hk hL (by linarith) t r

/-- The sign and ordinary-call projections can be passed through the full signed term. -/
theorem comm_envRegOp_transJ_Lt_uva {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a_val θ_val : ℝ) (M : CMatrix (TC.Dat k))
    (E : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (t : Fin P.L) (r : SampleSeq P.L des)
    (rL : TC.Lens (LC.Ref k) (TC.Dat k)) (hrL : rL.Lawful)
    (hop1 : ∀ (a : TC.Addr P.L) (A : CMatrix (TC.Dat k)),
      Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
        ((TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
          (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL.fst TC.Lens.Lawful.empty hrL.fst).op1 a A))
    (hdisj : ∀ (s : Fin P.L), s ≠ t → ∀ B : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k)),
      Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
        (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) s B)) :
    let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
      (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k)) rL.fst TC.Lens.Lawful.empty hrL.fst
    Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
      ((Ji ℛ_s des P.pattern θ_val t r .ref) *
        LtCfg (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k))
          rL.fst TC.Lens.Lawful.empty hrL.fst des P.pattern a_val M t r) := by
  intro ℛ_s
  have hJ : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
      (Ji ℛ_s des P.pattern θ_val t r .ref) :=
    by
      rw [Ji_eq_pauli_sum ℛ_s des P.pattern θ_val t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
      exact Commute.smul_right (Commute.sum_right _ _ _ fun _ _ =>
        (hop1 .ref _).mul_right (hop1 (.slotIn t) _)) _
  have hL : Commute (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) t E)
      (LtCfg (TC.Lens.empty (α := Fin D × P.Mem) (V := TC.Dat k))
        rL.fst TC.Lens.Lawful.empty hrL.fst des P.pattern a_val M t r) := by
    unfold LtCfg; dsimp only
    refine Commute.sum_right _ _ _ fun s hs => ?_
    have hst : s ≠ t := ne_of_lt (Finset.mem_filter.mp hs).2.2.1
    refine Commute.smul_right ?_ _
    refine (((hdisj s hst _).mul_right (hdisj s hst _)).mul_right (hop1 (.slotIn s) _)).mul_right ?_
    rw [EstSample_eq_pauli_sum ℛ_s des P.pattern a_val hst r]
    exact Commute.smul_right (Commute.sum_right _ _ _ fun Q _ =>
      (hop1 (.slotOut s) _).mul_right (hop1 (.slotOut t) _)) _
  exact hJ.mul_right hL

end
end Indefinite.LApp.Sampled.LAppDerivUVAAux
