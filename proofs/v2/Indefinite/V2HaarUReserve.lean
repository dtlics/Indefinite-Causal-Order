import Indefinite.LAppDerivUReserve
import Indefinite.V2HaarUSupport

/-! # Locality of the sampled B test on the reserve registers -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT
open Indefinite.LApp.LAppDerivUVAAux hiding supA_liftSupRE_transJRef blockIndep_liftSupRE_transJRef_aux supA_transJRef_blockIndep transJRef_commute_op1_uva

namespace Indefinite.LApp.Sampled.LAppDerivUVAAux
noncomputable section

variable {k D : ℕ}

open Classical in
/-- The sampled insertion leaves every disjoint reserve block untouched. -/
theorem blockIndep_liftSupRE_transJRef_aux {m : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    {V : Type} [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens (X × (LC.Ref k × SupRem k m) × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) V}
    (hℓ : ℓ.Lawful) (v₀ : V)
    (hind_op : ∀ a : TC.Addr P.L, a = .ref ∨ a = .slotIn t →
      let rL := uvRefDataLens k
      let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
      let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
        TC.Lens.Lawful.empty hrL.fst
      (ℛ_s.lens a).Indep ℓ) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    BlockIndep ℓ v₀ (supA_liftSupRE (m := m) (X := X) P (transJRef P rL hrL des θ_val t r)) := by
  intro rL hrL
  let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
    (TC.Lens.empty (α := X) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
    TC.Lens.Lawful.empty hrL.fst
  rw [supA_liftSupRE_transJRef]
  rw [Ji_eq_pauli_sum ℛ_s des P.pattern θ_val t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
  refine blockIndep_smul _ (blockIndep_sum _ fun _ _ => blockIndep_mul hℓ ?_ ?_)
  · exact blockIndep_op_of_indep hℓ (ℛ_s.lawful .ref) (hind_op .ref (Or.inl rfl)) v₀ _
  · exact blockIndep_op_of_indep hℓ (ℛ_s.lawful (.slotIn t)) (hind_op _ (Or.inr rfl)) v₀ _

open Classical in
theorem supA_transJRef_blockIndep {m : ℕ}
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (_S : TC.Sectors k D)
    (des : Design (TC.Dat k)) (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    {V : Type} [Fintype V] [DecidableEq V]
    {ℓ : TC.Lens (LC.OmegaOut P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)) V}
    (hℓ : ℓ.Lawful) (v₀ : V)
    (hind_op : ∀ a : TC.Addr P.L, a = .ref ∨ a = .slotIn t →
      let rL := uvRefDataLens k
      let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
      let ℛ_s := TC.Regs.cfg (L := P.L) (Lab := LC.Lab2 k ⊕ LC.Lab2 k)
        (TC.Lens.empty (α := (Fin 2 × Fin D) × P.Junk) (V := TC.Dat k)) (rL.fst (β := SupRem k m))
        TC.Lens.Lawful.empty hrL.fst
      (ℛ_s.lens a).Indep ℓ) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    BlockIndep ℓ v₀ (supA_liftSupRE (m := m) P (transJRef P rL hrL des θ_val t r)) := by
  exact blockIndep_liftSupRE_transJRef_aux P des θ_val t r hℓ v₀ hind_op

/-- No disjointness from earlier inputs is needed once the common record is fixed. -/
theorem transJRef_commute_op1_uva
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des)
    (a : TC.Addr P.L) (A : CMatrix (TC.Dat k))
    (hne_t : a ≠ .slotIn t) (hne_ref : a ≠ .ref) :
    let rL := uvRefDataLens k
    let hrL : rL.Lawful := TC.Lens.Lawful.whole.fst.snd
    Commute (transJRef P rL hrL des θ_val t r) ((uvRefEnvRegs P.L k).op1 a A) := by
  intro rL hrL
  let ℛ := uvRefEnvRegs P.L k
  change Commute (Ji ℛ des P.pattern θ_val t r .ref) (ℛ.op1 a A)
  rw [Ji_eq_pauli_sum ℛ des P.pattern θ_val t r (by simp : (TC.Addr.ref : TC.Addr P.L) ≠ .slotIn t)]
  exact Commute.smul_left (Commute.sum_left _ _ _ fun _ _ =>
    (ℛ.op1_commute hne_ref.symm _ A).mul_left (ℛ.op1_commute hne_t.symm _ A)) _

end
end Indefinite.LApp.Sampled.LAppDerivUVAAux
