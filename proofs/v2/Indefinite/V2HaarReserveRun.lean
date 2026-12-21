import Indefinite.V2HaarReserveProtocol
import Indefinite.V2HaarReserveSlot
import Indefinite.V2HaarReserveBoxes
import Indefinite.V2HaarReservePad

/-! # Pathwise simulation of a sampled reserve run

Both the supply and the classical sample record are retained by the embedding.
The original counter invariant excludes every overflow transition at A.
-/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve
open Indefinite.LApp.LAppDerivUVAAux

noncomputable section
variable {k D m : ℕ}

variable (P : Proto D) (S : TC.Sectors k D) (des : Design (TC.Dat k))
    (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ)

set_option maxHeartbeats 1200000 in
theorem slot_eq (j : Fin P.L) (b : Bool) (x y : Run P k m)
    (hy : P.pattern j = false → (y.2.1.2.1 : ℕ) < m) :
    LC.slotOp (aug P k m) (LC.Ref k) (ABox (A S p h₀ θ m)) (BBox (LC.boxB2 S θ) m) j
        (eRun P k m (b,x)) (eRun P k m (false,y)) =
      if b = false then supA_slots P S p h₀ θ m j x y else 0 := by
  have hpat : (aug P k m).pattern j = P.pattern j := rfl
  cases hj : P.pattern j
  · have hy' := hy hj
    rw [A_apply P S p h₀ θ m j hj x y hy']
    simp only [LC.slotOp_apply, eRun, Equiv.coe_fn_mk, TC.Protocol.slotKraus, hpat, hj]
    cases he : x.2.2 j with
    | none => simp
    | some l =>
      cases l <;> cases b <;> simp [TC.Protocol.boxKraus, ABox_apply _ _ _ _ _ _ hy']
      rfl
  · rw [supA_slot_eq_B P S p h₀ θ m j hj]
    simp only [LC.slotOp_apply, eRun, Equiv.coe_fn_mk, TC.Protocol.slotKraus, hpat, hj]
    cases he : x.2.2 j with
    | none => simp
    | some l =>
      cases l with
      | inl l => simp [TC.Protocol.boxKraus]
      | inr l =>
        have hprod : x.2.1 = y.2.1 ↔ x.2.1.1 = y.2.1.1 ∧ x.2.1.2 = y.2.1.2 :=
          ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩
        cases b <;> by_cases hs : x.2.1.2 = y.2.1.2 <;>
          simp [TC.Protocol.boxKraus, BBox_apply, hprod, hs]
        rfl

set_option maxHeartbeats 1600000 in
theorem hist_eq (hm : P.countA ≤ m) (ψ : IOReg D × (LC.Ref k × SupRem k m) → ℂ)
    (hψ : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0) (r : SampleSeq P.L des) (t : ℕ) :
    recHistory (aug P k m) des (ABox (A S p h₀ θ m)) (BBox (LC.boxB2 S θ) m)
        (pad (eIn D k m) ψ) r t = pad (eRun P k m) (supA_recHist P S des p h₀ θ m ψ r t) := by
  induction t with
  | zero => exact init_eq P k m ψ
  | succ t ih =>
    by_cases ht : t < P.L
    · let j : Fin P.L := ⟨t,ht⟩
      let v := supA_recHist P S des p h₀ θ m ψ r t
      have hslot : LC.slotOp (aug P k m) (LC.Ref k) (ABox (A S p h₀ θ m))
          (BBox (LC.boxB2 S θ) m) j *ᵥ pad (eRun P k m) v =
          pad (eRun P k m) (supA_slots P S p h₀ θ m j *ᵥ v) := by
        refine pad_mul_of_support _ _ _ _ _ ?_
        intro b x y hv
        refine slot_eq P S p h₀ θ m j b x y fun hj => ?_
        have hsup := supA_recHist_inv P S des p h₀ θ m ψ hψ r t y hv
        exact lt_of_le_of_lt hsup.1 ((countSideBefore_lt_countSide P false ht hj).trans_le hm)
      have henv := pad_mul (eRun P k m) (eRun P k m) _ _ (supA_slots P S p h₀ θ m j *ᵥ v)
        (env_eq P k m j (regKraus des (r j)))
      have hmid := pad_mul (eRun P k m) (eRun P k m) _ _
        (envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j (regKraus des (r j)) *ᵥ
          (supA_slots P S p h₀ θ m j *ᵥ v)) (mid_eq P k m j)
      unfold recHistory devHistory supA_recHist at ih ⊢
      rw [LC.historyWith_succ (aug P k m) _ _ ht, LC.historyWith_succ P _ _ ht, ih]
      simp only [devSlot, sampleDevice, ← Matrix.mulVec_mulVec]
      let M := LC.midOp (aug P k m) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j
      let E := envRegOp (X := Fin (adim D k m) × P.Mem) (R := LC.Ref k) j (regKraus des (r j))
      exact (congrArg (fun z => M *ᵥ (E *ᵥ z)) hslot).trans
        ((congrArg (fun z => M *ᵥ z) henv).trans hmid)
    · unfold recHistory devHistory supA_recHist at ih ⊢
      rw [LC.historyWith_succ_of_le (aug P k m) _ _ (not_lt.mp ht), LC.historyWith_succ_of_le P _ _ (not_lt.mp ht)]
      exact ih

theorem final_eq (hm : P.countA ≤ m) (ψ : IOReg D × (LC.Ref k × SupRem k m) → ℂ)
    (hψ : ∀ x, x.2.2.1 = ⟨0, Nat.succ_pos m⟩ ∨ ψ x = 0) (r : SampleSeq P.L des) :
    recFinal (aug P k m) des (ABox (A S p h₀ θ m)) (BBox (LC.boxB2 S θ) m)
        (pad (eIn D k m) ψ) r =
      pad (eDone P k m) (LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
        supA_recHist P S des p h₀ θ m ψ r P.L) := by
  change LC.postOp (aug P k m) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) *ᵥ
    recHistory (aug P k m) des (ABox (A S p h₀ θ m)) (BBox (LC.boxB2 S θ) m)
      (pad (eIn D k m) ψ) r P.L = _
  rw [hist_eq P S des p h₀ θ m hm ψ hψ]
  exact pad_mul _ _ _ _ _ (post_eq P k m)

end
end Indefinite.LApp.Sampled.Reserve
