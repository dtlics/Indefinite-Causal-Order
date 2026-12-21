import Indefinite.V2HaarCompressBase

/-!
The two measurement directions at a slot can be drawn before the coin is
read. For a tail, summing out the unused pair contributes exactly one.
This applies to an arbitrary function of the complete record.
-/

set_option autoImplicit false

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L : ℕ} (des : Design (TC.Dat k))

private def agrees : SampleRec des → Bool → Fin des.K → Prop
  | none, _, _ => True
  | some (u, v), side, z => z = if side then v else u

private theorem pickRec_eq_iff (r : SampleSeq L des) (b : Fin L → Bool)
    (j : Fin L × Bool → Fin des.K) :
    pickRec des b j = r ↔
      b = mask des r ∧ ∀ i : Fin L × Bool, agrees des (r i.1) i.2 (j i) := by
  constructor
  · rintro rfl
    constructor
    · funext t
      cases hb : b t <;> simp [mask, pickRec, hb]
    · rintro ⟨t, side⟩
      cases hb : b t <;> cases side <;> simp [pickRec, hb, agrees]
  · rintro ⟨rfl, h⟩
    funext t
    have hu := h (t, false)
    have hv := h (t, true)
    cases hr : r t with
    | none => simp [pickRec, mask, hr]
    | some p =>
      rcases p with ⟨u, v⟩
      simp [hr, agrees] at hu hv
      simp [pickRec, mask, hr, hu, hv]

private theorem recMass_eq_sum (r : SampleSeq L des) :
    recMass des r =
      ∑ j : Fin L × Bool → Fin des.K, ∑ b : Fin L → Bool,
        if pickRec des b j = r then (∏ i, des.w (j i)) else 0 := by
  classical
  let F : Fin L × Bool → Fin des.K → ℝ :=
    fun i z => if agrees des (r i.1) i.2 z then des.w z else 0
  calc
    recMass des r = ∏ i, ∑ z, F i z := by
      rw [recMass, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro t _
      rw [Fintype.prod_bool]
      cases hr : r t with
      | none => simp [F, hr, agrees, slotMass, des.sum_w]
      | some p =>
        rcases p with ⟨u, v⟩
        simp [F, hr, agrees, slotMass, mul_comm]
    _ = ∑ j : Fin L × Bool → Fin des.K, ∏ i, F i (j i) := Fintype.prod_sum F
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Fintype.sum_eq_single (mask des r)]
      · unfold F
        rw [Fintype.prod_ite_zero]
        simp [pickRec_eq_iff]
      · intro b hb
        exact if_neg (fun h => hb ((pickRec_eq_iff des r b j).mp h).1)

/-- Sum over finite measurement records by drawing both directions at each
slot independently, then summing over masks. The coin factors themselves
are included in the per-record test. -/
theorem sum_pickRec {E : Type*} [AddCommGroup E] [Module ℝ E] (f : SampleSeq L des → E) :
    (∑ r : SampleSeq L des, recMass des r • f r) =
      ∑ j : Fin L × Bool → Fin des.K, (∏ i, des.w (j i)) •
        (∑ b : Fin L → Bool, f (pickRec des b j)) := by
  classical
  simp only [recMass_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_smul]

end

end Indefinite.LApp.Haar
