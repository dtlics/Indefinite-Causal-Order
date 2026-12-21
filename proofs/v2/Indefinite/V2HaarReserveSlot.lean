import Indefinite.V2HaarReserveBase

/-! # The valid input columns of a single A call with a finite reserve

The supply interaction on legal inputs factors through the current data, the reserve
and one fresh output label. We obtain its column Gram matrix by using a single call
with trivial protocol memory. No claim is needed about the original overflow rule.
-/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve
open Indefinite.LApp.LAppDerivUVAAux

noncomputable section
variable {k D m : ℕ}

/-- A slot on the data and reserve, with invalid input columns temporarily set to zero. -/
def A (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ) :
    Matrix ((Fin D × SupRem k m) × LC.Lab2 k) (Fin D × SupRem k m) ℂ :=
  Matrix.of fun y x =>
    if hx : (x.2.1 : ℕ) < m then
      if y.1.2 = x.2 then
        supBranchNonCons S p false h₀ θ y.2 y.1.1 x.1
      else if y.1.2 =
          ⟨⟨x.2.1.1 + 1, by omega⟩,
           (by omega : 2 * m - (x.2.1 : ℕ) - 1 = 2 * m - (x.2.1.1 + 1)) ▸
             (splitFirstEquiv k (2 * m - x.2.1) (by omega) x.2.2).2⟩ then
        let uw := (splitFirstEquiv k (2 * m - x.2.1) (by omega) x.2.2).1
        match y.2 with
        | .ord f u v =>
            if u = uw.1 then supBranchCons S false h₀ θ f v uw.2 y.1.1 x.1 else 0
        | _ => 0
      else 0
    else 0

set_option maxHeartbeats 1000000 in
private theorem A_apply_aux {In Out : Type} [Fintype In] [DecidableEq In] [Fintype Out]
    [DecidableEq Out] (P : TC.Protocol D In Out) (S : TC.Sectors k D) (p : ℝ)
    (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ) (j : Fin P.L) (hj : P.pattern j = false)
    (x y : LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k))
    (hy : (y.2.1.2.1 : ℕ) < m) :
    supSlotMatrix P S p false h₀ θ m j x y =
      if x.1.2 = y.1.2 ∧ x.2.1.1 = y.2.1.1 ∧ Function.update x.2.2 j none = y.2.2 then
        (x.2.2 j).elim 0 (fun l => Sum.elim
          (fun a => A S p h₀ θ m ((x.1.1, x.2.1.2),a) (y.1.1,y.2.1.2)) (fun _ => 0) l)
      else 0 := by
  have hiff : (y.2.2 j = none ∧ Function.update x.2.2 j none = Function.update y.2.2 j none) ↔
      Function.update x.2.2 j none = y.2.2 := by
    constructor
    · intro h
      exact h.2.trans (Function.update_eq_self_iff.mpr h.1.symm)
    · intro h
      have he : y.2.2 j = none := by rw [← h, Function.update_self]
      exact ⟨he, h.trans (Function.update_eq_self_iff.mpr he.symm).symm⟩
  rw [supSlotMatrix, Matrix.of_apply]
  simp only [hiff, hj, ne_eq, not_true_eq_false, if_false, dif_pos hy]
  by_cases h : x.1.2 = y.1.2 ∧ x.2.1.1 = y.2.1.1 ∧ Function.update x.2.2 j none = y.2.2
  · simp only [if_pos h]
    cases x.2.2 j with
    | none => simp
    | some l =>
      cases l with
      | inl a => cases a <;> simp [A, hy]
      | inr b => cases b <;> simp
  · simp only [if_neg h]

/-- Entrywise factorization of the active A slot. -/
theorem A_apply (P : Proto D) (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2)
    (θ : LC.Theta2 k) (m : ℕ) (j : Fin P.L) (hj : P.pattern j = false)
    (x y : Run P k m) (hy : (y.2.1.2.1 : ℕ) < m) :
    supA_slots P S p h₀ θ m j x y =
      if x.1.2 = y.1.2 ∧ x.2.1.1 = y.2.1.1 ∧ Function.update x.2.2 j none = y.2.2 then
        (x.2.2 j).elim 0 (fun l => Sum.elim
          (fun a => A S p h₀ θ m ((x.1.1, x.2.1.2),a) (y.1.1,y.2.1.2)) (fun _ => 0) l)
      else 0 :=
  A_apply_aux P S p h₀ θ m j hj x y hy

private abbrev singleCall (D : ℕ) : TC.Protocol D (Fin D × Unit) (Fin D) where
  L := 1
  pattern := fun _ => false
  Mem := Unit
  Junk := Unit
  pre := 1
  pre_iso := by simp
  mid := fun _ => 1
  mid_unitary := fun _ => Matrix.mem_unitaryGroup_iff.mpr (by simp)
  post := 1
  post_iso := by simp

private abbrev SingleState (D k m : ℕ) :=
  LC.Omega (singleCall D) (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)

private def qIn (x : Fin D × SupRem k m) : SingleState D k m :=
  ((x.1, ()), ((0, fun _ => 0, 0), x.2), fun _ => none)

private def qOut (z : (Fin D × SupRem k m) × LC.Lab2 k) : SingleState D k m :=
  ((z.1.1, ()), ((0, fun _ => 0, 0), z.1.2), fun _ => some (.inl z.2))

private theorem qIn_inj : Function.Injective (qIn (D := D) (k := k) (m := m)) := by
  intro x y h
  exact congrArg (fun ω : SingleState D k m => (ω.1.1, ω.2.1.2)) h

private theorem qOut_inj : Function.Injective (qOut (D := D) (k := k) (m := m)) := by
  intro x y h
  refine Prod.ext (congrArg (fun ω : SingleState D k m => (ω.1.1, ω.2.1.2)) h) ?_
  exact Sum.inl.inj (Option.some.inj (congrArg (fun ω : SingleState D k m => ω.2.2 (0 : Fin 1)) h))

private theorem slot_at_qOut (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2)
    (θ : LC.Theta2 k) (m : ℕ) (x : Fin D × SupRem k m) (hx : (x.2.1 : ℕ) < m)
    (z : (Fin D × SupRem k m) × LC.Lab2 k) :
    supSlotMatrix (singleCall D) S p false h₀ θ m (0 : Fin 1) (qOut z) (qIn x) =
      A S p h₀ θ m z x := by
  rw [A_apply_aux (singleCall D) S p h₀ θ m (0 : Fin 1) rfl (qOut z) (qIn x) hx]
  have henv : Function.update (qOut z).2.2 (0 : Fin 1) none = (qIn x).2.2 := by
    funext j
    rw [Subsingleton.elim j (0 : Fin 1), Function.update_self]
    rfl
  rw [if_pos (show (qOut z).1.2 = (qIn x).1.2 ∧ (qOut z).2.1.1 = (qIn x).2.1.1 ∧
    Function.update (qOut z).2.2 (0 : Fin 1) none = (qIn x).2.2 from ⟨rfl, rfl, henv⟩)]
  rfl

private theorem slot_off_qOut (S : TC.Sectors k D) (p : ℝ) (h₀ : Fin 2)
    (θ : LC.Theta2 k) (m : ℕ) (x : Fin D × SupRem k m) (hx : (x.2.1 : ℕ) < m)
    (ω : SingleState D k m) (hω : ω ∉ Set.range qOut) :
    supSlotMatrix (singleCall D) S p false h₀ θ m (0 : Fin 1) ω (qIn x) = 0 := by
  rw [A_apply_aux (singleCall D) S p h₀ θ m (0 : Fin 1) rfl ω (qIn x) hx]
  split
  · rename_i h
    cases he : ω.2.2 (0 : Fin 1) with
    | none => rfl
    | some l =>
      cases l with
      | inr b => rfl
      | inl a =>
        exfalso
        refine hω ⟨((ω.1.1,ω.2.1.2),a), Prod.ext (Prod.ext rfl h.1.symm)
          (Prod.ext (Prod.ext h.2.1.symm rfl) ?_)⟩
        funext j
        rw [Subsingleton.elim j (0 : Fin 1)]
        exact he.symm
  · rfl

/-- The A call has orthonormal columns on all sectors where a pair is available. -/
theorem A_gram (S : TC.Sectors k D) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : Fin 2) (θ : LC.Theta2 k) (m : ℕ) (x y : Fin D × SupRem k m)
    (hx : (x.2.1 : ℕ) < m) (hy : (y.2.1 : ℕ) < m) :
    ((A S p h₀ θ m)ᴴ * A S p h₀ θ m) x y = if x = y then 1 else 0 := by
  let Q := supSlotMatrix (singleCall D) S p false h₀ θ m (0 : Fin 1)
  calc
    _ = (Qᴴ * Q) (qIn x) (qIn y) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply]
      refine Fintype.sum_of_injective qOut qOut_inj _ _ ?_ ?_
      · intro ω hω
        exact mul_eq_zero_of_right _ (slot_off_qOut S p h₀ θ m y hy ω hω)
      · intro z
        dsimp only [Q]
        rw [slot_at_qOut S p h₀ θ m x hx, slot_at_qOut S p h₀ θ m y hy]
    _ = LC.blankProj (singleCall D) (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)
          (0 : Fin 1) (qIn x) (qIn y) :=
      supSlotMatrix_iso_of_lt (singleCall D) S hp false h₀ θ m (0 : Fin 1)
        (qIn x) (qIn y) (fun _ => hx) (fun _ => hy)
    _ = _ := by
      by_cases h : x = y
      · subst y
        simp [LC.blankProj, qIn]
      · have h' : qIn x ≠ qIn y := fun he => h (qIn_inj he)
        simp [LC.blankProj, h, h']

end
end Indefinite.LApp.Sampled.Reserve
