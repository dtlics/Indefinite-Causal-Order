import Indefinite.V2HaarReserveBase

/-! # Linear maps on the reachable summand -/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve
open Indefinite.LApp.LAppDerivUVAAux

noncomputable section
variable {k D m : ℕ}

theorem pad_norm {X Y : Type} [Fintype X] [Fintype Y] (e : Bool × X ≃ Y) (v : X → ℂ) :
    ∑ y, ‖pad e v y‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp

theorem pad_mul_of_support {X X' Y Y' : Type} [Fintype Y] [Fintype Y']
    (e : Bool × X ≃ X') (f : Bool × Y ≃ Y')
    (M : Matrix X' Y' ℂ) (N : Matrix X Y ℂ) (v : Y → ℂ)
    (h : ∀ b x y, v y ≠ 0 → M (e (b,x)) (f (false,y)) = if b = false then N x y else 0) :
    M *ᵥ pad f v = pad e (N *ᵥ v) := by
  funext z
  obtain ⟨⟨b,x⟩,rfl⟩ := e.surjective z
  rw [pad_apply, Matrix.mulVec, dotProduct, ← f.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [pad_apply, Bool.true_eq_false, if_false, if_true, mul_zero, Finset.sum_const_zero, zero_add]
  cases b
  · simp only [if_true, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hv : v y = 0
    · simp [hv]
    · simp [h false x y hv]
  · simp only [Bool.true_eq_false, if_false]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hv : v y = 0
    · simp [hv]
    · simp [h true x y hv]

theorem pad_mul {X X' Y Y' : Type} [Fintype Y] [Fintype Y']
    (e : Bool × X ≃ X') (f : Bool × Y ≃ Y')
    (M : Matrix X' Y' ℂ) (N : Matrix X Y ℂ) (v : Y → ℂ)
    (h : ∀ b x y, M (e (b,x)) (f (false,y)) = if b = false then N x y else 0) :
    M *ᵥ pad f v = pad e (N *ᵥ v) :=
  pad_mul_of_support e f M N v fun b x y _ => h b x y

theorem env_eq (P : Proto D) (k m : ℕ) (j : Fin P.L)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (b : Bool) (x y : Run P k m) :
    envRegOp (X := Fin (adim D k m) × P.Mem) (R := LC.Ref k) j M
        (eRun P k m (b,x)) (eRun P k m (false,y)) =
      if b = false then envRegOp (X := Fin D × P.Mem) (R := LC.Ref k × SupRem k m) j M x y else 0 := by
  rcases x with ⟨⟨d,u⟩,⟨r,s⟩,e⟩
  rcases y with ⟨⟨d',u'⟩,⟨r',s'⟩,e'⟩
  cases b <;> simp [envRegOp, eRun, and_assoc, and_comm, and_left_comm]

theorem env_out_eq (P : Proto D) (k m : ℕ) (j : Fin P.L)
    (M : CMatrix (Option (LC.Lab2 k ⊕ LC.Lab2 k))) (b : Bool) (x y : Done P k m) :
    envRegOp (X := IOReg D × (P.Junk × Extra k m)) (R := LC.Ref k) j M
        (eDone P k m (b,x)) (eDone P k m (false,y)) =
      if b = false then envRegOp (X := IOReg D × P.Junk) (R := LC.Ref k × SupRem k m) j M x y else 0 := by
  rcases x with ⟨⟨d,u⟩,⟨r,s⟩,e⟩
  rcases y with ⟨⟨d',u'⟩,⟨r',s'⟩,e'⟩
  cases b <;> simp [envRegOp, eDone, and_assoc, and_comm, and_left_comm]

end
end Indefinite.LApp.Sampled.Reserve
