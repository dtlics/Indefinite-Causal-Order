import Indefinite.LAppDerivUSupport

/-! # Embedding a run with a finite reserve in an ordinary protocol

Only the first summand of the enlarged data register is used on actual histories.
The second summand permits an isometric extension on unreachable inputs.
-/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve
open Indefinite.LApp.LAppDerivUVAAux

noncomputable section
variable {k D m : ℕ}

abbrev IOReg (D : ℕ) := Fin 2 × Fin D
abbrev Proto (D : ℕ) := TC.Protocol D (IOReg D) (IOReg D)
abbrev Extra (k m : ℕ) := Bool × SupRem k m
abbrev adim (D k m : ℕ) := Fintype.card (Fin D × Extra k m)
def de (D k m : ℕ) : Fin (adim D k m) ≃ Fin D × Extra k m :=
  (Fintype.equivFin _).symm

abbrev Run (P : Proto D) (k m : ℕ) :=
  LC.Omega P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)
abbrev Done (P : Proto D) (k m : ℕ) :=
  LC.OmegaOut P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k)
abbrev Run' (P : Proto D) (k m : ℕ) :=
  (Fin (adim D k m) × P.Mem) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)
abbrev Done' (P : Proto D) (k m : ℕ) :=
  (IOReg D × (P.Junk × Extra k m)) × LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)

def eRun (P : Proto D) (k m : ℕ) : Bool × Run P k m ≃ Run' P k m where
  toFun := fun ⟨b,(d,u),(r,s),e⟩ => (((de D k m).symm (d,b,s),u),r,e)
  invFun := fun ⟨(i,u),r,e⟩ => ((de D k m i).2.1,((de D k m i).1,u),(r,(de D k m i).2.2),e)
  left_inv := by rintro ⟨b,⟨d,u⟩,⟨r,s⟩,e⟩; simp
  right_inv := by rintro ⟨⟨i,u⟩,r,e⟩; simp

def eDone (P : Proto D) (k m : ℕ) : Bool × Done P k m ≃ Done' P k m where
  toFun := fun ⟨b,(o,u),(r,s),e⟩ => ((o,u,b,s),r,e)
  invFun := fun ⟨(o,u,b,s),r,e⟩ => (b,(o,u),(r,s),e)
  left_inv := by intro; rfl
  right_inv := by intro; rfl

def eIn (D k m : ℕ) : Bool × (IOReg D × (LC.Ref k × SupRem k m)) ≃
    (IOReg D × Extra k m) × LC.Ref k where
  toFun := fun ⟨b,i,r,s⟩ => ((i,b,s),r)
  invFun := fun ⟨(i,b,s),r⟩ => (b,i,r,s)
  left_inv := by intro; rfl
  right_inv := by intro; rfl

def pad {X Y : Type} (e : Bool × X ≃ Y) (v : X → ℂ) : Y → ℂ :=
  fun y => if (e.symm y).1 = false then v (e.symm y).2 else 0

@[simp] theorem pad_apply {X Y : Type} (e : Bool × X ≃ Y) (v : X → ℂ) (b : Bool) (x : X) :
    pad e v (e (b,x)) = if b = false then v x else 0 := by simp [pad]

end
end Indefinite.LApp.Sampled.Reserve
