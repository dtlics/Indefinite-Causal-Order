import Indefinite.V2HaarReserveBase

/-! # Completing the restricted supply channel isometrically

Unreachable input columns are sent into the unused summand with two orthogonal
labels, one for each input flag. They are never invoked in a supported run.
-/
set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve
open Indefinite.LApp.LAppDerivUVAAux

noncomputable section
variable {k D m : ℕ}

section Complete
variable {X L : Type} [Fintype X] [Fintype L] [DecidableEq X] [DecidableEq L]

def complete (M : Matrix (X × L) X ℂ) (ok : X → Prop) [DecidablePred ok] (mark : Bool → L) :
    Matrix ((Bool × X) × L) (Bool × X) ℂ :=
  Matrix.of fun z i =>
    if i.1 = false ∧ ok i.2 then
      if z.1.1 = false then M (z.1.2,z.2) i.2 else 0
    else if z = ((true,i.2),mark i.1) then 1 else 0

theorem complete_iso (M : Matrix (X × L) X ℂ) (ok : X → Prop) [DecidablePred ok]
    (mark : Bool → L) (hmark : Function.Injective mark)
    (hM : ∀ x y, ok x → ok y → (Mᴴ * M) x y = if x = y then 1 else 0) :
    (complete M ok mark)ᴴ * complete M ok mark = 1 := by
  ext ⟨b,x⟩ ⟨c,y⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hx : b = false ∧ ok x
  · by_cases hy : c = false ∧ ok y
    · obtain ⟨rfl,hx⟩ := hx
      obtain ⟨rfl,hy⟩ := hy
      simpa [complete, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, hx, hy]
        using hM x y hx hy
    · have hne : (b,x) ≠ (c,y) := by rintro h; cases h; contradiction
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z = ((true,y),mark c)
      · subst z; simp [complete,hx]
      · simp [complete,hy,hz]
  · by_cases hy : c = false ∧ ok y
    · have hne : (b,x) ≠ (c,y) := by rintro h; cases h; contradiction
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z = ((true,x),mark b)
      · subst z; simp [complete,hy]
      · simp [complete,hx,hz]
    · rw [Finset.sum_eq_single ((true,x),mark b)]
      · simp [complete,hx,hy,hmark.eq_iff]
        simp [and_comm]
      · intro z _ hz; simp [complete,hx,hz]
      · simp

omit [Fintype X] [DecidableEq L] in
theorem iso_reindex {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Z]
    (e : L ≃ Y) (f : X ≃ Z) (M : Matrix L X ℂ) (h : Mᴴ * M = 1) :
    (M.reindex e f)ᴴ * M.reindex e f = 1 := by
  rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]

end Complete

def flagEquiv (D k m : ℕ) : Bool × (Fin D × SupRem k m) ≃ Fin (adim D k m) where
  toFun := fun ⟨b,d,s⟩ => (de D k m).symm (d,b,s)
  invFun := fun j => ((de D k m j).2.1,(de D k m j).1,(de D k m j).2.2)
  left_inv := by rintro ⟨b,d,s⟩; simp
  right_inv := by intro i; simp

def flagMark (k : ℕ) (b : Bool) : LC.Lab2 k := if b then .unused else .bot

def ABox (M : Matrix ((Fin D × SupRem k m) × LC.Lab2 k) (Fin D × SupRem k m) ℂ) :
    Matrix (Fin (adim D k m) × LC.Lab2 k) (Fin (adim D k m)) ℂ :=
  (complete M (fun u => (u.2.1 : ℕ) < m) (flagMark k)).reindex
    (Equiv.prodCongr (flagEquiv D k m) (Equiv.refl _)) (flagEquiv D k m)

theorem ABox_iso (M : Matrix ((Fin D × SupRem k m) × LC.Lab2 k) (Fin D × SupRem k m) ℂ)
    (hM : ∀ x y : Fin D × SupRem k m, (x.2.1 : ℕ) < m → (y.2.1 : ℕ) < m →
      (Mᴴ * M) x y = if x = y then 1 else 0) :
    (ABox M)ᴴ * ABox M = 1 := by
  apply iso_reindex
  exact complete_iso M _ _ (by intro a b; cases a <;> cases b <;> simp [flagMark]) hM

theorem ABox_apply (M : Matrix ((Fin D × SupRem k m) × LC.Lab2 k) (Fin D × SupRem k m) ℂ)
    (b : Bool) (d' d : Fin D) (s' s : SupRem k m) (hs : (s.1 : ℕ) < m) (l : LC.Lab2 k) :
    ABox M ((de D k m).symm (d',b,s'),l) ((de D k m).symm (d,false,s)) =
      if b = false then M ((d',s'),l) (d,s) else 0 := by
  simp [ABox, Matrix.reindex_apply, complete, flagEquiv, hs]

def BBox (M : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (m : ℕ) :
    Matrix (Fin (adim D k m) × LC.Lab2 k) (Fin (adim D k m)) ℂ :=
  ((M ⊗ₖ (1 : CMatrix (Extra k m))).reindex
    ((Equiv.prodAssoc (Fin D) (LC.Lab2 k) (Extra k m)).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans
        (((Equiv.prodAssoc _ _ _).symm).trans
          (Equiv.prodCongr (de D k m).symm (Equiv.refl _))))) (de D k m).symm)

theorem BBox_iso (M : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (m : ℕ)
    (hM : Mᴴ * M = 1) : (BBox M m)ᴴ * BBox M m = 1 := by
  apply iso_reindex
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    hM, one_mul, Matrix.one_kronecker_one]

theorem BBox_apply (M : Matrix (Fin D × LC.Lab2 k) (Fin D) ℂ) (m : ℕ) (b : Bool)
    (d' d : Fin D) (s' s : SupRem k m) (l : LC.Lab2 k) :
    BBox M m ((de D k m).symm (d',b,s'),l) ((de D k m).symm (d,false,s)) =
      if b = false ∧ s' = s then M (d',l) d else 0 := by
  simp [BBox, Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]

end
end Indefinite.LApp.Sampled.Reserve
