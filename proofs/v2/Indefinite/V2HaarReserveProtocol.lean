import Indefinite.V2HaarReserveBase

/-! # Adjoining a reserve to every system wire of a protocol

This reindexing moves the untouched reserve into the system register and hence
lets an ordinary isometric channel control it. The protocol retains the same
schedule, and the extra wire is discarded with the original junk at decoding.
-/

set_option autoImplicit false
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ENNReal
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled.Reserve

noncomputable section

private def dataEquiv {D : ℕ} (P : Proto D) (k m : ℕ) :
    Fin (adim D k m) × P.Mem ≃ (Fin D × P.Mem) × Extra k m where
  toFun := fun ⟨i,u⟩ => (((de D k m i).1,u),(de D k m i).2)
  invFun := fun ⟨⟨d,u⟩,s⟩ => ((de D k m).symm (d,s),u)
  left_inv := by rintro ⟨i,u⟩; simp
  right_inv := by rintro ⟨⟨d,u⟩,s⟩; simp

private def rewire {X Y X' Y' E : Type} [DecidableEq E]
    (e : X' ≃ X × E) (f : Y' ≃ Y × E) (M : Matrix X Y ℂ) : Matrix X' Y' ℂ :=
  (M ⊗ₖ (1 : CMatrix E)).submatrix e f

private theorem rewire_iso {X Y X' Y' E : Type}
    [Fintype X] [Fintype X'] [Fintype E] [DecidableEq Y] [DecidableEq Y'] [DecidableEq E]
    (e : X' ≃ X × E) (f : Y' ≃ Y × E) (M : Matrix X Y ℂ) (h : Mᴴ * M = 1) :
    (rewire e f M)ᴴ * rewire e f M = 1 := by
  rw [rewire, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    h, Matrix.mul_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

variable {D : ℕ}

/-- The auxiliary protocol with a reversible change of indexing on each system wire. -/
def aug (P : Proto D) (k m : ℕ) : TC.Protocol (adim D k m) (IOReg D × Extra k m) (IOReg D) where
  L := P.L
  pattern := P.pattern
  Mem := P.Mem
  Junk := P.Junk × Extra k m
  pre := rewire (dataEquiv P k m) (Equiv.refl _) P.pre
  pre_iso := rewire_iso _ _ _ P.pre_iso
  mid := fun j => rewire (dataEquiv P k m) (dataEquiv P k m) (P.mid j)
  mid_unitary := fun j => by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose]
    exact rewire_iso _ _ _ (by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (P.mid_unitary j))
  post := rewire (Equiv.prodAssoc _ _ _).symm (dataEquiv P k m) P.post
  post_iso := rewire_iso _ _ _ P.post_iso

theorem init_eq (P : Proto D) (k m : ℕ) (ψ : IOReg D × (LC.Ref k × SupRem k m) → ℂ) :
    LC.initVec (aug P k m) (LC.Lab2 k) (LC.Lab2 k) (pad (eIn D k m) ψ) =
      pad (eRun P k m) (LC.initVec P (LC.Lab2 k) (LC.Lab2 k) ψ) := by
  funext w
  obtain ⟨⟨b,⟨d,u⟩,⟨r,s⟩,e⟩,rfl⟩ := (eRun P k m).surjective w
  rw [pad_apply]
  have hs : ∀ i : IOReg D, (∑ z : Extra k m, (P.pre (d,u) i * (1 : CMatrix (Extra k m)) (b,s) z) *
      pad (eIn D k m) ψ ((i,z),r)) = if b = false then P.pre (d,u) i * ψ (i,r,s) else 0 := by
    intro i
    rw [Fintype.sum_eq_single (b,s)]
    · have hp : pad (eIn D k m) ψ ((i,b,s),r) = if b = false then ψ (i,r,s) else 0 :=
        pad_apply (eIn D k m) ψ b (i,r,s)
      simp [hp, mul_ite]
    · intro z hz
      simp [Ne.symm hz]
  simp only [LC.initVec, aug, rewire, dataEquiv, eRun, Equiv.coe_fn_mk,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Equiv.refl_apply, Equiv.apply_symm_apply]
  by_cases he : e = TC.Env.blank
  · rw [if_pos he, if_pos he, Fintype.sum_prod_type]
    simp_rw [hs]
    cases b <;> simp
  · simp [he]

theorem mid_eq (P : Proto D) (k m : ℕ) (j : Fin P.L) (b : Bool) (x y : Run P k m) :
    LC.midOp (aug P k m) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) j (eRun P k m (b,x))
      (eRun P k m (false,y)) =
    if b = false then LC.midOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) j x y else 0 := by
  rcases x with ⟨⟨d,u⟩,⟨r,s⟩,e⟩
  rcases y with ⟨⟨d',u'⟩,⟨r',s'⟩,e'⟩
  cases b <;> by_cases hs : s = s' <;>
    simp [LC.midOp, aug, rewire, dataEquiv, eRun, Matrix.kroneckerMap_apply, Matrix.one_apply, hs]
  change P.mid j (d,u) (d',u') *
      (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) (r,e) (r',e') = _
  simp [Matrix.one_apply]

theorem post_eq (P : Proto D) (k m : ℕ) (b : Bool) (x : Done P k m) (y : Run P k m) :
    LC.postOp (aug P k m) (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) (eDone P k m (b,x))
      (eRun P k m (false,y)) =
    if b = false then LC.postOp P (LC.Ref k × SupRem k m) (LC.Lab2 k) (LC.Lab2 k) x y else 0 := by
  rcases x with ⟨⟨o,u⟩,⟨r,s⟩,e⟩
  rcases y with ⟨⟨d',u'⟩,⟨r',s'⟩,e'⟩
  cases b <;> by_cases hs : s = s' <;>
    simp [LC.postOp, aug, rewire, dataEquiv, eDone, eRun, Matrix.kroneckerMap_apply, Matrix.one_apply, hs]
  change P.post (o,u) (d',u') *
      (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) (r,e) (r',e') = _
  simp [Matrix.one_apply]

end
end Indefinite.LApp.Sampled.Reserve
