import Indefinite.V2HaarFullXor

/-!
One Bell-pair experiment for both orders. The individual basis inputs use a
fixed zero in the unused reference-control position. The two block identities
below identify the actual joint experiment with those same branches, including
the XOR and the correction conditioned on the reference control.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar.Full
noncomputable section

open LC

private theorem kron_one_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (M : CMatrix α) (v : α × β → ℂ) (a : α) (b : β) :
    ((M ⊗ₖ (1 : CMatrix β)) *ᵥ v) (a, b) = (M *ᵥ fun x => v (x, b)) a := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

private theorem one_kron_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (M : CMatrix β) (v : α × β → ℂ) (a : α) (b : β) :
    (((1 : CMatrix α) ⊗ₖ M) *ᵥ v) (a, b) = (M *ᵥ fun y => v (a, y)) b := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

private theorem unitary_select {ι : Type} [Fintype ι] [DecidableEq ι]
    (tag : ι → Bool) (U : Bool → CMatrix ι)
    (hu : ∀ b, U b ∈ Matrix.unitaryGroup ι ℂ)
    (hs : ∀ b i j, tag i ≠ tag j → U b i j = 0) :
    (Matrix.of fun i j => U (tag i) i j) ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h : tag i = tag j
  · have hU := hu (tag i)
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU
    have he := congrArg (fun A : CMatrix ι => A i j) hU
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, ← h] using he
  · have hij : i ≠ j := fun e => h (congrArg tag e)
    rw [Matrix.one_apply_ne hij, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases ht : tag i = tag t
    · rw [hs (tag j) j t (fun e => h (ht.trans e.symm)), star_zero, mul_zero]
    · rw [hs (tag i) i t ht, zero_mul]

variable {k D : ℕ}
  (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

theorem controlXor_apply (π : Bool) (v : OmegaOut2 P k → ℂ)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : Ref k) (κ : Env2 P.L k) :
    (controlXor P k π *ᵥ v) (((c, i), z), r, κ) =
      v ((((if π then 1 - c else c), i), z), r, κ) := by
  cases π
  · rw [controlXor_false, Matrix.one_mulVec]
    rfl
  · simp only [controlXor, if_true, kron_one_apply]
    fin_cases c <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem undo_eq (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) :
    (outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ =
      (((1 : CMatrix (Fin 2)) ⊗ₖ (wtCorrTarget S π θ)ᴴ) ⊗ₖ
        (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (RefEnv2 P.L k)) := by
  rw [outRefOp_conjTranspose]
  ext ω ω'
  simp only [corr, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, outRefOp_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h1 : ω.1.2 = ω'.1.2 <;> by_cases h2 : ω.2.1 = ω'.2.1 <;>
    by_cases h3 : ω.2.2 = ω'.2.2 <;> simp [h1, h2, h3]

theorem undo_apply (S : TC.Sectors k D) (π : Bool) (θ : Theta2 k) (v : OmegaOut2 P k → ℂ)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : Ref k) (κ : Env2 P.L k) :
    ((outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ *ᵥ v) (((c, i), z), r, κ) =
      ((wtCorrTarget S π θ)ᴴ *ᵥ fun j => v (((c, j), z), r, κ)) i := by
  simp only [undo_eq, kron_one_apply, one_kron_apply]

/-- A row in reference block c reads the matrix for order c. -/
def refOrder (ω : OmegaOut2 P k) : Bool := decide (ω.2.1.1 = 1)

/-- The joint XOR uses the reference bit c, including on erroneous returns. -/
def bellXor (k : ℕ) : CMatrix (OmegaOut2 P k) :=
  Matrix.of fun i j => controlXor P k (refOrder P i) i j

/-- Undo the rotation for order c on each reference block. -/
def bellUndo (S : TC.Sectors k D) (θ : Theta2 k) : CMatrix (OmegaOut2 P k) :=
  Matrix.of fun i j => (outRefOp P (Lab2 k) (Lab2 k) (corr S (refOrder P i) θ))ᴴ i j

private theorem refEnv_ne {i j : OmegaOut2 P k} (h : refOrder P i ≠ refOrder P j) :
    i.2 ≠ j.2 := by
  intro e
  apply h
  unfold refOrder
  rw [e]

theorem bellXor_unitary (k : ℕ) :
    bellXor P k ∈ Matrix.unitaryGroup (OmegaOut2 P k) ℂ := by
  refine unitary_select (refOrder P) (controlXor P k) ?_ ?_
  · intro π
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, controlXor_unitary]
  · intro π i j h
    cases π
    · exact Matrix.one_apply_ne (fun e => h (congrArg (refOrder P) e))
    · simp only [controlXor, if_true, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (refEnv_ne P h),
        mul_zero]

theorem bellUndo_unitary (S : TC.Sectors k D) (θ : Theta2 k) :
    bellUndo P S θ ∈ Matrix.unitaryGroup (OmegaOut2 P k) ℂ := by
  refine unitary_select (refOrder P)
    (fun π => (outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ) ?_ ?_
  · intro π
    change (outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ ∈ Matrix.unitaryGroup _ ℂ
    have h := corr_unitary S π θ
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_conjTranspose, outRefOp_conjTranspose, outRefOp_mul, h,
      LCErrorTestsAux.outRefOp_one]
  · intro π i j h
    change (outRefOp P (Lab2 k) (Lab2 k) (corr S π θ))ᴴ i j = 0
    rw [undo_eq, Matrix.kroneckerMap_apply, Matrix.one_apply_ne (refEnv_ne P h), mul_zero]

variable (S : TC.Sectors k D) (p : ℝ)

/-- The single Bell experiment, including the returning-control XOR. -/
def bellXorFinal (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  bellXor P k *ᵥ final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (bellInput S)

/-- The same experiment with the order-dependent final rotations undone. -/
def bellXorCorrected (θ : Theta2 k) : OmegaOut2 P k → ℂ :=
  bellUndo P S θ *ᵥ bellXorFinal P S p θ

/-- Both v_π come from the same purified output, with relative phase fixed. -/
theorem bellXorFinal_split (π : Bool) (θ : Theta2 k)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env2 P.L k) :
    bellXorFinal P S p θ (((c, i), z), (orderCtrl π, r), κ) =
      (Real.sqrt 2 : ℂ)⁻¹ * xorFinal S p P π θ (((c, i), z), (0, r), κ) := by
  have hπ : refOrder P (((c, i), z), (orderCtrl π, r), κ) = π := by cases π <;> rfl
  unfold bellXorFinal xorFinal
  change (controlXor P k (refOrder P (((c, i), z), (orderCtrl π, r), κ)) *ᵥ
    final P (boxA2 S p 0 0 0 θ) (boxB2 S θ) (bellInput S)) _ = _
  rw [hπ, controlXor_apply, controlXor_apply]
  exact bellInput_split P _ _ S π _ r κ

/-- Both w_π are the reference blocks of the same corrected experiment. -/
theorem bellXorCorrected_split (π : Bool) (θ : Theta2 k)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env2 P.L k) :
    bellXorCorrected P S p θ (((c, i), z), (orderCtrl π, r), κ) =
      (Real.sqrt 2 : ℂ)⁻¹ * xorCorrected S p P π θ (((c, i), z), (0, r), κ) := by
  have hπ : refOrder P (((c, i), z), (orderCtrl π, r), κ) = π := by cases π <;> rfl
  unfold bellXorCorrected xorCorrected
  change ((outRefOp P (Lab2 k) (Lab2 k)
    (corr S (refOrder P (((c, i), z), (orderCtrl π, r), κ)) θ))ᴴ *ᵥ bellXorFinal P S p θ) _ = _
  rw [hπ, undo_apply, undo_apply]
  simp_rw [bellXorFinal_split]
  change ((wtCorrTarget S π θ)ᴴ *ᵥ ((Real.sqrt 2 : ℂ)⁻¹ •
    (fun j => xorFinal S p P π θ (((c, j), z), (0, r), κ)))) i = _
  rw [Matrix.mulVec_smul]
  rfl

/-- In the basis-input representation the unused reference control remains
at zero, even when the returned control is wrong. -/
theorem xorFinal_ref_one (π : Bool) (θ : Theta2 k)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env2 P.L k) :
    xorFinal S p P π θ (((c, i), z), (1, r), κ) = 0 := by
  rw [xorFinal, controlXor_apply]
  exact final_basisInput_of_ne P _ _ S π (by decide) _ r κ

theorem xorCorrected_ref_one (π : Bool) (θ : Theta2 k)
    (c : Fin 2) (i : Fin D) (z : P.Junk) (r : TC.Dat k × Fin 2) (κ : Env2 P.L k) :
    xorCorrected S p P π θ (((c, i), z), (1, r), κ) = 0 := by
  rw [xorCorrected, undo_apply]
  simp only [Matrix.mulVec, dotProduct, xorFinal_ref_one, mul_zero, Finset.sum_const_zero]

/-- Put the second basis branch into the c = 1 position of the joint state. -/
def flipReference (v : OmegaOut2 P k → ℂ) : OmegaOut2 P k → ℂ :=
  fun ω => v (ω.1, (1 - ω.2.1.1, ω.2.1.2), ω.2.2)

private theorem assemble (joint : OmegaOut2 P k → ℂ) (v : Bool → OmegaOut2 P k → ℂ)
    (hs : ∀ π c i z r κ, joint (((c, i), z), (orderCtrl π, r), κ) =
      (Real.sqrt 2 : ℂ)⁻¹ * v π (((c, i), z), (0, r), κ))
    (hz : ∀ π c i z r κ, v π (((c, i), z), (1, r), κ) = 0) :
    joint = (Real.sqrt 2 : ℂ)⁻¹ • (v false + flipReference P (v true)) := by
  funext ⟨⟨⟨c, i⟩, z⟩, ⟨b, r⟩, κ⟩
  fin_cases b
  · simpa [flipReference, hz, orderCtrl] using hs false c i z r κ
  · simpa [flipReference, hz, orderCtrl] using hs true c i z r κ

/-- Vector equality for the superposition of the two branches after the XOR. -/
theorem bellXorFinal_eq (θ : Theta2 k) :
    bellXorFinal P S p θ = (Real.sqrt 2 : ℂ)⁻¹ •
      (xorFinal S p P false θ + flipReference P (xorFinal S p P true θ)) :=
  assemble P _ (fun π => xorFinal S p P π θ)
    (fun π => bellXorFinal_split P S p π θ) (fun π => xorFinal_ref_one P S p π θ)

/-- The same vector equality after the reference-controlled correction. -/
theorem bellXorCorrected_eq (θ : Theta2 k) :
    bellXorCorrected P S p θ = (Real.sqrt 2 : ℂ)⁻¹ •
      (xorCorrected S p P false θ + flipReference P (xorCorrected S p P true θ)) :=
  assemble P _ (fun π => xorCorrected S p P π θ)
    (fun π => bellXorCorrected_split P S p π θ) (fun π => xorCorrected_ref_one P S p π θ)

end
end Indefinite.LApp.Haar.Full
