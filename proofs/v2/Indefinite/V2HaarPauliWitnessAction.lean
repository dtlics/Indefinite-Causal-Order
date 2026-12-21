import Indefinite.V2HaarPauliWitnessFull

/-!
# The two operators of the backward identity

For every full Pauli witness, the output observable and the circuit
derivative have the same indexing by nonidentity Pauli labels and use
the same environment coefficients. The control is unrestricted.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192

open scoped ComplexOrder MatrixOrder Kronecker
open Matrix QIT MeasureTheory

namespace Indefinite.V2

noncomputable section


variable {k D : ℕ} {S : TC.Sectors k D} {P : Protocol D}

/-- On the h block of path zero the correction acts by exactly U_h. -/
theorem fullReturnRotation_on (S : TC.Sectors k D) (U : LC.Pair (TC.Dat k)) (h : Fin 2) :
    fullReturnRotation S U *
      (((1 : CMatrix (Fin 2)) ⊗ₖ S.coreOp (Matrix.single .zero .zero 1)
        (Matrix.single h h 1) 1) ⊗ₖ (1 : CMatrix (LC.Ref k))) =
      ((1 : CMatrix (Fin 2)) ⊗ₖ S.coreOp (Matrix.single .zero .zero 1)
        (Matrix.single h h 1) (U.get h : CMatrix (TC.Dat k))) ⊗ₖ (1 : CMatrix (LC.Ref k)) := by
  have hrot : TC.lowPath0Rot S U *
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1) 1 =
      S.coreOp (Matrix.single .zero .zero 1) (Matrix.single h h 1)
        (U.get h : CMatrix (TC.Dat k)) := by
    rw [TC.lowPath0Rot, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
      TC.Sectors.pathProj, S.coreOp_mul_coreOp, Matrix.single_mul_single_same, mul_one,
      Matrix.one_mul, Matrix.one_mul, sub_self, add_zero, Finset.sum_mul, Finset.sum_eq_single h]
    · rw [S.coreOp_mul_coreOp, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
        mul_one, mul_one]
    · intro i _ hne
      rw [S.coreOp_mul_coreOp, Matrix.single_mul_single_of_ne _ _ _ _ hne, S.coreOp_zero_mid]
    · exact fun hm => (hm (Finset.mem_univ h)).elim
  change (((1 : CMatrix (Fin 2)) ⊗ₖ TC.lowPath0Rot S U) ⊗ₖ (1 : CMatrix (LC.Ref k))) * _ = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hrot, Matrix.one_mul]

/-- On the orthogonal complement of path zero there is no rotation. -/
theorem fullReturnRotation_off (S : TC.Sectors k D) (U : LC.Pair (TC.Dat k)) :
    fullReturnRotation S U *
      (((1 : CMatrix (Fin 2)) ⊗ₖ (1 - S.pathProj .zero)) ⊗ₖ (1 : CMatrix (LC.Ref k))) =
      ((1 : CMatrix (Fin 2)) ⊗ₖ (1 - S.pathProj .zero)) ⊗ₖ (1 : CMatrix (LC.Ref k)) := by
  have hrot : TC.lowPath0Rot S U * (1 - S.pathProj .zero) = 1 - S.pathProj .zero := by
    have hproj : (1 - S.pathProj .zero) * (1 - S.pathProj .zero) = 1 - S.pathProj .zero := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
        TC.Sectors.pathProj_mul_pathProj_self, sub_self, sub_zero]
    rw [TC.lowPath0Rot, Matrix.add_mul, hproj, Finset.sum_mul]
    suffices h0 : (∑ h : Fin 2, S.coreOp (Matrix.single .zero .zero 1)
        (Matrix.single h h 1) (U.get h : CMatrix (TC.Dat k)) * (1 - S.pathProj .zero)) = 0 by
      rw [h0, zero_add]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Matrix.mul_sub, Matrix.mul_one, TC.Sectors.pathProj, S.coreOp_mul_coreOp,
      Matrix.single_mul_single_same, mul_one, Matrix.mul_one, Matrix.mul_one, sub_self]
  change (((1 : CMatrix (Fin 2)) ⊗ₖ TC.lowPath0Rot S U) ⊗ₖ (1 : CMatrix (LC.Ref k))) * _ = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hrot, Matrix.one_mul]

/-- A common label for the observable and weighted derivative. The projector
is pulled outside the entire sum. Each derivative uses every circuit slot. -/
theorem FullPauliWitness.expansions {I : TC.CenteredTestInstance S P}
    (h : FullPauliWitness I) :
    ∃ e : {H : LC.PIdx k // H ≠ 0} ≃ I.𝒜, ∀ θ : I.fam.Θ,
      I.back.Mtest θ =
        LC.outRefOp P I.fam.LA I.fam.LB
          (((1 : CMatrix (Fin 2)) ⊗ₖ S.pathProj .zero) ⊗ₖ (1 : CMatrix (LC.Ref k))) *
        (∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.outRefOp P I.fam.LA I.fam.LB
            (((1 : CMatrix (Fin 2)) ⊗ₖ S.dataOp (LC.pauli H.1)) ⊗ₖ (1 : CMatrix (LC.Ref k))) *
          LC.lift P (∑ t, I.back.coeff (e H) t θ)) ∧
      I.back.Dv θ =
        ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.lift P (∑ t, I.back.coeff (e H) t θ) *ᵥ
          LC.derivFinal P (I.fam.VA θ) (I.fam.VB θ) (I.back.dVA (e H) θ)
            (I.back.dVB (e H) θ) (LC.basisInput S I.π) := by
  obtain ⟨idx, X, Y, mx, my, μ, ν, e, -, -, -, hg, -, -, -⟩ := h
  refine ⟨idx.symm, fun θ => ⟨?_, ?_⟩⟩
  · change (∑ a : I.𝒜, LC.outRefOp P I.fam.LA I.fam.LB (I.back.gen a) *
        LC.lift P (∑ t, I.back.coeff a t θ)) = _
    rw [← idx.symm.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    have ha : I.back.gen (idx.symm H) = fullReturnGenerator S H.1 := by
      simpa only [Equiv.apply_symm_apply] using hg (idx.symm H)
    rw [ha, fullReturnGenerator, ← LC.outRefOp_mul, Matrix.mul_assoc]
  · exact (idx.symm.sum_comp (fun a => LC.lift P (∑ t, I.back.coeff a t θ) *ᵥ
      LC.derivFinal P (I.fam.VA θ) (I.fam.VB θ) (I.back.dVA a θ) (I.back.dVB a θ)
        (LC.basisInput S I.π))).symm

end

end Indefinite.V2
