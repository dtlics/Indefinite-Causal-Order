import Indefinite.LAppCalibration

/-!
# Removing absent registers from transferred inverses

A missing input register has zero presence projector. On its complement the
resolvent, the partial transpose and the operator normalizer all agree with
their counterparts for the shorter list in which that register is omitted.
All equalities here hold on the corresponding columns of the ambient space.
-/

set_option autoImplicit false
open scoped Matrix ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {L k : ℕ}

private theorem inv_mul_eq_of_mul_eq {A B R : CMatrix Ω} (hA : A.PosDef) (hB : B.PosDef)
    (hc : Commute B⁻¹ R) (h : A * R = B * R) :
    A⁻¹ * R = B⁻¹ * R := by
  have ha := (Matrix.isUnit_iff_isUnit_det (A := A)).mp hA.isUnit
  have hb := (Matrix.isUnit_iff_isUnit_det (A := B)).mp hB.isUnit
  calc
    _ = A⁻¹ * (B * (B⁻¹ * R)) := by rw [← Matrix.mul_assoc B, Matrix.mul_nonsing_inv B hb, one_mul]
    _ = A⁻¹ * (A * R * B⁻¹) := by rw [hc.eq, ← Matrix.mul_assoc B, h]
    _ = B⁻¹ * R := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul A ha, one_mul, hc.eq]

private theorem sq_mul_eq_of_mul_eq {A B R : CMatrix Ω} (hc : Commute B R)
    (h : A * R = B * R) : A ^ 2 * R = B ^ 2 * R := by
  rw [sq, sq, Matrix.mul_assoc A, h, hc.eq, ← Matrix.mul_assoc A, h,
    Matrix.mul_assoc B, ← hc.eq, ← Matrix.mul_assoc]

variable (ℛ : TC.Regs Ω L k) {Y j : TC.Addr L} {Q : Finset (TC.Addr L)} {θ : ℝ}

private theorem commute_missing (hjY : j ≠ Y) (A : CMatrix (TC.Dat k)) :
    Commute (1 - ℛ.op1 j 1) (ℛ.op1 Y A) :=
  (Commute.one_left _).sub_left (ℛ.op1_commute hjY _ _)

/-- An absent partner contributes zero even after inversion. -/
theorem bellResolvent_insert_missing (hθ : 0 ≤ θ) (hY : Y ∉ Q) (hjY : j ≠ Y) (hj : j ∉ Q) :
    let R := 1 - ℛ.op1 j 1
    bellResolvent ℛ Y (insert j Q) θ * R = bellResolvent ℛ Y Q θ * R := by
  have hY' : Y ∉ insert j Q := by simp [Ne.symm hjY, hY]
  have hbell : ℛ.bellAt Y j * (1 - ℛ.op1 j 1) = 0 := by
    rw [TC.Regs.bellAt, Matrix.mul_sub, Matrix.mul_one, ℛ.op2_mul_op1_right hjY.symm,
      Matrix.one_kronecker_one, Matrix.mul_one, sub_self]
  apply inv_mul_eq_of_mul_eq (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hY') hθ)
    (LC.posDef_one_add_smul (Ssum_posSemidef ℛ hY) hθ)
    ((Commute.one_right _).sub_right (bellResolvent_commute_op1 ℛ hY hjY hj θ 1))
  rw [Ssum_insert ℛ hj, smul_add, ← add_assoc, Matrix.add_mul, Matrix.add_mul,
    Matrix.smul_mul, hbell, smul_zero, add_zero, ← Matrix.add_mul]

theorem transferWeight_insert_missing (hθ : 0 ≤ θ) (hY : Y ∉ Q) (hjY : j ≠ Y) (hj : j ∉ Q) :
    let R := 1 - ℛ.op1 j 1
    transferWeight ℛ Y (insert j Q) θ * R = transferWeight ℛ Y Q θ * R := by
  dsimp only [transferWeight]
  rw [← ℛ.ptAt_mul_right (commute_missing ℛ hjY), ← ℛ.ptAt_mul_right (commute_missing ℛ hjY),
    bellResolvent_insert_missing ℛ hθ hY hjY hj]

theorem transDenom_insert_missing (hθ : 0 ≤ θ) (hY : Y ∉ Q) (hjY : j ≠ Y) (hj : j ∉ Q) :
    let R := 1 - ℛ.op1 j 1
    transDenom ℛ Y (insert j Q) θ * R = transDenom ℛ Y Q θ * R := by
  let R := 1 - ℛ.op1 j 1
  let C := transferWeight ℛ Y Q θ
  let C' := transferWeight ℛ Y (insert j Q) θ
  have hR : ∀ M, Commute R (ℛ.op1 Y M) := commute_missing ℛ hjY
  have hc : Commute C R :=
    (Commute.one_right _).sub_right (transferWeight_commute_op1 ℛ hY hjY hj θ 1)
  have hC : C' * R = C * R := transferWeight_insert_missing ℛ hθ hY hjY hj
  have hC2 := sq_mul_eq_of_mul_eq hc hC
  have hav : ℛ.avAt Y C' * R = ℛ.avAt Y C * R := by
    rw [← ℛ.avAt_mul_right hR, ← ℛ.avAt_mul_right hR, hC]
  have havc : Commute (ℛ.avAt Y C) R := by
    show ℛ.avAt Y C * R = R * ℛ.avAt Y C
    rw [← ℛ.avAt_mul_right hR, ← ℛ.avAt_mul_left hR, hc.eq]
  have hav2 := sq_mul_eq_of_mul_eq havc hav
  dsimp only [transDenom]
  rw [Matrix.sub_mul, Matrix.sub_mul, hav2, Matrix.smul_mul, Matrix.smul_mul,
    ← ℛ.avAt_mul_right hR, ← ℛ.avAt_mul_right hR, hC2]

private theorem size_mono {S T : Finset (TC.Addr L)} (hθ : 0 ≤ θ) (hST : S ⊆ T)
    (hT : θ * T.card ≤ 4 ^ k / 8) : θ * S.card ≤ 4 ^ k / 8 :=
  (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hST :
    (S.card : ℝ) ≤ T.card) hθ).trans hT

theorem transNormalizer_insert_missing (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k)
    (hY : Y ∉ Q) (hjY : j ≠ Y) (hj : j ∉ Q) (hQ : θ * (insert j Q).card ≤ 4 ^ k / 8) :
    let R := 1 - ℛ.op1 j 1
    transNormalizer ℛ Y (insert j Q) θ * R = transNormalizer ℛ Y Q θ * R := by
  have hY' : Y ∉ insert j Q := by simp [Ne.symm hjY, hY]
  have hQ' := size_mono hθ (Finset.subset_insert j Q) hQ
  have ha := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2)
    (half_le_transDenom ℛ hθ hθ1 hk hY' hQ)
  have hb := posDef_of_scalar_le (by norm_num : (0 : ℝ) < 1 / 2)
    (half_le_transDenom ℛ hθ hθ1 hk hY hQ')
  have hc : Commute (transDenom ℛ Y Q θ) (1 - ℛ.op1 j 1) :=
    (Commute.one_right _).sub_right
      (commute_op1_of_mem_permSpan ℛ hj (transDenom_mem ℛ hY θ) 1)
  have hi := inv_mul_eq_of_mul_eq ha hb (commute_nonsing_inv hc.symm).symm
    (transDenom_insert_missing ℛ hθ hY hjY hj)
  dsimp only [transNormalizer]
  rw [Matrix.smul_mul, Matrix.smul_mul, hi]

private theorem column_of_missing {A B : CMatrix Ω} {v : Ω} (hv : (ℛ.lens j).get v = none)
    (h : A * (1 - ℛ.op1 j 1) = B * (1 - ℛ.op1 j 1)) (u : Ω) :
    A u v = B u v := by
  rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_one] at h
  have he := congrFun (congrFun h u) v
  simpa only [Matrix.sub_apply, TC.Regs.op1, TC.Lens.mul_op_apply_of_get_eq_none hv,
    sub_zero] using he

/-- Removing any set of absent partners leaves all three operators
unchanged on this column. -/
theorem remove_missing (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hk : 2 ≤ k) {T : Finset (TC.Addr L)}
    (hY : Y ∉ Q) (hQ : θ * Q.card ≤ 4 ^ k / 8) (hT : T ⊆ Q)
    (u v : Ω) (hv : ∀ j ∈ Q, j ∉ T → (ℛ.lens j).get v = none) :
    bellResolvent ℛ Y Q θ u v = bellResolvent ℛ Y T θ u v ∧
    transferWeight ℛ Y Q θ u v = transferWeight ℛ Y T θ u v ∧
    transNormalizer ℛ Y Q θ u v = transNormalizer ℛ Y T θ u v := by
  induction Q using Finset.strongInductionOn
  · rename_i Q ih
    by_cases hQT : Q ⊆ T
    · rw [Finset.Subset.antisymm hQT hT]
      exact ⟨rfl, rfl, rfl⟩
    obtain ⟨j, hj, hjT⟩ := Finset.not_subset.mp hQT
    have hjY : j ≠ Y := ne_of_mem_of_not_mem hj hY
    have hYe : Y ∉ Q.erase j := fun h => hY (Finset.mem_of_mem_erase h)
    have hTe : T ⊆ Q.erase j := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hi hjT, hT hi⟩
    obtain ⟨hk', hC, hc⟩ := ih (Q.erase j) (Finset.erase_ssubset hj) hYe
      (size_mono hθ (Finset.erase_subset _ _) hQ) hTe
      (fun i hi => hv i (Finset.mem_of_mem_erase hi))
    have he : θ * (insert j (Q.erase j)).card ≤ 4 ^ k / 8 := by
      rwa [Finset.insert_erase hj]
    have h1 := column_of_missing ℛ (hv j hj hjT)
      (bellResolvent_insert_missing ℛ hθ hYe hjY (Finset.notMem_erase j Q)) u
    have h2 := column_of_missing ℛ (hv j hj hjT)
      (transferWeight_insert_missing ℛ hθ hYe hjY (Finset.notMem_erase j Q)) u
    have h3 := column_of_missing ℛ (hv j hj hjT)
      (transNormalizer_insert_missing ℛ hθ hθ1 hk hYe hjY (Finset.notMem_erase j Q) he) u
    rw [Finset.insert_erase hj] at h1 h2 h3
    exact ⟨h1.trans hk', h2.trans hC, h3.trans hc⟩

end

end Indefinite.LApp.Haar.Unequal
