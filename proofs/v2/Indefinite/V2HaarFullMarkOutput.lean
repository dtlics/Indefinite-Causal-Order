import Indefinite.V2HaarFullMarkBase

/-!
# Pointwise norm of the marked test

We expand the compression into the Pauli sum with coefficients BL.
The leftmost projector keeps every returned control value.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar.Full
noncomputable section

variable {k D : ℕ}
variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (des : Design (TC.Dat k))

theorem markTestBoth_eq_sum_BL (a : ℝ) :
    markTestBoth P S des a =
      LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *
        ∑ L : LC.PIdx k, (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (BL P des a L) := by
  have hlift_sum_s : ∀ (u : Finset (Fin P.L))
      (X : Fin P.L → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ i ∈ u, X i) = ∑ i ∈ u, LC.lift P (X i) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LC.lift_add, ih]
  have hlift_sum_H : ∀ (u : Finset (LC.PIdx k))
      (X : LC.PIdx k → CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      LC.lift P (∑ i ∈ u, X i) = ∑ i ∈ u, LC.lift P (X i) := by
    intro u X; classical
    induction u using Finset.induction_on with
    | empty => simp [LC.lift]
    | insert i u hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, LC.lift_add, ih]
  have hcomm_out : ∀ (A : CMatrix (TC.Dat k))
      (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute ((LC.outRegs P S).op1 .out A) (LC.lift P X) := by
    intro A X
    rw [LC.outRegs, TC.Regs.cfg_op1_out, LC.lift]
    show ((LC.outDataLens S).op A ⊗ₖ 1) * (1 ⊗ₖ X) = (1 ⊗ₖ X) * ((LC.outDataLens S).op A ⊗ₖ 1)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hcomm_out_dev : ∀ (A : CMatrix (TC.Dat k)) (r : SampleSeq P.L des),
      Commute ((LC.outRegs P S).op1 .out A) (devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
    intro A r
    rw [← lift_devOutRefEnv_eq]; exact hcomm_out A _
  have hcomm_out_J : ∀ (A : CMatrix (TC.Dat k)) (s : Fin P.L) (r : SampleSeq P.L des),
      Commute ((LC.outRegs P S).op1 .out A) (Ji (LC.outRegs P S) des P.pattern a s r .ref) := by
    intro A s r
    rw [Ji_eq_pauli_sum (LC.outRegs P S) des P.pattern a s r (by simp)]
    refine (Commute.sum_right _ _ _ fun H _ => ?_).smul_right _
    exact ((LC.outRegs P S).op1_commute (by simp) _ _).mul_right
      ((LC.outRegs P S).op1_commute (by simp) _ _)
  unfold markTestBoth weightedMarkSum BL
  congr 1
  have hlift_sum_s_eq :
      ∑ L : LC.PIdx k, (LC.outRegs P S).op1 .out (LC.pauli L) *
          LC.lift P (∑ s : Fin P.L, markBW P des a L s) =
        ∑ s : Fin P.L, ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (markBW P des a L s) := by
    simp_rw [hlift_sum_s, Finset.mul_sum]; exact Finset.sum_comm
  rw [hlift_sum_s_eq]
  have hdrop :
      ∑ s : Fin P.L, ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (markBW P des a L s) =
        ∑ s ∈ markSlotsA P, ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (markBW P des a L s) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => by
      have ht : P.pattern s = true := by
        cases h : P.pattern s
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩) hs
        · rfl
      refine Finset.sum_eq_zero fun L _ => ?_
      rw [markBW_of_pattern_true P des a L ht, show LC.lift P 0 = 0 by simp [LC.lift], mul_zero]
  rw [hdrop]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsA : P.pattern s = false := (Finset.mem_filter.mp hs).2
  simp_rw [lift_markBW_eq, if_pos hsA, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
          (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
            Ji (LC.outRegs P S) des P.pattern a s r .ref *
            (LC.outRegs P S).bellAt .out (.slotOut s)) *
          devOut P (LC.Ref k) (sampleDevice P.L des) r
      = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
          (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
            Ji (LC.outRegs P S) des P.pattern a s r .ref *
            ((4 ^ k : ℂ)⁻¹ • ∑ L : LC.PIdx k,
              (LC.outRegs P S).op1 .out (LC.pauli L) *
                (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ)) *
          devOut P (LC.Ref k) (sampleDevice P.L des) r := by
          rw [(LC.outRegs P S).bellAt_eq_sum_pauli (by simp)]
    _ = ∑ L : LC.PIdx k,
          (LC.outRegs P S).op1 .out (LC.pauli L) *
            ((devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
              LC.lift P (markBW_r P des a L s r) *
              devOut P (LC.Ref k) (sampleDevice P.L des) r) := by
          rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
            Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun L _ => ?_
          have hdevH : Commute ((LC.outRegs P S).op1 .out (LC.pauli L))
              (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ := by
            rw [← lift_devOutRefEnv_eq, LC.lift_conjTranspose]; exact hcomm_out _ _
          have hJ_out := hcomm_out_J (LC.pauli L) s r
          have hsign_out := hcomm_out (LC.pauli L) (LC.markSignAt (LC.Ref k) P.L k s)
          have hJ_lift : Ji (LC.outRegs P S) des P.pattern a s r .ref =
              LC.lift P (Ji (markW_refEnvRegs P.L k) des P.pattern a s r .ref) := by
            rw [Ji_eq_pauli_sum (LC.outRegs P S) des P.pattern a s r (by simp),
              Ji_eq_pauli_sum (markW_refEnvRegs P.L k) des P.pattern a s r (by simp), LC.lift_smul]
            congr 1
            rw [hlift_sum_H]
            refine Finset.sum_congr rfl fun H _ => ?_
            rw [LC.lift_mul]; congr 1
            · exact TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _
            · exact TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _
          have hL_lift : (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ =
              LC.lift P ((markW_refEnvRegs P.L k).op1 (.slotOut s) (LC.pauli L)ᵀ) :=
            TC.Regs.cfg_op1_of_ne_out _ _ _ _ (by simp) _
          rw [markBW_r, if_pos hsA, LC.lift_smul, LC.lift_mul, LC.lift_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul]
          congr 1
          calc (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                    Ji (LC.outRegs P S) des P.pattern a s r .ref *
                    ((LC.outRegs P S).op1 .out (LC.pauli L) *
                      (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ)) *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r
              = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                  (Ji (LC.outRegs P S) des P.pattern a s r .ref *
                    (LC.outRegs P S).op1 .out (LC.pauli L)) *
                  (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by simp only [Matrix.mul_assoc]
            _ = (devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                  (LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                    (LC.outRegs P S).op1 .out (LC.pauli L)) *
                  Ji (LC.outRegs P S) des P.pattern a s r .ref *
                  (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
                    rw [← hJ_out.eq]; simp only [Matrix.mul_assoc]
            _ = ((devOut P (LC.Ref k) (sampleDevice P.L des) r)ᴴ *
                    (LC.outRegs P S).op1 .out (LC.pauli L)) *
                  LC.lift P (LC.markSignAt (LC.Ref k) P.L k s) *
                  Ji (LC.outRegs P S) des P.pattern a s r .ref *
                  (LC.outRegs P S).op1 (.slotOut s) (LC.pauli L)ᵀ *
                  devOut P (LC.Ref k) (sampleDevice P.L des) r := by
                    rw [← hsign_out.eq]; simp only [Matrix.mul_assoc]
            _ = _ := by
                    rw [← hdevH.eq, hJ_lift, hL_lift]; simp only [Matrix.mul_assoc]

/-- The full marked-path projector is a contraction, including on wrong-control outputs. -/
theorem outputBoth_pt_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 768) (θ : LC.Theta2 k)
    (U : CMatrix (Fin 2 × Fin D)) (hU : Uᴴ * U = 1) :
    Real.sqrt (∑ ω,
        ‖(markTestBoth P S des HP.a *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))) ω‖ ^ 2) ≤
      (131 / Real.sqrt cs.lam) * Real.sqrt (HP.p * HP.b) := by
  have hRHS_eq :
      (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ =
        (Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))) := by
    ext ⟨⟨o₁, j₁⟩, r₁, κ₁⟩ ⟨⟨o₂, j₂⟩, r₂, κ₂⟩
    simp only [LC.outRefOp, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases hj : j₁ = j₂ <;> by_cases hr : r₁ = r₂ <;> by_cases hκ : κ₁ = κ₂ <;>
      simp [hj, hr, hκ, eq_comm]
  have hcomm_U : ∀ (X : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))),
      Commute (LC.lift P X)
        ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ) := by
    intro X
    show LC.lift P X * _ = _ * LC.lift P X
    rw [hRHS_eq]
    change ((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ X) *
        ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) =
      ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) *
        ((1 : CMatrix ((Fin 2 × Fin D) × P.Junk)) ⊗ₖ X)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  have hnorm_U : ∀ v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ v) ω‖ ^ 2 ≤
        ∑ ω, ‖v ω‖ ^ 2 := by
    intro v
    have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    have hiso : ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k))))ᴴ *
        ((Uᴴ ⊗ₖ (1 : CMatrix P.Junk)) ⊗ₖ
          (1 : CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)))) = 1 := by
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hUU, Matrix.mul_one, Matrix.mul_one]
      simp
    rw [hRHS_eq]
    exact le_of_eq (LAppMarkWAAux.sum_normSq_mulVec_of_isometry _ hiso v)
  have hnorm_ctrl : ∀ v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ,
      ∑ ω, ‖(LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ v) ω‖ ^ 2 ≤
        ∑ ω, ‖v ω‖ ^ 2 := by
    intro v
    have hdiag : ∀ ω : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
        (LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) *ᵥ v) ω =
          if S.path ω.1.1.2 = some .bot then v ω else 0 := by
      intro ⟨⟨⟨c, d⟩, j⟩, r, κ⟩
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ ω' : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k),
          LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (botOut S) (((c, d), j), r, κ) ω' =
            if ω' = (((c, d), j), r, κ) then
              (if S.path d = some .bot then 1 else 0)
            else 0 := by
        intro ⟨⟨⟨c', d'⟩, j'⟩, r', κ'⟩
        simp only [LC.outRefOp, botOut, Matrix.kroneckerMap_apply, Matrix.one_apply,
          S.pathProj_apply, Prod.mk.injEq]
        by_cases he : c = c' ∧ d = d' ∧ j = j' ∧ r = r' ∧ κ = κ'
        · rcases he with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [and_self, if_true]
          by_cases h2 : S.path d = some .bot <;> simp [h2]
        · rw [if_neg (by tauto)]
          by_cases hc : c = c'
          · by_cases hd : d = d'
            · by_cases hj : j = j'
              · by_cases hr : r = r'
                · have hκ : κ ≠ κ' := fun h => he ⟨hc, hd, hj, hr, h⟩; simp [hc, hd, hj, hr, hκ]
                · simp [hc, hd, hj, hr]
              · simp [hc, hd, hj]
            · simp [hc, hd]
          · simp [hc]
      simp_rw [hterm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs <;> simp
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [hdiag ω]; split_ifs
    · exact le_rfl
    · simp
  have hnorm_pauli : ∀ (L : LC.PIdx k) (v : LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      ∑ ω, ‖((LC.outRegs P S).op1 .out (LC.pauli L) *ᵥ v) ω‖ ^ 2 ≤ ∑ ω, ‖v ω‖ ^ 2 := by
    intro L v
    have hH := (LC.outRegs P S).op1_isHermitian .out (LC.pauli_isHermitian L)
    have hsq : ((LC.outRegs P S).op1 .out (LC.pauli L))ᴴ * (LC.outRegs P S).op1 .out (LC.pauli L) =
        (LC.outRegs P S).op1 .out 1 := by
      rw [hH.eq, ← (LC.outRegs P S).op1_mul, LC.pauli_mul_self]
    have hle : ((LC.outRegs P S).op1 .out 1) ≤ 1 := by
      rw [Matrix.le_iff]
      have hP := (LC.outRegs P S).op1_isHermitian .out Matrix.isHermitian_one
      have hP2 : (LC.outRegs P S).op1 .out 1 * (LC.outRegs P S).op1 .out 1 =
          (LC.outRegs P S).op1 .out 1 := by rw [← (LC.outRegs P S).op1_mul, Matrix.mul_one]
      have hsub : (1 - (LC.outRegs P S).op1 .out 1)ᴴ * (1 - (LC.outRegs P S).op1 .out 1) =
          1 - (LC.outRegs P S).op1 .out 1 := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2, sub_self, sub_zero]
      rw [← hsub]; exact Matrix.posSemidef_conjTranspose_mul_self _
    have hq := TC.re_dotProduct_mulVec_le_of_le (c := 1) (by simpa using hle) v
    have heq : (∑ ω, ‖((LC.outRegs P S).op1 .out (LC.pauli L) *ᵥ v) ω‖ ^ 2) =
        (star v ⬝ᵥ ((LC.outRegs P S).op1 .out 1 *ᵥ v)).re := by
      rw [← hsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
        LAppMarkWAAux.star_dotProduct_self, Complex.ofReal_re]
    rw [heq]; simpa using hq
  have htri : ∀ (u : Finset (LC.PIdx k))
      (f : LC.PIdx k → LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k) → ℂ),
      Real.sqrt (∑ ω, ‖(∑ i ∈ u, f i) ω‖ ^ 2) ≤ ∑ i ∈ u, Real.sqrt (∑ ω, ‖f i ω‖ ^ 2) := by
    intro u f
    let g : LC.PIdx k → EuclideanSpace ℂ (LC.OmegaOut P (LC.Ref k) (LC.Lab2 k) (LC.Lab2 k)) :=
      fun i => WithLp.toLp 2 (f i)
    have h := norm_sum_le u g
    have hsum : (∑ i ∈ u, g i).ofLp = ∑ i ∈ u, f i := by
      ext ω; simp [g, WithLp.ofLp_sum]
    simpa only [EuclideanSpace.norm_eq, hsum, g] using h
  rw [markTestBoth_eq_sum_BL P S des HP.a, ← Matrix.mulVec_mulVec]
  refine (Real.sqrt_le_sqrt (hnorm_ctrl _)).trans ?_
  rw [Matrix.sum_mulVec]
  refine (htri Finset.univ _).trans ?_
  have hterm : ∀ L : LC.PIdx k,
      Real.sqrt (∑ ω, ‖(((LC.outRegs P S).op1 .out (LC.pauli L) * LC.lift P (BL P des HP.a L)) *ᵥ
          ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (U ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
            LC.final P (LC.boxA2 S HP.p 0 0 0 θ) (LC.boxB2 S θ) (LC.basisInput S false))) ω‖ ^ 2) ≤
        Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) := by
    intro L
    refine Real.sqrt_le_sqrt ?_
    rw [← Matrix.mulVec_mulVec]
    refine (hnorm_pauli L _).trans ?_
    rw [Matrix.mulVec_mulVec, (hcomm_U _).eq, ← Matrix.mulVec_mulVec]
    exact (hnorm_U _).trans (BL_final_sq_le P S des HP hL hlam θ L)
  calc ∑ L : LC.PIdx k, _
      ≤ ∑ _L : LC.PIdx k, Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) :=
        Finset.sum_le_sum fun L _ => hterm L
    _ = (4 : ℝ) ^ k * Real.sqrt ((17000 / cs.lam) * HP.p * HP.b / ((4 : ℝ) ^ k) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, show Fintype.card (LC.PIdx k) = 4 ^ k by
            simp [← mul_pow],
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = Real.sqrt ((17000 / cs.lam) * HP.p * HP.b) := by
        rw [Real.sqrt_div (by positivity [cs.lam_pos, HP.p_pos, HP.b_pos]),
          Real.sqrt_sq (by positivity)]
        field_simp
    _ = Real.sqrt (17000 / cs.lam) * Real.sqrt (HP.p * HP.b) := by
        rw [show (17000 / cs.lam) * HP.p * HP.b = (17000 / cs.lam) * (HP.p * HP.b) by ring,
          Real.sqrt_mul (by positivity [cs.lam_pos])]
    _ ≤ (131 / Real.sqrt cs.lam) * Real.sqrt (HP.p * HP.b) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_div (by norm_num)]
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        rw [Real.sqrt_le_iff]; constructor <;> norm_num

end
end Indefinite.LApp.Haar.Full
