import Indefinite.V2HaarLowFullDefs

/-!
# Norm bound for the test retaining both control values

The generic low-range norm estimate works with any family of contractions
and any unitary output correction. Its application here uses the identity
on the entire control space in both operators.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Kronecker ComplexOrder MatrixOrder
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {D k : ℕ}

private theorem integrable_normSq_Mtest_w {S : TC.Sectors k D} {pA ηA pB ηB r : ℝ}
    {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
    (T : TC.LowTest2 S pA ηA pB ηB r P π) :
    Integrable (fun ϕ => ∑ ω, ‖(Mtest T ϕ *ᵥ w T ϕ) ω‖ ^ 2) (LC.mu1 k (TC.Dat k)) := by
  refine LC.integrable_compact_of_continuous (LC.mu1 k (TC.Dat k)) ?_
  have hvec : Continuous fun ϕ => Mtest T ϕ *ᵥ w T ϕ :=
    (continuous_Mtest T).matrix_mulVec (continuous_w T)
  exact continuous_finsetSum _ fun ω _ => (((continuous_apply ω).comp hvec).norm.pow 2)

open scoped Matrix.Norms.L2Operator

/-- Its Gram matrix is the target path-zero projection for every control value. -/
theorem norm_lowGenOut_le (S : TC.Sectors k D) (H : LC.PIdx k) :
    ‖lowGenOut S H‖ ≤ 1 := by
  have hsingle : ∀ {ι : Type} [DecidableEq ι] (c : ι),
      (Matrix.single c c (1 : ℂ))ᴴ = Matrix.single c c 1 := fun c => by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  set G : CMatrix (Fin 2 × Fin D) := (lowGenOut S H)ᴴ * lowGenOut S H
  have hG : G = (1 : CMatrix (Fin 2)) ⊗ₖ
      S.pathProj .zero := by
    simp only [G, lowGenOut, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      hsingle, S.conjTranspose_coreOp, Matrix.conjTranspose_one, (LC.pauli_isHermitian H).eq,
      Matrix.single_mul_single_same, mul_one, S.coreOp_mul_coreOp, LC.pauli_mul_self,
      TC.Sectors.pathProj]
  have hGh : Gᴴ = G := by
    rw [hG, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, S.conjTranspose_pathProj]
  have hGidem : G * G = G := by
    rw [hG, ← Matrix.mul_kronecker_mul, mul_one, S.pathProj_mul_pathProj_self]
  have hsub : ((1 ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 2 × Fin D)) - G =
      (1 - G)ᴴ * (1 - G) := by
    simp only [one_pow, Complex.ofReal_one, one_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, hGh, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hGidem]
    abel
  have hle : G ≤ ((1 ^ 2 : ℝ) : ℂ) • (1 : CMatrix (Fin 2 × Fin D)) := by
    rw [Matrix.le_iff, hsub]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - G)
  exact TC.norm_le_of_gram zero_le_one hle

theorem lowCorrOut_mem_unitaryGroup (S : TC.Sectors k D) (π : Bool) (ϕ : LC.Theta1 k (TC.Dat k)) :
    lowCorrOut S π ϕ ∈ Matrix.unitaryGroup (Fin 2 × Fin D) ℂ :=
  lowCorrOut_unitary S π ϕ

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

/-- The unprojected-control test satisfies the same bound for any permitted budgets. -/
theorem normM_le_low {cs : TC.LowConsts} (LP : TC.LowParams cs k) (S : TC.Sectors k D)
    (π : Bool) (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hT : ∀ H t ϕ, T.coeff H t ϕ =
      BHtSet P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t)
    (hD : ∀ ϕ, ‖D_op ϕ‖ ≤ 1) (hE : ∀ ϕ, ‖E_op ϕ‖ ≤ 1) :
    normM T ≤ Real.sqrt (32 / cs.lam ^ 3 * outLen LP π) := by
  have hcoeff (H : {H : LC.PIdx k // H ≠ 0}) (ϕ : LC.Theta1 k (TC.Dat k)) :
      T.Bcoeff H ϕ = BH P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op ϕ) (E_op ϕ) H.1 :=
    Finset.sum_congr rfl fun t _ => hT H t ϕ
  have hpA : LP.p LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.β_pos).le, LP.p_le_one LP.one_le_β⟩
  have hηA : LP.η LP.β ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.β_pos).le, LP.η_le_one LP.one_le_β⟩
  have hpB : LP.p LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.p_pos LP.c_pos).le, LP.p_le_one LP.one_le_c⟩
  have hηB : LP.η LP.c ∈ Set.Icc (0 : ℝ) 1 := ⟨(LP.η_pos LP.c_pos).le, LP.η_le_one LP.one_le_c⟩
  have hr : LP.r ∈ Set.Icc (0 : ℝ) 1 := ⟨LP.r_pos.le, LP.r_le⟩
  have hc_nn : 0 ≤ 32 / cs.lam ^ 3 * outLen LP π := by
    have := cs.lam_pos
    have := outLen_pos LP π
    positivity
  have hpt : ∀ ϕ : LC.Theta1 k (TC.Dat k),
      ∑ ω, ‖(Mtest T ϕ *ᵥ w T ϕ) ω‖ ^ 2 ≤ 32 / cs.lam ^ 3 * outLen LP π := by
    intro ϕ
    have hsqrt := norm_M_le_low P LP S hpA hηA hpB hηB hr ϕ π (hD ϕ) (hE ϕ)
      (fun H => lowGenOut S H.1) (fun H => norm_lowGenOut_le S H.1)
      (lowCorrOut S π ϕ) (lowCorrOut_mem_unitaryGroup S π ϕ) (LC.basisInput_norm S π).le
    have hsq := (Real.sqrt_le_sqrt_iff hc_nn).mp hsqrt
    have hvec : Mtest T ϕ *ᵥ w T ϕ =
        ∑ H : {H : LC.PIdx k // H ≠ 0},
          LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
            (lowGenOut S H.1 ⊗ₖ (1 : CMatrix (LC.Ref k))) *ᵥ
            (LC.lift P (BH P k (TC.Dat k) π (outTheta LP π) cs.lam (D_op ϕ) (E_op ϕ) H.1) *ᵥ
              ((LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
                (lowCorrOut S π ϕ ⊗ₖ (1 : CMatrix (LC.Ref k))))ᴴ *ᵥ
                LC.final P (LC.boxA1 S (LP.p LP.β) (LP.η LP.β) ϕ).iso
                  (LC.boxB1 S (LP.p LP.c) (LP.η LP.c) LP.r ϕ).iso (LC.basisInput S π))) := by
      unfold Mtest
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun H _ => ?_
      rw [← Matrix.mulVec_mulVec, hcoeff]
      rfl
    rwa [hvec]
  have hint := integral_mono (integrable_normSq_Mtest_w T)
    (integrable_const (32 / cs.lam ^ 3 * outLen LP π)) hpt
  rw [integral_const, probReal_univ, one_smul] at hint
  exact Real.sqrt_le_sqrt hint

/-- Specialization with the absolute constant used for the two-list test. -/
theorem normM_le_CLemma9 (LP : TC.LowParams lowConsts9 k) (S : TC.Sectors k D)
    (π : Bool) (T : TC.LowTest2 S (LP.p LP.β) (LP.η LP.β) (LP.p LP.c) (LP.η LP.c) LP.r P π)
    (D_op E_op : LC.Theta1 k (TC.Dat k) → CMatrix (TC.Dat k))
    (hT : ∀ H t ϕ, T.coeff H t ϕ =
      BHtSet P k (TC.Dat k) π (outTheta LP π) lowConsts9.lam (D_op ϕ) (E_op ϕ) H.1 (slotSet P (!π)) t)
    (hD : ∀ ϕ, ‖D_op ϕ‖ ≤ 1) (hE : ∀ ϕ, ‖E_op ϕ‖ ≤ 1) :
    normM T ≤ CLemma9 * Real.sqrt (LP.outBudget π) := by
  have hm := normM_le_low P LP S π T D_op E_op hT hD hE
  have hpos : 0 < lowConsts9.lam := lowConsts9.lam_pos
  rw [Real.sqrt_mul (by positivity : 0 ≤ 32 / lowConsts9.lam ^ 3)] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _))

end
end Indefinite.LApp.LowFull
