import Indefinite.V2HaarLowFullDefs

/-!
# Control decomposition of the tagged-pair score

On the requested returned-control block, the original and path-only
corrections give the same quadratic form. The second block is retained
as the inner product of the wrong-control component with the full test
applied to the corrected output.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ}

theorem lowGen_split (S : TC.Sectors k D) (π : Bool) (H : LC.PIdx k) :
    lowGen S H = TC.lowGen S π H + TC.lowGen S (!π) H := by
  have he :
      (Matrix.single (LC.orderCtrl π) (LC.orderCtrl π) 1 : CMatrix (Fin 2)) +
      Matrix.single (LC.orderCtrl (!π)) (LC.orderCtrl (!π)) 1 = 1 := by
    ext i j
    cases π <;> fin_cases i <;> fin_cases j <;>
      simp [LC.orderCtrl]
  simp only [lowGen, lowGenOut, TC.lowGen, ← Matrix.add_kronecker, he]

theorem wrongProj_mul_lowGen (S : TC.Sectors k D) (π : Bool) (H : LC.PIdx k) :
    wrongProj k D π * lowGen S H = TC.lowGen S (!π) H := by
  simp only [wrongProj, lowGen, lowGenOut, TC.lowGen, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]

private theorem lowCorr_mul_correct_gen (S : TC.Sectors k D) (π : Bool)
    (θ : LC.Theta1 k (TC.Dat k)) (H : LC.PIdx k) :
    lowCorr S π θ * TC.lowGen S π H = TC.lowCorr S π θ * TC.lowGen S π H := by
  simp only [lowCorr, lowCorrOut, TC.lowCorr, TC.lowCorrOut, TC.lowGen,
    ← Matrix.mul_kronecker_mul, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
    TC.TCInterfacesAAux.single_self_mul_self, TC.TCInterfacesAAux.one_sub_mul_single_self,
    Matrix.zero_kronecker, add_zero]

private theorem corrected_form {ι : Type} [Fintype ι] {A B M : CMatrix ι}
    (hM : M.IsHermitian) (he : A * M = B * M) (v : ι → ℂ) :
    star (Aᴴ *ᵥ v) ⬝ᵥ (M *ᵥ (Aᴴ *ᵥ v)) =
      star (Bᴴ *ᵥ v) ⬝ᵥ (M *ᵥ (Bᴴ *ᵥ v)) := by
  have he' : M * Aᴴ = M * Bᴴ := by
    simpa only [Matrix.conjTranspose_mul, hM.eq] using congrArg Matrix.conjTranspose he
  have hf : A * (M * Aᴴ) = B * (M * Bᴴ) := by
    rw [he', ← Matrix.mul_assoc, he, Matrix.mul_assoc]
  simp only [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hf]

variable {S : TC.Sectors k D} {pA ηA pB ηB r : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
  (T : TC.LowTest2 S pA ηA pB ηB r P π)

theorem Mtest_eq (θ : LC.Theta1 k (TC.Dat k)) :
    Mtest T θ = T.Mtest θ + Mwrong T θ := by
  simp only [Mtest, TC.LowTest2.Mtest, Mwrong, lowGen_split S π, LC.LCErrorTestsAux.outRefOp_add,
    Matrix.add_mul, Finset.sum_add_distrib]

theorem correctPt_eq (θ : LC.Theta1 k (TC.Dat k)) :
    star (w T θ) ⬝ᵥ (T.Mtest θ *ᵥ w T θ) = star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ) := by
  apply corrected_form (T.Mtest_isHermitian θ) _ (T.v θ)
  simp only [TC.LowTest2.Mtest, Finset.mul_sum, ← Matrix.mul_assoc, LC.outRefOp_mul,
    lowCorr_mul_correct_gen]

theorem wrongPt_eq (θ : LC.Theta1 k (TC.Dat k)) :
    wrongPt T θ = (star (wrongVector T θ) ⬝ᵥ (Mtest T θ *ᵥ w T θ)).re := by
  have hP : (wrongProj k D π)ᴴ = wrongProj k D π := by
    simp only [wrongProj, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      TC.TCInterfacesAAux.single_self_conjTranspose]
  have he : LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
      (wrongProj k D π) * Mtest T θ = Mwrong T θ := by
    simp only [Mtest, Mwrong, Finset.mul_sum, ← Matrix.mul_assoc, LC.outRefOp_mul,
      wrongProj_mul_lowGen]
  rw [wrongVector, wrongVec, Matrix.star_mulVec, LC.outRefOp_conjTranspose, hP,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, he]
  rfl

theorem continuous_wrongPt : Continuous (wrongPt T) :=
  Complex.continuous_re.comp
    ((continuous_w T).star.dotProduct ((continuous_Mwrong T).matrix_mulVec (continuous_w T)))

theorem mean_eq : mean T = T.mean + wrongMean T := by
  have hc : Continuous (fun θ => (star (T.w θ) ⬝ᵥ (T.Mtest θ *ᵥ T.w θ)).re) :=
    Complex.continuous_re.comp (T.continuous_w.star.dotProduct
      (T.continuous_Mtest.matrix_mulVec T.continuous_w))
  unfold mean TC.LowTest2.mean wrongMean
  rw [← integral_add (LC.integrable_compact_of_continuous (LC.mu1 k (TC.Dat k)) hc)
    (LC.integrable_compact_of_continuous (LC.mu1 k (TC.Dat k)) (continuous_wrongPt T))]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun θ => ?_
  dsimp only
  rw [Mtest_eq, Matrix.add_mulVec, dotProduct_add, Complex.add_re, correctPt_eq]
  rfl

end
end Indefinite.LApp.LowFull
