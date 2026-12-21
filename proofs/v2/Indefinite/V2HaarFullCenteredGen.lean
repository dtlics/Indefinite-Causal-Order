import Indefinite.V2HaarFullCenteredDefs

/-!
# U variation of the path-only correction

The second-order correction uses the same target rotation in each returned-control
block. Its derivative is obtained from that target rotation and extended to both
blocks, including the zero off-diagonal entries.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Kronecker

namespace Indefinite.LApp.Haar.Full
noncomputable section
open LC

variable {k D : ℕ} (S : TC.Sectors k D) (L : PIdx k)

private theorem gen_split : gen S L = alignGen S false L + alignGen S true L := by
  have h : (Matrix.single (orderCtrl false) (orderCtrl false) (1 : ℂ) : CMatrix (Fin 2)) +
      Matrix.single (orderCtrl true) (orderCtrl true) 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [orderCtrl]
  rw [gen, alignGen, alignGen, ← Matrix.add_kronecker, ← Matrix.add_kronecker, h]

theorem gen_isHermitian : (gen S L).IsHermitian := by
  rw [gen_split]
  exact (alignGen_isHermitian S false L).add (alignGen_isHermitian S true L)

theorem gen_mul_Zh : gen S L * outZh S = outZh S * gen S L := by
  change gen S L * alignZh S = alignZh S * gen S L
  rw [gen_split, add_mul, mul_add, alignGen_mul_alignZh, alignGen_mul_alignZh]

/-- Differentiating the path-only correction along the U flow gives the generator
on the entire returned control space. -/
theorem hasDerivAt_corr_uFlow2 (θ : Theta2 k) (i j : (Fin 2 × Fin D) × Ref k) :
    HasDerivAt (fun t : ℝ => corr S true (uFlow2 L t θ) i j)
      ((corr S true θ * (Complex.I • (outZh S * gen S L))) i j) 0 := by
  have h := hasDerivAt_alignCorr_uFlow2 S L θ
    ((orderCtrl true, i.1.2), i.2) ((orderCtrl true, j.1.2), j.2)
  simp only [alignCorr, alignCorrOut, alignAtCtrl, alignZh, alignGen, Matrix.mul_smul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, add_mul, sub_mul,
    Matrix.single_mul_single_same, mul_one, sub_self, Matrix.zero_kronecker, add_zero] at h
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.single_apply_same, Matrix.one_apply_eq, sub_self, zero_mul, one_mul, add_zero] at h
  simp only [corr, outZh, gen, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.kroneckerMap_apply, Matrix.smul_apply]
  by_cases hc : i.1.1 = j.1.1
  · have he : (1 : CMatrix (Fin 2)) i.1.1 j.1.1 = 1 := by
      rw [hc, Matrix.one_apply_eq]
    simp only [he, one_mul]
    exact h
  · simp only [Matrix.one_apply_ne hc, zero_mul, smul_zero]
    exact hasDerivAt_const _ _

end
end Indefinite.LApp.Haar.Full
