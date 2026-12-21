import Indefinite.V2HaarFullDefs
import Indefinite.LCAlignmentA
import Indefinite.TCOpNormA

/-!
The path-only projectors contract the Hilbert norm. Both orders of correction
are unitary on the entire output, including the wrong-control sector.
-/

set_option autoImplicit false

open Matrix QIT
open scoped Kronecker Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Indefinite.LApp.Haar.Full

open LC

variable {k D : ℕ} (S : TC.Sectors k D)

theorem ctrlPathProj_isHermitian : (ctrlPathProj S).IsHermitian := by
  simp only [Matrix.IsHermitian, ctrlPathProj, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, S.conjTranspose_pathProj]

theorem ctrlBotProj_isHermitian : (ctrlBotProj S).IsHermitian := by
  simp only [Matrix.IsHermitian, ctrlBotProj, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, S.conjTranspose_pathProj]

theorem ctrlPathProj_mul_self : ctrlPathProj S * ctrlPathProj S = ctrlPathProj S := by
  simp only [ctrlPathProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    S.pathProj_mul_pathProj_self]

theorem ctrlBotProj_mul_self : ctrlBotProj S * ctrlBotProj S = ctrlBotProj S := by
  simp only [ctrlBotProj, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    S.pathProj_mul_pathProj_self]

private theorem norm_proj_le {ι : Type} [Fintype ι] [DecidableEq ι] (P : CMatrix ι)
    (hH : Pᴴ = P) (hI : P * P = P) : ‖P‖ ≤ 1 := by
  have h0 : 0 ≤ P := by
    rw [Matrix.nonneg_iff_posSemidef]
    have : P = Pᴴ * P := by rw [hH, hI]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self P
  have h1 : P ≤ (1 : CMatrix ι) := by
    rw [Matrix.le_iff]
    have : 1 - P = (1 - P)ᴴ * (1 - P) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH, sub_mul, one_mul, mul_sub,
        mul_one, hI, sub_self, sub_zero]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)
  exact (TC.norm_le_norm_of_nonneg_of_le h0 h1).trans TC.norm_one_le

theorem norm_ctrlPathProj_le : ‖ctrlPathProj S‖ ≤ 1 :=
  norm_proj_le _ (ctrlPathProj_isHermitian S) (ctrlPathProj_mul_self S)

theorem norm_ctrlBotProj_le : ‖ctrlBotProj S‖ ≤ 1 :=
  norm_proj_le _ (ctrlBotProj_isHermitian S) (ctrlBotProj_mul_self S)

theorem corrOut_unitary (π : Bool) (θ : Theta2 k) :
    ((1 : CMatrix (Fin 2)) ⊗ₖ wtCorrTarget S π θ)ᴴ *
      ((1 : CMatrix (Fin 2)) ⊗ₖ wtCorrTarget S π θ) = 1 := by
  have h : wtCorrTarget S π θ ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    alignCorrTarget_mem_unitaryGroup S π θ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at h
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, h, Matrix.one_kronecker_one]

theorem corr_unitary (π : Bool) (θ : Theta2 k) :
    corr S π θ ∈ Matrix.unitaryGroup ((Fin 2 × Fin D) × Ref k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, corr,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, corrOut_unitary, Matrix.one_kronecker_one]

end Indefinite.LApp.Haar.Full
