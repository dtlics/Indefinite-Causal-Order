import Indefinite.V2HaarLowFullDefs
import Indefinite.V2HaarLowFullScoreCore
import Indefinite.TCRegimeLow

/-!
# Z parity for the path-zero correction on both control blocks

Each correction commutes with the two-qubit parity. Its unitary adjoint
therefore preserves the norm of the negative-parity component. This
allows the path-zero estimate to be used with the full corrected vector.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ} {S : TC.Sectors k D} {pA ηA pB ηB r : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}

theorem lowCorr_mul_parityZ (S : TC.Sectors k D) (π : Bool) (θ : LC.Theta1 k (TC.Dat k)) :
    lowCorr S π θ * LC.parityZ S = LC.parityZ S * lowCorr S π θ := by
  simp only [lowCorr, lowCorrOut, LC.parityZ, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul, TC.TCInterfacesAAux.lowPath0Rot_mul_Zh]

/-- The parity defect is insensitive to the choice of a commuting correction. -/
theorem parity_defect_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (S : TC.Sectors k D) {C : CMatrix ((Fin 2 × Fin D) × LC.Ref k)}
    (hC : C ∈ Matrix.unitaryGroup _ ℂ) (hCZ : C * LC.parityZ S = LC.parityZ S * C)
    (v : LowOmegaOut P k (TC.Dat k) → ℂ) :
    let Z := LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (LC.parityZ S)
    let U := LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) C
    ∑ ω, ‖((Z - 1) *ᵥ (Uᴴ *ᵥ v)) ω‖ ^ 2 = ∑ ω, ‖((Z - 1) *ᵥ v) ω‖ ^ 2 := by
  intro Z U
  have hU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp (LC.LCErrorTestsAux.outRefOp_mem_unitaryGroup P hC)
  have hZ : Zᴴ = Z := by
    rw [show Z = LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (LC.parityZ S)
      from rfl, LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
  have hc : U * Z = Z * U := by
    simp only [U, Z, LC.outRefOp_mul, hCZ]
  have hc' := congrArg Matrix.conjTranspose hc
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZ] at hc'
  have hdef : (Z - 1) * Uᴴ = Uᴴ * (Z - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hc']
  have heq : (Z - 1) *ᵥ (Uᴴ *ᵥ v) = Uᴴ *ᵥ ((Z - 1) *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hdef, ← Matrix.mulVec_mulVec]
  rw [heq]
  exact TC.TCRegimeLowAux.sum_normSq_mulVec_of_isometry _ hU _

theorem no_flips_sq_of_pathZero
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : TC.LowTest2 S pA ηA pB ηB r P π) {ε : ℝ}
    (hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S pA ηA pB ηB r ε)
    (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ ω, ‖((LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (LC.parityZ S) - 1) *ᵥ
      w T θ) ω‖ ^ 2 ≤ 4 * ε := by
  have hfull := parity_defect_eq P S (lowCorr_unitary S π θ) (lowCorr_mul_parityZ S π θ) (T.v θ)
  have hsingle := parity_defect_eq P S (TC.lowCorr_mem_unitaryGroup S π θ)
    (TC.lowCorr_mul_parityZ S π θ) (T.v θ)
  exact (hfull.trans hsingle.symm).le.trans
    (TC.no_flips_sq_of_pathZero S hpA hηA hpB hηB hr hP π θ)

theorem parity_defect_L2_le
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : TC.LowTest2 S pA ηA pB ηB r P π) {ε : ℝ}
    (hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S pA ηA pB ηB r ε) :
    let Z := LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (LC.parityZ S)
    LC.L2 (LC.mu1 k (TC.Dat k)) (fun θ => (Z - 1) *ᵥ w T θ) ≤ 2 * Real.sqrt ε := by
  intro Z
  have hx : Continuous fun θ => (Z - 1) *ᵥ w T θ :=
    continuous_const.matrix_mulVec (continuous_w T)
  have hi := LC.integrable_compact_of_continuous (LC.mu1 k (TC.Dat k))
    (LC.LCResponseAux.continuous_sum_normSq hx)
  have h := integral_mono hi (integrable_const (4 * ε))
    (no_flips_sq_of_pathZero hpA hηA hpB hηB hr T hP)
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

end
end Indefinite.LApp.LowFull
