import Indefinite.V2HaarFullSignedDefs
import Indefinite.V2HaarFullFacts
import Indefinite.V2HaarLowFullMass

/-!
# Wrong returned control in the full signed test

A data-only inverse correction commutes with the returned-control projector.
The diamond error on the unperturbed pair therefore bounds the full corrected
mass of the opposite control on each realization of the hidden gates.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 8192
open scoped Kronecker
open Matrix QIT

namespace Indefinite.LApp.Haar.Full
noncomputable section
variable {k D : ℕ}

private theorem signedControl_mass_eq
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    (π : Bool) (θ : LC.Theta2 k) (c : Fin 2) (v : LC.OmegaOut2 P k → ℂ) :
    ∑ ω, ‖(signedControl P k c *ᵥ
        ((LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (corr S π θ))ᴴ *ᵥ v)) ω‖ ^ 2 =
    ∑ ω, ‖(signedControl P k c *ᵥ v) ω‖ ^ 2 := by
  let U := LC.outRefOp P (LC.Lab2 k) (LC.Lab2 k) (corr S π θ)
  have hc : signedControl P k c * Uᴴ = Uᴴ * signedControl P k c := by
    simp only [signedControl, U, LC.outRefOp_conjTranspose, LC.outRefOp_mul, corr,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hu : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp
      (LC.LCErrorTestsAux.outRefOp_mem_unitaryGroup P (corr_unitary S π θ))
  have he : signedControl P k c *ᵥ (Uᴴ *ᵥ v) = Uᴴ *ᵥ (signedControl P k c *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
  rw [he]
  exact LC.LCResponseAAux.sum_normSq_mulVec_of_isometry hu _

/-- In order one the ideal switch never returns zero. The simulator's
corrected output has at most ε probability on that entire control sector. -/
theorem signed_wrong_mass_of_errOn
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    [NeZero D] {p ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hP : (LC.fam2 S p 0 0 0 hp ⟨by norm_num, by norm_num⟩).ErrOn P ε)
    (θ : LC.Theta2 k) :
    ∑ ω, ‖(signedControl P k 0 *ᵥ corrected S p P true θ) ω‖ ^ 2 ≤ ε := by
  rw [corrected, signedControl_mass_eq]
  have hτ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hA := LC.boxA2_iso S hp hτ 0 0 θ
  have hB := LC.boxB2_iso S θ
  have hQ : (LowFull.wrongProj k D true).IsHermitian := by
    change (LowFull.wrongProj k D true)ᴴ = LowFull.wrongProj k D true
    simp [LowFull.wrongProj, Matrix.conjTranspose_kronecker]
  have hQQ : LowFull.wrongProj k D true * LowFull.wrongProj k D true =
      LowFull.wrongProj k D true := by
    simp only [LowFull.wrongProj, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same,
      mul_one]
  exact LC.projector_test_norm_of_error (LC.refEmb S) hA hB
    (hP θ) (LC.basisInput_norm S true)
    (LowFull.wrongProj k D true) hQ hQQ (LowFull.ideal_wrong_zero S true hA hB)

/-- The all-perturbations hypothesis specializes to the unperturbed family. -/
theorem signed_wrong_mass
    (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
    [NeZero D] {p ε : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hP : TC.ErrLEOnFam2 P S p ε) (θ : LC.Theta2 k) :
    ∑ ω, ‖(signedControl P k 0 *ᵥ corrected S p P true θ) ω‖ ^ 2 ≤ ε :=
  signed_wrong_mass_of_errOn P S hp (hP.toZero.fam2_errOn hp) θ

end
end Indefinite.LApp.Haar.Full
