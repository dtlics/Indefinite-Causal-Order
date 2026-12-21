import Indefinite.V2HaarAlign
import Indefinite.V2HaarCompressCook
import Indefinite.LAppCalibration

/-!
# The two Bell tests in the continuous record

The operators used in the seven coefficients have the Pauli expansions of
the manuscript. All formulas hold branch by branch, including reset samples.
The expansion for the input omits the identity, while the middle pair keeps it.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder Matrix
open Matrix QIT

namespace Indefinite.LApp.Haar

open LC Weights

noncomputable section

variable {k L D : ℕ}

section Slots

variable (pat : Fin L → Bool) (a : ℝ) (b : Fin L → Bool) (x : Draws k L)

theorem opU_record (i : Fin L) (Q : CMatrix (TC.Dat k)) :
    opU (weights b (inputs pat a b x)) i Q =
      (wtEnvRegs L k).op1 (.slotIn i) (calibU (uFilt pat a b x i) Q) := by
  simp only [opU, weights, inputs, normU, calibU, TC.Regs.op1_smul, TC.Regs.op1_mul,
    Matrix.smul_mul, Matrix.one_mul]

theorem opD_record (i : Fin L) (Q : CMatrix (TC.Dat k)) :
    opD (weights b (inputs pat a b x)) i Q =
      (wtEnvRegs L k).op1 (.slotOut i) (calibD (filterInv pat a b x .v i) Q) :=
  rfl

theorem jRef_record (i : Fin L) :
    jRef (weights b (inputs pat a b x)) i =
      sampleJ (wtRefEnvRegs L k) .ref (.slotIn i) (uFilt pat a b x i) := by
  rw [sampleJ_eq _ (by simp)]
  simp only [jRef, weights, inputs, normU, TC.Regs.bellAt, TC.Regs.op2_sub,
    TC.Regs.op2_smul, wtRefEnvRegs_op1_slotIn, Matrix.smul_mul, Matrix.one_mul,
    envToRefEnv_smul]

theorem ePair_record (s t : Fin L) :
    ePair (weights b (inputs pat a b x)) s t =
      sampleE (wtEnvRegs L k) (.slotOut s) (.slotOut t) (filterInv pat a b x .v s) :=
  rfl

/-- Input Bell test on the reference, using the same local map as the variations. -/
theorem jRef_pauli (i : Fin L) :
    let z := weights b (inputs pat a b x)
    jRef z i = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (wtRefEnvRegs L k).op1 .ref (pauli H) * envToRefEnv (opU z i (pauli H)ᵀ) := by
  dsimp only
  rw [jRef_record, sampleJ_eq_pauli_sum _ (by simp)]
  simp only [wtRefEnvRegs_op1_slotIn, opU_record]

/-- Middle Bell test on distinct slots. The filter belongs to the first slot. -/
theorem ePair_pauli {s t : Fin L} (hst : s ≠ t) :
    let z := weights b (inputs pat a b x)
    ePair z s t = (4 ^ k : ℂ)⁻¹ • ∑ M : PIdx k,
      opD z s (pauli M) * (wtEnvRegs L k).op1 (.slotOut t) (pauli M)ᵀ := by
  dsimp only
  rw [ePair_record, sampleE_eq_pauli_sum _ (by simpa using hst)]
  simp only [opD_record]

/-- Tracing out the input wire gives precisely the coefficient κ on that
register's presence projector. This includes the B slots. -/
theorem opU_calibration (i : Fin L) :
    let z := weights b (inputs pat a b x)
    (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      wtAvAt (wtEnvRegs L k) (.slotIn i)
        (opU z i (pauli H)ᵀ * (wtEnvRegs L k).op1 (.slotIn i) (pauli H)ᵀ) =
      (1 - (4 ^ k : ℂ)⁻¹) • (wtEnvRegs L k).op1 (.slotIn i) 1 := by
  dsimp only
  simp only [opU_record, ← TC.Regs.op1_mul, wtAvAt_op1, ← avg_bits_eq]
  rw [← Finset.sum_smul, smul_smul, calibU_calib (uFilt_posDef pat a b x i)]

/-- Tracing out the pooled output wire gives the presence projector with unit weight. -/
theorem opD_calibration (i : Fin L) :
    let z := weights b (inputs pat a b x)
    (4 ^ k : ℂ)⁻¹ • ∑ M : PIdx k,
      wtAvAt (wtEnvRegs L k) (.slotOut i)
        (opD z i (pauli M) * (wtEnvRegs L k).op1 (.slotOut i) (pauli M)) =
      (wtEnvRegs L k).op1 (.slotOut i) 1 := by
  dsimp only
  simp only [opD_record, ← TC.Regs.op1_mul, wtAvAt_op1, ← avg_bits_eq]
  rw [← Finset.sum_smul, smul_smul, calibD_calib (filterInv_posDef pat a b x .v i), one_smul]

end Slots

section Output

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (a : ℝ) (b : Fin P.L → Bool) (x : Draws k P.L)

theorem jOut_record (i : Fin P.L) :
    jOut P S (weights b (inputs P.pattern a b x)) i =
      sampleJ (wtOutRegs P S) .out (.slotIn i) (uFilt P.pattern a b x i) := by
  rw [sampleJ_eq _ (by simp)]
  simp only [jOut, weights, inputs, normU, TC.Regs.bellAt, TC.Regs.op2_sub,
    TC.Regs.op2_smul, wtOutRegs_op1_of_ne_out P S
      (show (TC.Addr.slotIn i : TC.Addr P.L) ≠ .out by simp),
    wtRefEnvRegs_op1_slotIn, Matrix.smul_mul, Matrix.one_mul, envToRefEnv_smul, lift_smul]

/-- Input Bell test on the output register, with the same input filter. -/
theorem jOut_pauli (i : Fin P.L) :
    let z := weights b (inputs P.pattern a b x)
    jOut P S z i = (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : PIdx k),
      (wtOutRegs P S).op1 .out (pauli H) * lift P (envToRefEnv (opU z i (pauli H)ᵀ)) := by
  dsimp only
  rw [jOut_record, sampleJ_eq_pauli_sum _ (by simp)]
  simp only [wtOutRegs_op1_of_ne_out P S
      (show (TC.Addr.slotIn i : TC.Addr P.L) ≠ .out by simp),
    wtRefEnvRegs_op1_slotIn, opU_record]

end Output

end

end Indefinite.LApp.Haar
