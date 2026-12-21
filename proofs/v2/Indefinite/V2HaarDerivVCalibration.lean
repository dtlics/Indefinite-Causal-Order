import Indefinite.LAppDerivV
import Indefinite.V2HaarSampled

/-!
# Calibration for the sampled V derivative

At a fixed sample the scalar-normalized weight acts on the single current input.
Pulling the entire centered matrix through op1 reduces centering to calib_U.
The operator norm is bounded using the number of nonidentity Paulis.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Sampled

noncomputable section

variable {k D : ℕ}

/-- The centered local factor `N⁻¹ ∑_{H ≠ I} 𝒰_t(Hᵀ) Hᵀ - κ P_{u_t}` at a `B` slot `t`
for an inverse computed from earlier samples. -/
def transCalibDiffRef (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (θ_val : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    CMatrix (LC.Ref k × TC.Env P.L (LC.Lab2 k ⊕ LC.Lab2 k)) :=
  let ℛ := uvRefEnvRegs P.L k
  (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
      transURef P (uvRefDataLens k) TC.Lens.Lawful.whole.fst.snd des θ_val t r (LC.pauli H)ᵀ *
        ℛ.op1 (.slotIn t) (LC.pauli H)ᵀ -
    (1 - (4 ^ k : ℂ)⁻¹) • ℛ.op1 (.slotIn t) 1

private def calibDiff {L : ℕ} (des : Design (TC.Dat k)) (pat : Fin L → Bool)
    (a : ℝ) (t : Fin L) (r : SampleSeq L des) : CMatrix (TC.Dat k) :=
  (4 ^ k : ℂ)⁻¹ • ∑ H ∈ Finset.univ.erase (0 : LC.PIdx k),
    Ui des pat a t r (LC.pauli H)ᵀ * (LC.pauli H)ᵀ -
  (1 - (4 ^ k : ℂ)⁻¹) • (1 : CMatrix (TC.Dat k))

private theorem transCalibDiffRef_eq (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    transCalibDiffRef P des a t r =
      (uvRefEnvRegs P.L k).op1 (.slotIn t) (calibDiff des P.pattern a t r) := by
  simp only [transCalibDiffRef, calibDiff, transURef, uvRefEnvRegs, TC.Regs.op1_sub,
    TC.Regs.op1_smul, TC.Regs.op1_sum, TC.Regs.op1_mul]

/-- The sampled local difference is centered for every matrix sample, including a reset. -/
theorem avAt_transCalibDiffRef (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) (a : ℝ) (t : Fin P.L) (r : SampleSeq P.L des) :
    (uvRefEnvRegs P.L k).avAt (.slotIn t) (transCalibDiffRef P des a t r) = 0 := by
  have h : avg (calibDiff des P.pattern a t r) = 0 := by
    rw [calibDiff, avg_sub, avg_smul, avg_sum, calib_U, avg_smul_one, sub_self]
  rw [transCalibDiffRef_eq, TC.Regs.avAt_op1, ← avg_bits_eq, h, zero_smul]

/-- Uniform norm bound on the centered sampled factor. -/
theorem norm_transCalibDiffRef_le (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
    (des : Design (TC.Dat k)) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hk : 2 ≤ k) (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8)
    (t : Fin P.L) (r : SampleSeq P.L des) :
    ‖transCalibDiffRef P des HP.a t r‖ ≤ 10 := by
  rw [transCalibDiffRef_eq]
  refine (LAppBellWordsAux.norm_op1_le _ _ _).trans ?_
  let F := fun H : LC.PIdx k => Ui des P.pattern HP.a t r (LC.pauli H)ᵀ * (LC.pauli H)ᵀ
  let I := Finset.univ.erase (0 : LC.PIdx k)
  have hf : ∀ H, ‖F H‖ ≤ 8 := fun H => by
    have hP : ‖(LC.pauli H)ᵀ‖ ≤ 1 := by
      have hsq : ((LC.pauli H)ᵀ)ᴴ * (LC.pauli H)ᵀ ≤
          (((1 : ℝ) ^ 2 : ℝ) : ℂ) • (1 : CMatrix (TC.Dat k)) := by
        rw [one_pow, Complex.ofReal_one, one_smul, (LC.pauli_transpose_isHermitian H).eq,
          ← Matrix.transpose_mul, LC.pauli_mul_self, Matrix.transpose_one]
      exact TC.norm_le_of_gram (c := 1) zero_le_one hsq
    have hU := norm_Ui_le_eight des P.pattern HP hk hL hlam t r (LC.pauli H)ᵀ
    have hU' : ‖Ui des P.pattern HP.a t r (LC.pauli H)ᵀ‖ ≤ 8 := hU.trans (by linarith)
    exact (norm_mul_le _ _).trans ((mul_le_mul hU' hP (norm_nonneg _) (by norm_num)).trans_eq
      (mul_one _))
  have hcard : (I.card : ℝ) ≤ 4 ^ k := by
    have h := Finset.card_le_univ I
    rw [LC.card_pidx] at h
    exact_mod_cast h
  have hs : ‖∑ H ∈ I, F H‖ ≤ (4 : ℝ) ^ k * 8 := by
    calc ‖∑ H ∈ I, F H‖ ≤ ∑ H ∈ I, ‖F H‖ := norm_sum_le _ _
      _ ≤ ∑ _H ∈ I, (8 : ℝ) := Finset.sum_le_sum fun H _ => hf H
      _ ≤ (4 : ℝ) ^ k * 8 := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
  have hfirst : ‖(4 ^ k : ℂ)⁻¹ • ∑ H ∈ I, F H‖ ≤ 8 := by
    rw [norm_smul, norm_inv, show (4 ^ k : ℂ) = ((4 ^ k : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ((4 : ℝ) ^ k)⁻¹)).trans_eq
      (inv_mul_cancel_left₀ (by positivity) _)

  have h4k_ge : (16 : ℝ) ≤ (4 : ℝ) ^ k := by
    calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      _ ≤ (4 : ℝ) ^ k := by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 4) hk
  have hκ_le : ‖(1 - (4 ^ k : ℂ)⁻¹)‖ ≤ 1 := by
    have h1 : 1 - (4 ^ k : ℂ)⁻¹ = ((1 - (4 ^ k : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, Complex.norm_of_nonneg (by
      have : (4 ^ k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith)]
    have : (0 : ℝ) ≤ (4 ^ k : ℝ)⁻¹ := by positivity
    linarith

  have hsecond : ‖(1 - (4 ^ k : ℂ)⁻¹) • (1 : CMatrix (TC.Dat k))‖ ≤ 1 := by
    rw [norm_smul]
    have hI : ‖(1 : CMatrix (TC.Dat k))‖ ≤ 1 := TC.norm_one_le
    exact (mul_le_mul hκ_le hI (norm_nonneg _) zero_le_one).trans_eq (mul_one _)
  unfold calibDiff
  exact (norm_sub_le _ _).trans ((add_le_add hfirst hsecond).trans (by norm_num))

end

end Indefinite.LApp.Sampled
