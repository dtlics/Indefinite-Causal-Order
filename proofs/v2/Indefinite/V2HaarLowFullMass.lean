import Indefinite.V2HaarLowFullDefs
import Indefinite.TCRegimeLow

/-!
# Incorrect returned control on a path-zero input

On a fixed input order every ideal branch preserves the control exactly.
The projector test for normalized trace distance therefore bounds the
probability of the opposite returned control by the simulation error.
The full correction acts only on the target and preserves this probability.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ}

/-- The pure input used in the low test has both matrix indices on path zero. -/
theorem basisInput_path_zero (S : TC.Sectors k D) (π : Bool)
    (i j : (Fin 2 × Fin D) × LC.Ref k)
    (h : ¬ (∃ h u, i.1.2 = S.lvl TC.Path.zero h u) ∨
         ¬ (∃ h u, j.1.2 = S.lvl TC.Path.zero h u)) :
    (LC.LCScoreAux.pureVecOfNorm (LC.basisInput_norm S π)).state.matrix i j = 0 := by
  have hz (x : (Fin 2 × Fin D) × LC.Ref k)
      (hx : ¬ ∃ h u, x.1.2 = S.lvl TC.Path.zero h u) : LC.basisInput S π x = 0 := by
    rcases x with ⟨⟨C, x⟩, c, r⟩
    rw [LC.basisInput_apply]
    split_ifs
    · rw [LC.targetVec_apply, if_neg]
      exact fun he => hx ⟨r.2, r.1, he⟩
    · rfl
  change LC.basisInput S π i * star (LC.basisInput S π j) = 0
  rcases h with hi | hj
  · rw [hz i hi, zero_mul]
  · rw [hz j hj, star_zero, mul_zero]

private theorem wrong_hermitian (k D : ℕ) (π : Bool) :
    (wrongProj k D π).IsHermitian := by
  change (wrongProj k D π)ᴴ = wrongProj k D π
  simp [wrongProj, Matrix.conjTranspose_kronecker]

private theorem wrong_idem (k D : ℕ) (π : Bool) :
    wrongProj k D π * wrongProj k D π = wrongProj k D π := by
  simp only [wrongProj, ← Matrix.mul_kronecker_mul, Matrix.single_mul_single_same, mul_one]

/-- No ideal Kraus branch changes the control, for either order and arbitrary boxes. -/
theorem ideal_wrong_zero {LA LB : Type} [Fintype LA] [DecidableEq LA] [Fintype LB]
    [DecidableEq LB] {VA : Matrix (Fin D × LA) (Fin D) ℂ}
    {VB : Matrix (Fin D × LB) (Fin D) ℂ} (S : TC.Sectors k D) (π : Bool)
    (hA : VAᴴ * VA = 1) (hB : VBᴴ * VB = 1) :
    (wrongProj k D π * LC.idealOut hA hB (LC.basisInput S π)).trace = 0 := by
  have hne : LC.orderCtrl (!π) ≠ LC.orderCtrl π := by cases π <;> decide
  rw [LC.ideal_expect]
  refine Finset.sum_eq_zero fun ab _ => ?_
  have hv : wrongProj k D π *ᵥ LC.idealBranch VA VB (LC.basisInput S π) ab = 0 := by
    funext z
    refine Finset.sum_eq_zero ?_
    rintro ⟨⟨C, y⟩, c, j, h'⟩ _
    by_cases hc : C = LC.orderCtrl (!π)
    · rw [LC.LCScoreAux.idealBranch_basisInput_apply,
        if_neg (fun ht => hne (hc.symm.trans ht.1)), mul_zero]
    · simp [wrongProj, Matrix.kroneckerMap_apply, Ne.symm hc]
  rw [hv, dotProduct_zero]

variable {S : TC.Sectors k D} {pA ηA pB ηB r ε : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}
  (T : TC.LowTest2 S pA ηA pB ηB r P π)

/-- The full target correction leaves the wrong-control probability unchanged. -/
theorem wrong_mass_eq (θ : LC.Theta1 k (TC.Dat k)) :
    (∑ ω, ‖wrongVec T θ ω‖ ^ 2) =
    ∑ ω, ‖(LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))
      (wrongProj k D π) *ᵥ T.v θ) ω‖ ^ 2 := by
  let Q := LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (wrongProj k D π)
  let U := LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (lowCorr S π θ)
  have hcomm : Q * Uᴴ = Uᴴ * Q := by
    simp only [Q, U, LC.outRefOp_conjTranspose, LC.outRefOp_mul, wrongProj, lowCorr,
      lowCorrOut, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp
      (LC.LCErrorTestsAux.outRefOp_mem_unitaryGroup P (lowCorr_unitary S π θ))
  have hs : wrongVec T θ = Uᴴ *ᵥ (Q *ᵥ T.v θ) := by
    change Q *ᵥ (Uᴴ *ᵥ T.v θ) = _
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]
  rw [hs]
  exact LC.LCResponseAAux.sum_normSq_mulVec_of_isometry hU _

variable (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
  (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
  (hr : r ∈ Set.Icc (0 : ℝ) 1)
  (hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S pA ηA pB ηB r ε)

include hpA hηA hpB hηB hr hP in
/-- On each hidden-gate realization, the wrong-control mass is at most ε.
Only the trace-distance guarantee on path-zero inputs enters the proof. -/
theorem wrong_mass_le (θ : LC.Theta1 k (TC.Dat k)) :
    ∑ ω, ‖wrongVec T θ ω‖ ^ 2 ≤ ε := by
  have htd := hP hpA hηA hpB hηB hr θ (LC.Ref k)
    (LC.LCScoreAux.pureVecOfNorm (LC.basisInput_norm S π)).state (basisInput_path_zero S π)
  have h := LC.projector_norm_le_of_td (ψ := LC.basisInput S π)
    (LC.boxA1_iso S hpA hηA θ) (LC.boxB1_iso S hpB hηB hr θ)
    (LC.LCScoreAux.pureVecOfNorm (LC.basisInput_norm S π)).state rfl htd
    (wrongProj k D π) (wrong_hermitian k D π) (wrong_idem k D π)
  rw [ideal_wrong_zero, Complex.zero_re, add_zero] at h
  rw [wrong_mass_eq]
  exact h

include hpA hηA hpB hηB hr hP in
theorem wrong_integral_le :
    (∫ θ, ∑ ω, ‖wrongVec T θ ω‖ ^ 2 ∂LC.mu1 k (TC.Dat k)) ≤ ε := by
  have hi := LC.integrable_compact_of_continuous (LC.mu1 k (TC.Dat k))
    (LC.LCResponseAux.continuous_sum_normSq (continuous_wrongVector T))
  exact (integral_mono hi (integrable_const ε)
    (wrong_mass_le T hpA hηA hpB hηB hr hP)).trans_eq (by simp)

include hpA hηA hpB hηB hr hP in
theorem wrong_L2_le :
    LC.L2 (LC.mu1 k (TC.Dat k)) (wrongVec T) ≤ Real.sqrt ε :=
  Real.sqrt_le_sqrt (wrong_integral_le T hpA hηA hpB hηB hr hP)

/-- The specialization used for equal budgets in Lemma 16. -/
theorem wrong_L2_le_equal {b : ℝ}
    (T : TC.LowTest S (lowConsts9.δ / b) (lowConsts9.γ / b) P π) (hb : 1 ≤ b)
    (hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S (lowConsts9.δ / b) (lowConsts9.γ / b)
      (lowConsts9.δ / b) (lowConsts9.γ / b) 1 ε) :
    LC.L2 (LC.mu1 k (TC.Dat k)) (wrongVec T) ≤ Real.sqrt ε := by
  have hb' : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have hp : lowConsts9.δ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos lowConsts9.δ_pos hb').le, (div_le_one hb').mpr (lowConsts9.δ_le_one.trans hb)⟩
  have hη : lowConsts9.γ / b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos lowConsts9.γ_pos hb').le, (div_le_one hb').mpr (lowConsts9.γ_le_one.trans hb)⟩
  exact wrong_L2_le T hp hη hp hη ⟨zero_le_one, le_rfl⟩ hP

end
end Indefinite.LApp.LowFull
