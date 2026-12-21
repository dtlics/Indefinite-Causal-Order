import Indefinite.V2HaarLowFullSignedNorm
import Indefinite.V2HaarLowFullInstance

/-!
# Inserting parity in the full path-zero test

The correction and generator retain both returned-control sectors.
Cauchy–Schwarz against the full tested vector absorbs the Z-parity
defect before rescaling the centered test.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Kronecker
open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull
noncomputable section

variable {k D : ℕ} {S : TC.Sectors k D} {pA ηA pB ηB r : ℝ}
  {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)} {π : Bool}

/-- The cost of inserting parity under the path-zero error hypothesis. -/
theorem sigma_insert_of_pathZero
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : TC.LowTest2 S pA ηA pB ηB r P π) {ε : ℝ}
    (hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S pA ηA pB ηB r ε) :
    |signedMean T - mean T| ≤ 2 * Real.sqrt ε * normM T := by
  let Sop : CMatrix (LC.OmegaOut P (LC.Ref k) (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k))) :=
    LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (LC.parityZ S)
  have hSh : Sopᴴ = Sop := by
    change (LC.outRefOp P (LC.Lab1 k (TC.Dat k)) (LC.Lab1 k (TC.Dat k)) (LC.parityZ S))ᴴ = _
    rw [LC.outRefOp_conjTranspose, (LC.parityZ_isHermitian S).eq]
  have hMw : Continuous fun θ => Mtest T θ *ᵥ w T θ :=
    (continuous_Mtest T).matrix_mulVec (continuous_w T)
  have hc1 : Continuous fun θ => (star (w T θ) ⬝ᵥ ((Sop * Mtest T θ) *ᵥ w T θ)).re :=
    Complex.continuous_re.comp
      ((continuous_w T).star.dotProduct
        ((continuous_const.matrix_mul (continuous_Mtest T)).matrix_mulVec (continuous_w T)))
  have hc2 : Continuous fun θ => (star (w T θ) ⬝ᵥ (Mtest T θ *ᵥ w T θ)).re :=
    Complex.continuous_re.comp ((continuous_w T).star.dotProduct hMw)
  have hsub : signedMean T - mean T =
      ∫ θ, (star ((Sop - 1) *ᵥ w T θ) ⬝ᵥ (Mtest T θ *ᵥ w T θ)).re ∂(LC.mu1 k (TC.Dat k)) := by
    change (∫ θ, (star (w T θ) ⬝ᵥ ((Sop * Mtest T θ) *ᵥ w T θ)).re ∂(LC.mu1 k (TC.Dat k))) -
        (∫ θ, (star (w T θ) ⬝ᵥ (Mtest T θ *ᵥ w T θ)).re ∂(LC.mu1 k (TC.Dat k))) = _
    rw [← MeasureTheory.integral_sub (LC.integrable_compact_of_continuous _ hc1)
      (LC.integrable_compact_of_continuous _ hc2)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    dsimp only
    have hH : (Sop - 1)ᴴ = Sop - 1 := by
      rw [Matrix.conjTranspose_sub, hSh, Matrix.conjTranspose_one]
    rw [← Complex.sub_re]
    congr 1
    calc star (w T θ) ⬝ᵥ ((Sop * Mtest T θ) *ᵥ w T θ) -
            star (w T θ) ⬝ᵥ (Mtest T θ *ᵥ w T θ)
        = star (w T θ) ⬝ᵥ ((Sop * Mtest T θ) *ᵥ w T θ - Mtest T θ *ᵥ w T θ) :=
            (dotProduct_sub _ _ _).symm
      _ = star (w T θ) ⬝ᵥ ((Sop - 1) *ᵥ (Mtest T θ *ᵥ w T θ)) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = star ((Sop - 1) *ᵥ w T θ) ⬝ᵥ (Mtest T θ *ᵥ w T θ) := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, hH]
  have hx : Continuous fun θ => (Sop - 1) *ᵥ w T θ :=
    continuous_const.matrix_mulVec (continuous_w T)
  rw [hsub]
  exact (abs_integral_inner_le (LC.mu1 k (TC.Dat k)) hx hMw).trans
    (mul_le_mul_of_nonneg_right (parity_defect_L2_le hpA hηA hpB hηB hr T hP)
      (LC.L2_nonneg _ _))

/-- A full, signed, centered instance at scale μ⁻¹. -/
theorem scaled_instance_of_lowTest2_of_pathZero
    (hpA : pA ∈ Set.Icc (0 : ℝ) 1) (hηA : ηA ∈ Set.Icc (0 : ℝ) 1)
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hηB : ηB ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (T : TC.LowTest2 S pA ηA pB ηB r P π) {ε μ κ B : ℝ}
    (hP : TC.PathZeroErrOnFam1 (TC.Dat k) P S pA ηA pB ηB r ε)
    (hμ : 0 < μ) (hmean : κ * μ ≤ mean T) (hnorm : normM T + T.normD ≤ B)
    (hsmall : 2 * Real.sqrt ε * B ≤ (κ / 2) * μ) :
    κ / 2 ≤ ((toCenteredTestInstance T hpA hηA hpB hηB hr).smul μ⁻¹).mean ∧
      ((toCenteredTestInstance T hpA hηA hpB hηB hr).smul μ⁻¹).normD +
        ((toCenteredTestInstance T hpA hηA hpB hηB hr).smul μ⁻¹).normM ≤ B / μ := by
  have h1 := sigma_insert_of_pathZero hpA hηA hpB hηB hr T hP
  have hD : 0 ≤ T.normD := T.normD_nonneg
  have hε : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hsig : (κ / 2) * μ ≤ signedMean T := by
    have hdiff := (abs_sub_le_iff.mp h1).2
    nlinarith
  have hμinv : 0 < μ⁻¹ := inv_pos.mpr hμ
  rw [TC.CenteredTestInstance.smul_mean, TC.CenteredTestInstance.smul_normD,
    TC.CenteredTestInstance.smul_normM, toCenteredTestInstance_mean,
    toCenteredTestInstance_normD, toCenteredTestInstance_normM,
    abs_of_pos hμinv]
  constructor
  · calc κ / 2 = μ⁻¹ * ((κ / 2) * μ) := by field_simp [hμ.ne']
      _ ≤ μ⁻¹ * signedMean T := mul_le_mul_of_nonneg_left hsig hμinv.le
  · calc μ⁻¹ * T.normD + μ⁻¹ * normM T = μ⁻¹ * (normM T + T.normD) := by ring
      _ ≤ μ⁻¹ * B := mul_le_mul_of_nonneg_left hnorm hμinv.le
      _ = B / μ := (div_eq_inv_mul B μ).symm

end
end Indefinite.LApp.LowFull
