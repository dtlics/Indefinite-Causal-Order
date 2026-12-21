import Indefinite.V2QualifiedUB

/-!
# Lemma 11 for every positive port count

The operator inequality for the squared remainder is uniform even when
`N < d²`. Taking its norm gives a quadratic bound and hence the sum of
second moments in the manuscript for one and the same trace-one ensemble.
-/

set_option autoImplicit false

open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator
open Matrix

namespace Indefinite

/-- A quadratic bound for the remainder, without a lower bound on N relative to d². -/
theorem UB.norm_expect_Zop_sq_uniform (d N' : ℕ) [NeZero d] :
    ‖(UB.middleData d N').expect (UB.Zop d N' ^ 2)‖ ≤ (60 * UB.aB d N') ^ 2 := by
  refine UB.UBCenteredAux.norm_le_of_posSemidef_le (sq_nonneg _) ?_ UB.expect_Zop_sq_le_sq
  have hsq : UB.Zop d N' ^ 2 = (UB.Zop d N')ᴴ * UB.Zop d N' := by
    rw [sq, UB.Zop_isHermitian.eq]
  rw [hsq]
  exact (UB.middleData d N').expect_posSemidef (Matrix.posSemidef_conjTranspose_mul_self _)

/-- Lemma 11, including both absolute moments and the joint second-moment bound.
Here `N = N' + 1` and the same trace-one moment matrix defines both the Gram
operator and the expectation throughout. -/
theorem V2.wishart_traceOne_clipped_moments_uniform (d N' : ℕ) [NeZero d] :
    let P := V2.traceOneMiddleData d N'
    let L := P.gram - 1
    let L₀ := cfc TC.clip L
    let D := L₀ - P.expect L₀ ⊗ₖ (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ)
    let Z := cfc TC.pf L * cfc TC.pf D - 1
    let aB := UB.aB d N'
    P.expect D = 0 ∧
      Commute D L ∧
      ‖D‖ ≤ 1 / 4 ∧
      ‖P.expect (cfc (fun x : ℝ => |x| ^ 2) L)‖ ≤ 25 / 3 * aB ^ 2 ∧
      ‖P.expect (cfc (fun x : ℝ => |x| ^ 3) L)‖ ≤ 1000 / 3 * aB ^ 3 ∧
      ‖P.expect (D ^ 2)‖ + ‖P.expect (Z ^ 2)‖ ≤ (25 / 3 + 3600) * aB ^ 2 ∧
      ‖P.expect Z‖ ≤ 16000 / 9 * aB ^ 3 := by
  dsimp only
  rw [V2.traceOneMiddleData_eq_middleData d N']
  have hL : (UB.middleData d N').gram - 1 = UB.Lop d N' := rfl
  have hL0 : cfc TC.clip (UB.Lop d N') = UB.L0 d N' := rfl
  have hD : UB.L0 d N' - (UB.middleData d N').expect (UB.L0 d N') ⊗ₖ
      (1 : Matrix (Fin (N' + 1) → Fin d) (Fin (N' + 1) → Fin d) ℂ) = UB.Dop d N' := by
    rw [UB.expect_L0_eq, Matrix.smul_kronecker, Matrix.one_kronecker_one, UB.Dop_eq_L0_sub]
  have hZ : cfc TC.pf (UB.Lop d N') * cfc TC.pf (UB.Dop d N') - 1 = UB.Zop d N' := by
    rw [← UB.sqrtGram_eq_cfc_pf, ← UB.one_add_Zop, add_sub_cancel_left]
  rw [hL, hL0, hD, hZ]
  refine ⟨UB.expect_Dop, UB.commute_Dop_Lop, UB.norm_Dop_le, ?_,
    UB.norm_expect_L_cube_le, ?_, UB.upper_centered_Z⟩
  · simp only [sq_abs, ← UB.Lop_sq_eq_cfc]
    exact UB.norm_expect_L_sq_le
  · refine (add_le_add UB.norm_expect_Dop_sq_le (UB.norm_expect_Zop_sq_uniform d N')).trans_eq ?_
    ring

namespace V2

open MeasureTheory

variable (d : ℕ) [NeZero d]

/-- The density with respect to Euclidean volume in the orthonormal slice coordinates. -/
noncomputable def traceOneDensity (z : SliceCoord d) : ℝ :=
  (Zslice d)⁻¹ * traceOneWeight d z

/-- A single draw from the trace-one ensemble used for all N tensor factors. -/
noncomputable def traceOneLaw : Measure (SliceCoord d) :=
  volume.withDensity (fun z => ENNReal.ofReal (traceOneDensity d z))

private theorem sliceCoordMap_continuous : Continuous (sliceCoordMap d) :=
  continuous_const.add (tracelessIso d).continuous

private theorem traceOnePosDef_measurable : MeasurableSet (traceOnePosDef d) :=
  (UB.measurableSet_posCone d).preimage (sliceCoordMap_continuous d).measurable

theorem traceOneDensity_nonneg (z : SliceCoord d) : 0 ≤ traceOneDensity d z := by
  apply mul_nonneg (inv_nonneg.mpr (Zslice_pos d).le)
  rw [traceOneWeight_eq_posDef_indicator]
  by_cases hz : z ∈ traceOnePosDef d
  · rw [Set.indicator_of_mem hz]
    exact pow_nonneg (UB.detR_pos (x := sliceCoordMap d z) hz).le _
  · rw [Set.indicator_of_notMem hz]

theorem traceOneDensity_measurable : Measurable (traceOneDensity d) := by
  have h : Measurable (traceOneWeight d) := by
    rw [show traceOneWeight d = _ from funext (traceOneWeight_eq_posDef_indicator d)]
    exact ((UB.continuous_detR.comp (sliceCoordMap_continuous d)).pow _).measurable.indicator
      (traceOnePosDef_measurable d)
  exact measurable_const.mul h

/-- The Hilbert–Schmidt density has unit mass. -/
theorem traceOneLaw_isProbabilityMeasure : IsProbabilityMeasure (traceOneLaw d) := by
  have hw : Integrable (traceOneWeight d) := by
    by_contra h
    exact (Zslice_pos d).ne' (integral_undef h)
  have hρ : Integrable (traceOneDensity d) := hw.const_mul (Zslice d)⁻¹
  constructor
  rw [traceOneLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hρ (ae_of_all _ (traceOneDensity_nonneg d))]
  unfold traceOneDensity
  rw [integral_const_mul]
  change ENNReal.ofReal ((Zslice d)⁻¹ * Zslice d) = 1
  rw [inv_mul_cancel₀ (Zslice_pos d).ne', ENNReal.ofReal_one]

/-- Draws are positive definite and trace one almost surely. -/
theorem traceOneLaw_support :
    ∀ᵐ z ∂traceOneLaw d, (sliceMat d z).PosDef ∧ (sliceMat d z).trace = 1 := by
  have hpos : ∀ᵐ z ∂traceOneLaw d, z ∈ traceOnePosDef d := by
    rw [ae_iff]
    change traceOneLaw d (traceOnePosDef d)ᶜ = 0
    rw [traceOneLaw, withDensity_apply _ (traceOnePosDef_measurable d).compl,
      setLIntegral_eq_zero_iff (traceOnePosDef_measurable d).compl
        (traceOneDensity_measurable d).ennreal_ofReal]
    refine ae_of_all _ fun z hz => ?_
    have hnot : z ∉ traceOnePosDef d := hz
    rw [traceOneDensity, traceOneWeight_eq_posDef_indicator, Set.indicator_of_notMem hnot,
      mul_zero, ENNReal.ofReal_zero]
  exact hpos.mono fun z hz => ⟨hz, trace_sliceMat z⟩

/-- The normalized slice integral computes expectation under the probability law. -/
theorem traceOneLaw_integral (G : Matrix (Fin d) (Fin d) ℂ → ℂ) :
    (∫ z, G (sliceMat d z) ∂traceOneLaw d) = traceOneExp d G := by
  rw [traceOneLaw, integral_withDensity_eq_integral_toReal_smul
    (traceOneDensity_measurable d).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    traceOneExp, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (traceOneDensity_nonneg d z), traceOneDensity, smul_smul]

/-- Every tensor moment entry is integrable, including for the empty tensor. -/
theorem traceOneLaw_tpow_integrable (k : ℕ) (x y : Fin k → Fin d) :
    Integrable (fun z => UB.tpow k (sliceMat d z) x y) (traceOneLaw d) := by
  letI := traceOneLaw_isProbabilityMeasure d
  have hc : Continuous (fun z => UB.tpow k (sliceMat d z) x y) := by
    simp only [UB.tpow_apply]
    exact continuous_finsetProd _ fun s _ =>
      (UB.continuous_hermCoord.comp (sliceCoordMap_continuous d)).matrix_elem (x s) (y s)
  refine Integrable.of_bound hc.aestronglyMeasurable 1 ?_
  refine (traceOneLaw_support d).mono fun z hz => ?_
  have h := UB.norm_tpow_tau_apply_le (z := sliceCoordMap d z) hz.1 x y
  rw [UB.tau, trR_sliceCoordMap, inv_one, one_smul] at h
  exact h

/-- The implemented program matrix equals the tensor moment of a single draw. -/
theorem traceOneLaw_moments (k : ℕ) (x y : Fin k → Fin d) :
    UB.sigmaW d k x y = ∫ z, UB.tpow k (sliceMat d z) x y ∂traceOneLaw d := by
  rw [wishart_traceOne_moments_eq, traceOneSigma, Matrix.of_apply]
  exact (traceOneLaw_integral d (fun M => UB.tpow k M x y)).symm

/-- Both program states use moments of the same law. Removing any one port
from the original state yields exactly the state used for the remaining ports. -/
theorem traceOneLaw_program (N' : ℕ) :
    let P := traceOneMiddleData d N'
    (∀ x y, P.sigma x y =
      ∫ z, UB.tpow (N' + 1) (sliceMat d z) x y ∂traceOneLaw d) ∧
    (∀ x y, P.sigma' x y =
      ∫ z, UB.tpow N' (sliceMat d z) x y ∂traceOneLaw d) ∧
    (∀ s : Fin (N' + 1), UB.partialTraceSlot s P.sigma = P.sigma') := by
  dsimp only
  rw [traceOneMiddleData_eq_middleData, UB.middleData_sigma, UB.middleData_sigma']
  exact ⟨traceOneLaw_moments d (N' + 1), traceOneLaw_moments d N', UB.sigmaW_marginal d⟩

end V2

end Indefinite
