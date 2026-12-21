import Indefinite.V2HaarCompressBase
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
The measured directions determine the three lists by polynomial operations.
A reset may introduce a discontinuity at the threshold. The accepted region
is closed in the Loewner order, and the totalized matrix inverse is Borel
by the determinant and adjugate formula. Consequently all record inputs are
measurable, even at the threshold and on draws outside the unit spheres.
-/

set_option autoImplicit false
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {k L : ℕ} (pat : Fin L → Bool) (a : ℝ) (b : Fin L → Bool)

private theorem continuous_shadow :
    Continuous (shadow : (TC.Dat k → ℂ) → CMatrix (TC.Dat k)) := by
  unfold shadow
  exact ((continuous_id.matrix_vecMulVec continuous_id.star).const_smul _).sub continuous_const

theorem continuous_contribution (ℓ : SampleList) (j : Fin L) :
    Continuous fun x : Draws k L => contribution pat b x ℓ j := by
  cases ℓ <;> cases hb : b j <;> cases hp : pat j <;>
    simp only [contribution, hb, hp, Bool.false_eq_true, ↓reduceIte] <;>
    first
    | exact continuous_const
    | exact continuous_shadow.comp (continuous_apply _)
    | exact continuous_shadow.comp (continuous_apply _).star

theorem continuous_partialSum (ℓ : SampleList) (t : ℕ) :
    Continuous fun x : Draws k L => partialSum pat b x ℓ t :=
  continuous_finsetSum _ fun j _ => continuous_contribution pat b ℓ j

private theorem measurable_matrixInverse :
    Measurable fun M : CMatrix (TC.Dat k) => M⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

theorem measurable_filterInv (ℓ : SampleList) (t : ℕ) :
    Measurable fun x : Draws k L => filterInv pat a b x ℓ t := by
  letI : OrderClosedTopology (CMatrix (TC.Dat k)) :=
    ⟨isClosed_le_of_isClosed_nonneg (CStarAlgebra.isClosed_nonneg (A := CMatrix (TC.Dat k)))⟩
  have h : Continuous fun x : Draws k L =>
      1 + (a : ℂ) • partialSum pat b x ℓ t :=
    continuous_const.add ((continuous_partialSum pat b ℓ t).const_smul _)
  unfold filterInv
  exact Measurable.ite (isClosed_le continuous_const h).measurableSet
    (measurable_matrixInverse.comp h.measurable) measurable_const

private theorem continuous_re_avg :
    Continuous fun M : CMatrix (TC.Dat k) => (avg M).re :=
  Complex.continuous_re.comp (continuous_id.matrix_trace.div_const _)

private theorem measurable_calibScalar :
    Measurable (calibScalar (k := k)) := by
  have h : Continuous (calibDenom (k := k)) :=
    (continuous_re_avg.pow 2).sub ((continuous_re_avg.comp (continuous_id.pow 2)).div_const _)
  exact measurable_const.div h.measurable

private theorem measurable_normWeight :
    Measurable (normWeight (k := k)) :=
  (Complex.continuous_ofReal.comp continuous_re_avg).measurable.inv.smul measurable_id

/-- Borel measurability of the two separately calibrated input lists and the
common trace-normalized output list, for any fixed record mask. -/
theorem measurable_inputs :
    Measurable (inputs (k := k) pat a b) := by
  have hu : ∀ i, Measurable fun x : Draws k L => uFilt pat a b x i :=
    fun i => measurable_filterInv pat a b (uList (pat i)) i
  exact measurable_id.prodMk ((measurable_pi_lambda _ hu).prodMk
    ((measurable_pi_lambda _ fun i => measurable_calibScalar.comp (hu i)).prodMk
      (measurable_pi_lambda _ fun i =>
        measurable_normWeight.comp (measurable_filterInv pat a b .v i))))

end

end Indefinite.LApp.Haar
