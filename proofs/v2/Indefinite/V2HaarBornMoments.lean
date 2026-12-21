import Indefinite.V2HaarBornLaw
import Indefinite.V2ShadowMoments

/-!
# Directional moments for the continuous sampling law

For each subnormalized state, the conditional mean of the recorded quadratic
form is the input quadratic form, and its second moment is at most three
times the trace times the fourth power of the direction norm. This allows
directions chosen from a previous record. The unit-direction quartic moment
is given separately.
-/

set_option autoImplicit false

open MeasureTheory Matrix QIT
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Indefinite.LApp.Haar

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (i₀ : ι)

omit [Nonempty ι] in
private theorem column_unit : star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ Pi.single i₀ (1 : ℂ) = 1 := by
  simp [dotProduct_single]

private theorem integral_unitLaw_column {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (ι → ℂ) → E} (hf : Continuous f) :
    (∫ g, f g ∂unitLaw i₀) =
      ∫ U : LC.U ι, f ((U : CMatrix ι) *ᵥ Pi.single i₀ (1 : ℂ)) ∂LC.haar ι := by
  have hp := measurePreserving_mulVec i₀ (column_unit i₀)
  rw [← hp.map_eq]
  exact integral_map_of_stronglyMeasurable hp.measurable hf.stronglyMeasurable

variable {ρ : CMatrix ι}

theorem integral_outcomeLaw_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hρ : ρ.PosSemidef) (f : (ι → ℂ) → E) :
    (∫ g, f g ∂outcomeLaw i₀ ρ) =
      ∫ g, ((Fintype.card ι : ℝ) * (star g ⬝ᵥ (ρ *ᵥ g)).re) • f g ∂unitLaw i₀ := by
  have hm : Measurable (fun g => ENNReal.ofReal (born ρ g).re) :=
    (Complex.continuous_re.comp (continuous_born ρ)).measurable.ennreal_ofReal
  rw [outcomeLaw, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Complex.nonneg_iff.mp (born_nonneg hρ g)).1]
  simp [born, Complex.mul_re]

omit [Nonempty ι] [DecidableEq ι] in
private theorem continuous_input_quad (ρ : CMatrix ι) :
    Continuous (fun g => (Fintype.card ι : ℝ) * (star g ⬝ᵥ (ρ *ᵥ g)).re) :=
  continuous_const.mul (Complex.continuous_re.comp
    (continuous_id.star.dotProduct (continuous_const.matrix_mulVec continuous_id)))

omit [Nonempty ι] in
private theorem continuous_shadow_quad (y : ι → ℂ) :
    Continuous (fun g => (star y ⬝ᵥ (shadow g *ᵥ y)).re) :=
  Complex.continuous_re.comp (continuous_const.dotProduct
    (shadow_continuous.matrix_mulVec continuous_const))

/-- Mean in any fixed direction, without a unit norm restriction. -/
theorem outcomeLaw_shadow_quad (hρ : ρ.PosSemidef) (y : ι → ℂ) :
    (∫ g, (star y ⬝ᵥ (shadow g *ᵥ y)).re ∂outcomeLaw i₀ ρ) =
      (star y ⬝ᵥ (ρ *ᵥ y)).re := by
  rw [integral_outcomeLaw_real i₀ hρ]
  simp only [smul_eq_mul]
  refine Eq.trans (integral_unitLaw_column i₀
    ((continuous_input_quad ρ).mul (continuous_shadow_quad y))) ?_
  exact ((Design.std ι).shadow_mean_eq_haar (column_unit i₀) ρ y).symm.trans
    ((Design.std ι).shadow_mean_re ρ y)

/-- Uniform second-moment estimate, valid for any subnormalized positive state. -/
theorem outcomeLaw_shadow_second (hρ : ρ.PosSemidef) (y : ι → ℂ) :
    (∫ g, (star y ⬝ᵥ (shadow g *ᵥ y)).re ^ 2 ∂outcomeLaw i₀ ρ) ≤
      3 * (star y ⬝ᵥ y).re ^ 2 * ρ.trace.re := by
  rw [integral_outcomeLaw_real i₀ hρ]
  simp only [smul_eq_mul]
  refine le_trans (integral_unitLaw_column i₀
    ((continuous_input_quad ρ).mul ((continuous_shadow_quad y).pow 2))).le ?_
  exact ((Design.std ι).shadow_second_eq_haar (column_unit i₀) ρ y).symm.le.trans
    ((Design.std ι).shadow_second hρ y)

/-- Exact quartic overlap moment in a unit direction. -/
theorem outcomeLaw_quartic (hρ : ρ.PosSemidef) {z : ι → ℂ} (hz : star z ⬝ᵥ z = 1) :
    (∫ g, ((star z ⬝ᵥ g) * (star g ⬝ᵥ z)) ^ 2 ∂outcomeLaw i₀ ρ) =
      (2 * ρ.trace + 4 * (star z ⬝ᵥ (ρ *ᵥ z))) /
        (((Fintype.card ι : ℂ) + 1) * ((Fintype.card ι : ℂ) + 2)) := by
  rw [integral_outcomeLaw i₀ hρ]
  simp only [smul_eq_mul]
  have hc : Continuous (fun g => ((star z ⬝ᵥ g) * (star g ⬝ᵥ z)) ^ 2) :=
    ((continuous_const.dotProduct continuous_id).mul
      (continuous_id.star.dotProduct continuous_const)).pow 2
  refine Eq.trans (integral_unitLaw_column i₀ ((continuous_born ρ).mul hc)) ?_
  exact Design.quartic_moment_haar (column_unit i₀) ρ hz

end

end Indefinite.LApp.Haar
