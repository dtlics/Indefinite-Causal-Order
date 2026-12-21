import Indefinite.V2HaarPOVM
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The outcome probability measure of the Haar POVM

For a density matrix the Born weight defines a probability measure supported
on unit vectors. The random matrix stored in the record has exactly the
corresponding shadow mean for each of the two conventions.
-/

set_option autoImplicit false

open MeasureTheory Matrix QIT
open scoped Matrix ComplexOrder Matrix.Norms.L2Operator

namespace Indefinite.LApp.Haar

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] (i₀ : ι)

/-- Measurement outcome law relative to the uniform vector law. -/
def outcomeLaw (ρ : CMatrix ι) : Measure (ι → ℂ) :=
  (unitLaw i₀).withDensity fun g => ENNReal.ofReal (born ρ g).re

theorem ae_outcomeLaw (ρ : CMatrix ι) :
    ∀ᵐ g ∂outcomeLaw i₀ ρ, star g ⬝ᵥ g = 1 :=
  (withDensity_absolutelyContinuous (unitLaw i₀)
    (fun g => ENNReal.ofReal (born ρ g).re)).ae_le (ae_unitLaw i₀)

variable {ρ : CMatrix ι}

/-- Every continuous function of a direction is integrable for the uniform law,
since it can be pulled back to the compact unitary group. -/
theorem continuous_integrable_unitLaw {E : Type*} [NormedAddCommGroup E]
    {f : (ι → ℂ) → E} (hf : Continuous f) : Integrable f (unitLaw i₀) := by
  apply ((measurePreserving_column i₀).integrable_comp hf.aestronglyMeasurable).mp
  apply LC.integrable_compact_of_continuous
  have hc : Continuous (fun U : LC.U ι => (U : CMatrix ι)) := continuous_subtype_val
  exact hf.comp (continuous_pi fun i => hc.matrix_elem i i₀)

/-- The same conclusion holds with the continuous Born weight. -/
theorem continuous_integrable_outcomeLaw {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hρ : ρ.PosSemidef) {f : (ι → ℂ) → E} (hf : Continuous f) :
    Integrable f (outcomeLaw i₀ ρ) := by
  have hc : Continuous (fun g => (born ρ g).re) := Complex.continuous_re.comp (continuous_born ρ)
  rw [outcomeLaw, integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (continuous_integrable_unitLaw i₀ (hc.smul hf)).congr (ae_of_all _ fun g => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Complex.nonneg_iff.mp (born_nonneg hρ g)).1]

theorem integrable_shadow_outcomeLaw (hρ : ρ.PosSemidef) :
    Integrable shadow (outcomeLaw i₀ ρ) :=
  continuous_integrable_outcomeLaw i₀ hρ shadow_continuous

theorem integrable_shadow_conj_outcomeLaw (hρ : ρ.PosSemidef) :
    Integrable (fun g => shadow (star g)) (outcomeLaw i₀ ρ) :=
  continuous_integrable_outcomeLaw i₀ hρ (shadow_continuous.comp continuous_id.star)

theorem integral_outcomeLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Module ℂ E] [IsScalarTower ℝ ℂ E] (hρ : ρ.PosSemidef) (f : (ι → ℂ) → E) :
    (∫ g, f g ∂outcomeLaw i₀ ρ) = ∫ g, born ρ g • f g ∂unitLaw i₀ := by
  have hm : Measurable (fun g => ENNReal.ofReal (born ρ g).re) :=
    (Complex.continuous_re.comp (continuous_born ρ)).measurable.ennreal_ofReal
  rw [outcomeLaw, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  have h := Complex.nonneg_iff.mp (born_nonneg hρ g)
  have he : ((born ρ g).re : ℂ) = born ρ g :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans h.2)
  dsimp only
  rw [ENNReal.toReal_ofReal h.1, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact congrArg (fun z : ℂ => z • f g) he

/-- The mass is exactly the input trace, including for a zero or subnormalized branch. -/
theorem outcomeLaw_mass (hρ : ρ.PosSemidef) :
    outcomeLaw i₀ ρ Set.univ = ENNReal.ofReal ρ.trace.re := by
  have hi := continuous_integrable_unitLaw i₀ (continuous_born ρ)
  have hs : (∫ g, (born ρ g).re ∂unitLaw i₀) = (∫ g, born ρ g ∂unitLaw i₀).re :=
    Complex.reCLM.integral_comp_comm hi
  rw [integral_born] at hs
  have hr : Integrable (fun g => (born ρ g).re) (unitLaw i₀) :=
    Complex.reCLM.integrable_comp hi
  rw [outcomeLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hr
      (ae_of_all _ fun g => (Complex.nonneg_iff.mp (born_nonneg hρ g)).1), hs]

theorem outcomeLaw_isFiniteMeasure (hρ : ρ.PosSemidef) :
    IsFiniteMeasure (outcomeLaw i₀ ρ) := by
  constructor
  rw [outcomeLaw_mass i₀ hρ]
  exact ENNReal.ofReal_lt_top

/-- A normalized positive input gives a probability law. -/
theorem outcomeLaw_isProbabilityMeasure (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    IsProbabilityMeasure (outcomeLaw i₀ ρ) := by
  constructor
  rw [outcomeLaw_mass i₀ hρ, ht, Complex.one_re, ENNReal.ofReal_one]

/-- The ordinary estimator is unbiased under the actual measurement law. -/
theorem outcomeLaw_shadow (hρ : ρ.PosSemidef) :
    (∫ g, shadow g ∂outcomeLaw i₀ ρ) = ρ := by
  rw [integral_outcomeLaw i₀ hρ, integral_born_shadow]

/-- The estimator reported on the conjugated output has transposed mean. -/
theorem outcomeLaw_shadow_conj (hρ : ρ.PosSemidef) :
    (∫ g, shadow (star g) ∂outcomeLaw i₀ ρ) = ρᵀ := by
  rw [integral_outcomeLaw i₀ hρ, integral_born_shadow_conj]

end

end Indefinite.LApp.Haar
