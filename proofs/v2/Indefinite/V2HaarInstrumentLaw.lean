import Indefinite.V2HaarInstrument
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Born law of a complete continuous instrument

The base measure is the product of the reference measure for directions
and counting measure for branch labels. The Kraus amplitudes carry all
branch probabilities. Squaring them gives the density of the physical
record, including correlations between different outcomes.
-/

set_option autoImplicit false
open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise ENNReal

namespace Indefinite.LApp.Haar.Instrument

noncomputable section

variable {X B Ω : Type*} [Fintype Ω] (K : B → X → Matrix Ω Ω ℂ)

/-- Joint likelihood of the continuous and finite components of a record. -/
def density (u : EuclideanSpace ℂ Ω) (z : X × B) : ℝ :=
  ∑ i, ‖(K z.2 z.1 *ᵥ u.ofLp) i‖ ^ 2

theorem density_nonneg (u : EuclideanSpace ℂ Ω) (z : X × B) :
    0 ≤ density K u z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [MeasurableSpace X] [MeasurableSpace B] (μ : Measure X)

/-- The joint record law for an input of arbitrary norm. -/
def law (u : EuclideanSpace ℂ Ω) : Measure (X × B) :=
  (μ.prod Measure.count).withDensity fun z => ENNReal.ofReal (density K u z)

theorem ae_law_of (u : EuclideanSpace ℂ Ω) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ z ∂law K μ u, p z.1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_fst.ae hp)

variable [TopologicalSpace X] [OpensMeasurableSpace X] [Fintype B] [MeasurableSingletonClass B]
  (hc : ∀ b, Continuous (K b))

include hc in
theorem measurable_density (u : EuclideanSpace ℂ Ω) : Measurable (density K u) := by
  apply measurable_from_prod_countable_left
  intro b
  change Measurable (fun x => ∑ i : Ω, ‖(K b x *ᵥ u.ofLp) i‖ ^ 2)
  exact (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp ((hc b).matrix_mulVec
      (continuous_const (y := u.ofLp)))).norm.pow 2).measurable

include hc in
theorem law_apply (u : EuclideanSpace ℂ Ω) {s : Set (X × B)} (hs : MeasurableSet s) :
    law K μ u s =
      ∫⁻ x, ∑ b : B, s.indicator (fun z => ENNReal.ofReal (density K u z)) (x, b) ∂μ := by
  rw [law, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (((measurable_density K hc u).ennreal_ofReal.indicator hs).aemeasurable)]
  simp_rw [lintegral_count, tsum_fintype]

include hc in
theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : EuclideanSpace ℂ Ω) (f : X × B → E) :
    (∫ z, f z ∂law K μ u) = ∫ z, density K u z • f z ∂μ.prod Measure.count := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (measurable_density K hc u).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (density_nonneg K u _)]

local instance matrixContinuousENormLaw : ContinuousENorm (Matrix Ω Ω ℂ) :=
  SeminormedAddGroup.toContinuousENorm

variable [DecidableEq Ω]

include hc in
/-- The law of a complete instrument has the mass of the input. -/
theorem law_univ (hi : Integrable (gram K) μ) (h : (∫ x, gram K x ∂μ) = 1)
    (u : EuclideanSpace ℂ Ω) :
    law K μ u Set.univ = ENNReal.ofReal (‖u‖ ^ 2) := by
  have he (x : X) : ∑ b : B, density K u (x, b) = ‖amplitudes K u x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rfl
  have hint : Integrable (fun x => ∑ b : B, density K u (x, b)) μ := by
    simp_rw [he]
    exact (memLp_two_iff_integrable_sq_norm
      (continuous_amplitudes K hc u).aestronglyMeasurable).mp (memLp_amplitudes K μ hi hc u)
  have hnn (x : X) : 0 ≤ ∑ b : B, density K u (x, b) :=
    Finset.sum_nonneg fun _ _ => density_nonneg K u _
  have hsum (x : X) : (∑ b : B, ENNReal.ofReal (density K u (x, b))) =
      ENNReal.ofReal (∑ b : B, density K u (x, b)) :=
    (ENNReal.ofReal_sum_of_nonneg fun _ _ => density_nonneg K u _).symm
  rw [law_apply K μ hc u MeasurableSet.univ]
  simp only [Set.indicator_univ, hsum]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  exact congrArg ENNReal.ofReal (integral_norm_sq K μ hi h u)

include hc in
theorem law_isProbabilityMeasure (hi : Integrable (gram K) μ) (h : (∫ x, gram K x ∂μ) = 1)
    (u : EuclideanSpace ℂ Ω) (hu : ‖u‖ = 1) :
    IsProbabilityMeasure (law K μ u) := by
  rw [isProbabilityMeasure_iff, law_univ K μ hc hi h, hu, one_pow, ENNReal.ofReal_one]

end

end Indefinite.LApp.Haar.Instrument
