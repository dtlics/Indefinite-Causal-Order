import Indefinite.V2HaarIsometry
import Indefinite.V2HaarInstrumentLaw
import Indefinite.V2HaarBounded
import Indefinite.V2HaarCompressPredictable

/-!
# Joint law of the whole measured record

The reference law draws a Haar direction for each wire. The actual law of
the results and coin mask is obtained by weighting that product measure by
the squared amplitudes of the common isometry. This distinction keeps the
state dependence of the measured outcomes.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise ENNReal

namespace Indefinite.LApp.Haar

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (i₀ : TC.Dat k) (u : LC.OmegaOut2 P k → ℂ)

/-- Joint outcome measure for all slots. The Haar directions of inactive
wire pairs are auxiliary coordinates integrated out with total mass one. -/
def sampleLaw : Measure (Draws k P.L × (Fin P.L → Bool)) :=
  Instrument.law (rawOut P) (Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀))
    (WithLp.toLp 2 u)

/-- Probability of an event in terms of the actual output Kraus densities. -/
theorem sampleLaw_apply {s : Set (Draws k P.L × (Fin P.L → Bool))} (hs : MeasurableSet s) :
    sampleLaw P i₀ u s =
      ∫⁻ x, ∑ b : Fin P.L → Bool,
        s.indicator (fun z => ENNReal.ofReal (∑ ω, ‖(rawOut P z.2 z.1 *ᵥ u) ω‖ ^ 2)) (x, b)
          ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀) :=
  Instrument.law_apply (rawOut P) _ (continuous_rawOut P) (WithLp.toLp 2 u) hs

/-- The physical joint measure is obtained by squaring the amplitudes of W. -/
theorem sampleLaw_eq_withDensity :
    sampleLaw P i₀ u =
      ((Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)).prod Measure.count).withDensity
        (fun z => ENNReal.ofReal (∑ ω, ‖sampleOut P i₀ (WithLp.toLp 2 u) z.1 (z.2, ω)‖ ^ 2)) := by
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (sampleOut_apply P i₀ (WithLp.toLp 2 u))]
    with z hz
  rw [hz]
  rfl

/-- The weighted physical law is supported on unit directions. -/
theorem sampleLaw_unit_vectors :
    ∀ᵐ z ∂sampleLaw P i₀ u, ∀ i, star (z.1 i) ⬝ᵥ z.1 i = 1 :=
  Instrument.ae_law_of (rawOut P) _ (WithLp.toLp 2 u) (ae_unitLaw_pi i₀ (Fin P.L × Bool))

/-- Directions on inactive slots do not affect the joint density. -/
theorem density_eq_of_active (b : Fin P.L → Bool) (x y : Draws k P.L)
    (h : ∀ j, b j = true → ∀ d, x (j, d) = y (j, d)) :
    Instrument.density (rawOut P) (WithLp.toLp 2 u) (x, b) =
      Instrument.density (rawOut P) (WithLp.toLp 2 u) (y, b) := by
  simp only [Instrument.density, rawOut, rawRef, rawEnv_eq_of_active b x y h]

/-- The entire sampled input tuple is essentially bounded under the
physical law, even when the outcome probabilities depend on the state. -/
theorem sampleLaw_inputs_le {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) :
    ∀ᵐ z ∂sampleLaw P i₀ u, ‖inputs P.pattern HP.a z.2 z.1‖ ≤ 3 :=
  (sampleLaw_unit_vectors P i₀ u).mono fun z hz =>
    norm_inputs_le HP hL hlam P.pattern z.2 z.1 hz

/-- The mass formula also holds for subnormalized vectors. -/
theorem sampleLaw_total :
    sampleLaw P i₀ u Set.univ = ENNReal.ofReal (∑ ω, ‖u ω‖ ^ 2) := by
  have h := Instrument.law_univ (rawOut P) _ (continuous_rawOut P)
    (integrable_gramOut P i₀) (gramOut_haar P i₀) (WithLp.toLp 2 u)
  rw [EuclideanSpace.norm_sq_eq] at h
  exact h

theorem sampleLaw_isProbabilityMeasure (hu : ∑ ω, ‖u ω‖ ^ 2 = 1) :
    IsProbabilityMeasure (sampleLaw P i₀ u) := by
  rw [isProbabilityMeasure_iff, sampleLaw_total, hu, ENNReal.ofReal_one]

/-- Any statistic of the complete record can be integrated against the
product reference law with the same state-dependent density. -/
theorem integral_sampleLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Draws k P.L × (Fin P.L → Bool) → E) :
    (∫ z, f z ∂sampleLaw P i₀ u) =
      ∫ z, (∑ ω, ‖(rawOut P z.2 z.1 *ᵥ u) ω‖ ^ 2) • f z
        ∂(Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)).prod Measure.count :=
  Instrument.integral_law (rawOut P) _ (continuous_rawOut P) (WithLp.toLp 2 u) f

end

end Indefinite.LApp.Haar
