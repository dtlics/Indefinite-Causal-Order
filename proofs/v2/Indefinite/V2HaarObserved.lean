import Indefinite.V2HaarSampleLaw

/-!
# The recorded sample

The reference probability space has two direction coordinates at every
slot. Only a measured slot records directions. Erasing the other coordinates
gives an actual sequence of empty entries and pairs of unit vectors. Both
the physical density and all seven test coefficients factor through this
sequence. Thus the arbitrary directions on unmeasured slots supply no
extra information to the filters or the tests.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 1200000

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

/-- Each slot is empty or records its input and output measurement directions. -/
abbrev Observed (k L : ℕ) := Fin L → Unit ⊕ (Bool → TC.Dat k → ℂ)

variable {k L D : ℕ}

/-- Forget every inactive pair. -/
def observe (z : Draws k L × (Fin L → Bool)) : Observed k L :=
  fun t => if z.2 t then .inr (fun d => z.1 (t, d)) else .inl ()

theorem measurable_observe : Measurable (observe (k := k) (L := L)) := by
  refine measurable_from_prod_countable_left fun b => measurable_pi_iff.mpr fun t => ?_
  by_cases hb : b t = true
  · simp only [observe, hb, ↓reduceIte]
    exact measurable_inr.comp (measurable_pi_iff.mpr fun d => measurable_pi_apply (t, d))
  · simp only [observe, if_neg hb]
    exact measurable_const

def recordedMask (r : Observed k L) : Fin L → Bool :=
  fun t => Sum.elim (fun _ => false) (fun _ => true) (r t)

/-- For matrix evaluation, fill inactive coordinates with a fixed unit vector.
The theorem `observedTest_independent` proves that its choice is immaterial. -/
def recordedDraws (i₀ : TC.Dat k) (r : Observed k L) : Draws k L :=
  fun z => Sum.elim (fun _ => Pi.single i₀ 1) (fun g => g z.2) (r z.1)

theorem measurable_recordedMask : Measurable (recordedMask (k := k) (L := L)) :=
  measurable_pi_iff.mpr fun t =>
    (measurable_const.sumElim measurable_const).comp (measurable_pi_apply t)

theorem measurable_recordedDraws (i₀ : TC.Dat k) :
    Measurable (recordedDraws (L := L) i₀) :=
  by
    refine measurable_pi_iff.mpr fun z => ?_
    have h₁ : Measurable (fun _ : Unit => (Pi.single i₀ 1 : TC.Dat k → ℂ)) := measurable_const
    have h₂ : Measurable (fun g : Bool → TC.Dat k → ℂ => g z.2) := measurable_pi_apply z.2
    have h₃ : Measurable (fun r : Observed k L => r z.1) := measurable_pi_apply z.1
    exact (h₁.sumElim h₂).comp h₃

theorem observe_recorded (i₀ : TC.Dat k) (r : Observed k L) :
    observe (recordedDraws i₀ r, recordedMask r) = r := by
  funext t
  cases h : r t with
  | inl x =>
    cases x
    simp [observe, recordedMask, h]
  | inr g => simp [observe, recordedMask, recordedDraws, h]

theorem recordedMask_observe (x : Draws k L) (b : Fin L → Bool) :
    recordedMask (observe (x, b)) = b := by
  funext t
  cases h : b t <;> simp [recordedMask, observe, h]

theorem recordedDraws_active (i₀ : TC.Dat k) (x : Draws k L) (b : Fin L → Bool)
    (j : Fin L) (hj : b j = true) (d : Bool) :
    recordedDraws i₀ (observe (x, b)) (j, d) = x (j, d) := by
  simp [recordedDraws, observe, hj]

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) (i₀ : TC.Dat k) (a : ℝ) (u : LC.OmegaOut2 P k → ℂ)

/-- Evaluation of all seven compressed matrices on just the recorded sample. -/
def observedTest (r : Observed k P.L) : Coeff k P :=
  cook P S (recordedMask r) (inputs P.pattern a (recordedMask r) (recordedDraws i₀ r))

theorem observedTest_observe (x : Draws k P.L) (b : Fin P.L → Bool) :
    observedTest P S i₀ a (observe (x, b)) = cook P S b (inputs P.pattern a b x) := by
  rw [observedTest, recordedMask_observe]
  exact cook_eq_of_active P S a b _ _ (recordedDraws_active i₀ x b)

theorem observedTest_independent (i₁ : TC.Dat k) (r : Observed k P.L) :
    observedTest P S i₀ a r = observedTest P S i₁ a r := by
  conv_lhs => rw [← observe_recorded i₁ r, observedTest_observe]
  rfl

/-- The full kernel factors through the recorded samples simultaneously. -/
theorem kernel_eq_observed (x : Draws k P.L) :
    kernel P S a x = ∑ b : Fin P.L → Bool, observedTest P S i₀ a (observe (x, b)) := by
  simp only [kernel, observedTest_observe]

theorem density_eq_recorded (x : Draws k P.L) (b : Fin P.L → Bool) :
    Instrument.density (rawOut P) (WithLp.toLp 2 u)
      (recordedDraws i₀ (observe (x, b)), recordedMask (observe (x, b))) =
      Instrument.density (rawOut P) (WithLp.toLp 2 u) (x, b) := by
  rw [recordedMask_observe]
  exact density_eq_of_active P u b _ _ (recordedDraws_active i₀ x b)

/-- Joint distribution of the actual recorded results, with no directions
attached to unmeasured slots. -/
def observedLaw : Measure (Observed k P.L) :=
  (sampleLaw P i₀ u).map observe

theorem observedLaw_isProbabilityMeasure (hu : ∑ ω, ‖u ω‖ ^ 2 = 1) :
    IsProbabilityMeasure (observedLaw P i₀ u) := by
  haveI := sampleLaw_isProbabilityMeasure P i₀ u hu
  exact Measure.isProbabilityMeasure_map measurable_observe.aemeasurable

theorem observedLaw_unit_vectors :
    ∀ᵐ r ∂observedLaw P i₀ u, ∀ i,
      star (recordedDraws i₀ r i) ⬝ᵥ recordedDraws i₀ r i = 1 := by
  refine ae_all_iff.mpr fun i => ?_
  have hc : Continuous (fun g : TC.Dat k → ℂ => star g ⬝ᵥ g) :=
    continuous_id.star.dotProduct continuous_id
  have hm : Measurable (fun r : Observed k P.L => recordedDraws i₀ r i) :=
    (measurable_pi_apply i).comp (measurable_recordedDraws i₀)
  unfold observedLaw
  refine (ae_map_iff measurable_observe.aemeasurable
    (measurableSet_eq_fun (hc.measurable.comp hm) measurable_const)).mpr ?_
  filter_upwards [sampleLaw_unit_vectors P i₀ u] with z hz
  rcases z with ⟨x, b⟩
  rcases i with ⟨j, d⟩
  simp only [Function.comp_apply]
  by_cases hj : b j = true
  · rw [recordedDraws_active i₀ x b j hj d]
    exact hz (j, d)
  · simp [recordedDraws, observe, hj, dotProduct_single]

/-- The expectation of any measurable record statistic can be obtained
directly from the same Kraus operators used for all seven tests. -/
theorem integral_observedLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Observed k P.L → E} (hf : StronglyMeasurable f) :
    (∫ r, f r ∂observedLaw P i₀ u) =
      ∫ z, (∑ ω, ‖(rawOut P z.2 z.1 *ᵥ u) ω‖ ^ 2) • f (observe z)
        ∂(Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)).prod Measure.count := by
  rw [observedLaw, integral_map_of_stronglyMeasurable measurable_observe hf]
  exact integral_sampleLaw P i₀ u (fun z => f (observe z))

end

end Indefinite.LApp.Haar
