import Indefinite.V2HaarFullJointUnequal

/-!
# Integrals on the actual record space

A record has a blank or two directions at each slot. The reference measure
counts masks and integrates only the recorded directions. The physical
probability law has the Born density with respect to this reference measure.
The compressed test already includes the Kraus factors, so its integral
uses the reference measure directly.
-/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise ENNReal

namespace Indefinite.LApp.Haar.Full

noncomputable section

variable {k L D : ℕ}

/-- Reference measure for the actual measurement record. -/
def recordBase (i₀ : TC.Dat k) : Measure (Observed k L) :=
  ((Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)).prod Measure.count).map observe

theorem recordBase_eq (i₀ i₁ : TC.Dat k) :
    recordBase (L := L) i₀ = recordBase i₁ := by
  unfold recordBase
  rw [unitLaw_eq i₀ i₁]

section Recorded

variable {E : Type*} [NormedAddCommGroup E] (i₀ : TC.Dat k) (f : Observed k L → E)

include i₀ in
/-- Reconstruct measurability after deleting all unused directions. -/
theorem stronglyMeasurable_record
    (hm : ∀ b, StronglyMeasurable (fun x : Draws k L => f (observe (x, b)))) :
    StronglyMeasurable f := by
  let F := fun b : Fin L → Bool => (recordedMask ⁻¹' {b}).indicator
    (fun r : Observed k L => f (observe (recordedDraws i₀ r, b)))
  have hF : ∀ b, StronglyMeasurable (F b) := fun b =>
    ((hm b).comp_measurable (measurable_recordedDraws i₀)).indicator
      (measurable_recordedMask (measurableSet_singleton b))
  have h : f = fun r => ∑ b, F b r := by
    funext r
    rw [Finset.sum_eq_single (recordedMask r)]
    · simp [F, observe_recorded]
    · intro b _ hb
      simp [F, Ne.symm hb]
    · simp
  rw [h]
  exact Finset.stronglyMeasurable_fun_sum (f := F) Finset.univ (fun b _ => hF b)

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Fubini's theorem with the finite counting measure on masks. -/
theorem integral_recordBase
    (hm : ∀ b, StronglyMeasurable (fun x : Draws k L => f (observe (x, b))))
    (hi : ∀ b, Integrable (fun x : Draws k L => f (observe (x, b)))
      (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀))) :
    Integrable f (recordBase i₀) ∧
    (∫ r, f r ∂recordBase i₀) =
      ∫ x, (∑ b : Fin L → Bool, f (observe (x, b)))
        ∂Measure.pi (fun _ : Fin L × Bool => unitLaw i₀) := by
  have hf := stronglyMeasurable_record i₀ f hm
  have hp : Integrable (f ∘ observe)
      ((Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)).prod Measure.count) :=
    (integrable_prod_iff' (hf.comp_measurable measurable_observe).aestronglyMeasurable).mpr
      ⟨ae_of_all _ hi, integrable_count_iff.mpr (hasSum_fintype _).summable⟩
  unfold recordBase
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable measurable_observe.aemeasurable).mpr hp, ?_⟩
  rw [integral_map_of_stronglyMeasurable measurable_observe hf, integral_prod (fun z => f (observe z)) hp]
  simp only [integral_count]

end Recorded

variable (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)
  (i₀ : TC.Dat k) (u : LC.OmegaOut2 P k → ℂ)

/-- The square of the Kraus amplitude, computed with just the recorded directions. -/
def recordDensity (r : Observed k P.L) : ℝ :=
  Instrument.density (rawOut P) (WithLp.toLp 2 u) (recordedDraws i₀ r, recordedMask r)

theorem recordDensity_observe (x : Draws k P.L) (b : Fin P.L → Bool) :
    recordDensity P i₀ u (observe (x, b)) =
      Instrument.density (rawOut P) (WithLp.toLp 2 u) (x, b) :=
  density_eq_recorded P i₀ u x b

theorem recordDensity_independent (i₁ : TC.Dat k) (r : Observed k P.L) :
    recordDensity P i₀ u r = recordDensity P i₁ u r := by
  conv_lhs => rw [← observe_recorded i₁ r, recordDensity_observe]
  rfl

theorem measurable_recordDensity : Measurable (recordDensity P i₀ u) :=
  (Instrument.measurable_density (rawOut P) (continuous_rawOut P) (WithLp.toLp 2 u)).comp
    ((measurable_recordedDraws i₀).prodMk measurable_recordedMask)

/-- Physical probabilities are obtained by weighting the same record space
on which the compressed operator entries are integrated. -/
theorem observedLaw_eq_withDensity :
    observedLaw P i₀ u =
      (recordBase i₀).withDensity (fun r => ENNReal.ofReal (recordDensity P i₀ u r)) := by
  ext s hs
  rw [observedLaw, Measure.map_apply measurable_observe hs, sampleLaw, Instrument.law,
    withDensity_apply _ (measurable_observe hs), ← lintegral_indicator (measurable_observe hs),
    recordBase, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_map ((measurable_recordDensity P i₀ u).ennreal_ofReal.indicator hs) measurable_observe]
  refine lintegral_congr fun z => ?_
  rcases z with ⟨x, b⟩
  by_cases h : observe (x, b) ∈ s
  · have h' : (x, b) ∈ observe ⁻¹' s := h
    rw [Set.indicator_of_mem h', Set.indicator_of_mem h, recordDensity_observe]
  · have h' : (x, b) ∉ observe ⁻¹' s := h
    rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]

/-- The physical record law is independent of the reference column. -/
theorem observedLaw_eq (i₁ : TC.Dat k) :
    observedLaw P i₀ u = observedLaw P i₁ u := by
  rw [observedLaw_eq_withDensity, observedLaw_eq_withDensity, recordBase_eq i₀ i₁]
  simp only [recordDensity_independent P i₀ u i₁]

attribute [local instance] coeffContinuousENorm

variable {cs : TC.HighConsts} (HP : TC.HighParams cs k)

/-- The seven coefficients are an integrable function of the actual record. -/
theorem tests_on_records (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) :
    Integrable (observedTest P S i₀ HP.a) (recordBase i₀) ∧
    tests P S HP.a i₀ = ∫ r, observedTest P S i₀ HP.a r ∂recordBase i₀ := by
  have h := integral_recordBase i₀ (observedTest P S i₀ HP.a)
    (fun b => by
      simp only [observedTest_observe]
      exact stronglyMeasurable_branch_of (cook P S) P.pattern HP.a b (continuous_cook P S b)
        (measurable_inputs P.pattern HP.a b))
    (fun b => by
      simp only [observedTest_observe]
      exact integrable_cook P S HP hL hlam i₀ b)
  exact ⟨h.1, (tests_eq_observed P S i₀ HP.a).trans h.2.symm⟩

namespace Unequal

theorem tests_on_records (hc : P.CountLE HP.m HP.ℓ) (hlam : cs.lam ≤ 1 / 8) :
    Integrable (observedTest P S i₀ (cs.lam / HP.β) HP.a) (recordBase i₀) ∧
    tests P S HP i₀ = ∫ r, observedTest P S i₀ (cs.lam / HP.β) HP.a r ∂recordBase i₀ := by
  have h := integral_recordBase i₀ (observedTest P S i₀ (cs.lam / HP.β) HP.a)
    (fun b => by
      simp only [observedTest_observe]
      exact stronglyMeasurable_branch_of (cook P S (cs.lam / HP.β)) P.pattern HP.a b
        (continuous_cook P S (cs.lam / HP.β) b) (measurable_inputs P.pattern HP.a b))
    (fun b => by
      simp only [observedTest_observe]
      exact integrable_cook P S HP hc hlam i₀ b)
  exact ⟨h.1, (tests_eq_observed P S HP i₀).trans h.2.symm⟩

end Unequal

end
end Indefinite.LApp.Haar.Full
