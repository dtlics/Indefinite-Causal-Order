import Indefinite.LAppDesign
import Indefinite.LAppGaussMGFA
import Indefinite.LCHaar
import Mathlib.Probability.Independence.Basic

/-!
# Independent Haar measurement outcomes

Rotating any fixed unit vector by a Haar unitary gives the same probability law.
Selecting distinct entries of an independent array of Haar unitaries therefore
produces independent draws from this law, even for different fixed vectors.
The integral identity below applies to arbitrary strongly measurable kernels,
including filters with discontinuous cutoffs.
-/

set_option autoImplicit false

open MeasureTheory Matrix ProbabilityTheory
open scoped Matrix

namespace Indefinite.LApp.Haar

noncomputable section

section Independent

variable {I K G X E : Type*} [Fintype I] [Fintype K]
  [MeasurableSpace G] [MeasurableSpace X] {μ : Measure G} [IsProbabilityMeasure μ]
  {ν : Measure X} (r : I → G → X) (hr : ∀ i, MeasurePreserving (r i) μ ν)
  (t : I → K)

include hr in
/-- Distinct coordinates of a product law remain independent after
coordinatewise maps with a common distribution. -/
theorem measurePreserving_iid (ht : Function.Injective t) :
    MeasurePreserving (fun (u : K → G) i => r i (u (t i)))
      (Measure.pi (fun _ : K => μ)) (Measure.pi (fun _ : I => ν)) := by
  have hmp (i : I) : MeasurePreserving (fun u : K → G => r i (u (t i)))
      (Measure.pi (fun _ : K => μ)) ν :=
    (hr i).comp (measurePreserving_eval (fun _ : K => μ) (t i))
  have hi : iIndepFun (fun k (u : K → G) => u k) (Measure.pi (fun _ : K => μ)) :=
    iIndepFun_pi (μ := fun _ : K => μ) (X := fun _ => @id G)
      (fun _ => measurable_id.aemeasurable)
  have hri : iIndepFun (fun i (u : K → G) => r i (u (t i)))
      (Measure.pi (fun _ : K => μ)) :=
    (hi.precomp ht).comp r (fun i => (hr i).measurable)
  exact ⟨measurable_pi_iff.mpr (fun i => (hmp i).measurable),
    (hri.map_fun_eq_pi_map (fun i => (hmp i).aemeasurable)).trans
      (congrArg Measure.pi (funext fun i => (hmp i).map_eq))⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

include hr in
/-- Integration against an injectively selected family of product coordinates. -/
theorem lift_iid_integral (ht : Function.Injective t) {f : (I → X) → E}
    (hf : StronglyMeasurable f) :
    (∫ u, f (fun i => r i (u (t i))) ∂Measure.pi (fun _ : K => μ)) =
      ∫ x, f x ∂Measure.pi (fun _ : I => ν) := by
  have h := measurePreserving_iid r hr t ht
  rw [← h.map_eq]
  exact (integral_map_of_stronglyMeasurable h.measurable hf).symm

end Independent

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Uniform law of a unit vector, realized by a column of an independent Haar unitary. -/
def unitLaw (i₀ : ι) : Measure (ι → ℂ) :=
  (LC.haar ι).map (fun (U : LC.U ι) i => (U : Matrix ι ι ℂ) i i₀)

theorem measurePreserving_column (i₀ : ι) :
    MeasurePreserving (fun (U : LC.U ι) i => (U : Matrix ι ι ℂ) i i₀) (LC.haar ι) (unitLaw i₀) := by
  have hc : Continuous (fun U : LC.U ι => (U : Matrix ι ι ℂ)) := continuous_subtype_val
  exact ⟨(continuous_pi fun i => hc.matrix_elem i i₀).measurable, rfl⟩

instance unitLaw_isProbabilityMeasure (i₀ : ι) : IsProbabilityMeasure (unitLaw i₀) :=
  Measure.isProbabilityMeasure_map (measurePreserving_column i₀).aemeasurable

/-- The law is supported on the unit sphere. -/
theorem ae_unitLaw (i₀ : ι) :
    ∀ᵐ g ∂unitLaw i₀, star g ⬝ᵥ g = 1 := by
  have hm : Continuous (fun g : ι → ℂ => star g ⬝ᵥ g) :=
    continuous_id.star.dotProduct continuous_id
  unfold unitLaw
  refine (ae_map_iff (measurePreserving_column i₀).aemeasurable
    (measurableSet_eq_fun hm.measurable measurable_const)).mpr ?_
  refine Filter.Eventually.of_forall fun U => ?_
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp U.2) i₀) i₀
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simpa only [dotProduct, Pi.star_apply, Matrix.star_apply] using h

/-- The joint product law is supported on records of unit vectors. -/
theorem ae_unitLaw_pi (i₀ : ι) (I : Type*) [Fintype I] :
    ∀ᵐ x ∂Measure.pi (fun _ : I => unitLaw i₀), ∀ i, star (x i) ⬝ᵥ x i = 1 := by
  refine ae_all_iff.mpr fun i => ?_
  have hp := measurePreserving_eval (fun _ : I => unitLaw i₀) i
  exact hp.quasiMeasurePreserving.ae (ae_unitLaw i₀)

/-- Left invariance of Haar measure gives unitary invariance of the vector law. -/
theorem measurePreserving_unitLaw (i₀ : ι) (V : LC.U ι) :
    MeasurePreserving (fun g => (V : Matrix ι ι ℂ) *ᵥ g) (unitLaw i₀) (unitLaw i₀) := by
  have hm : Measurable (fun g => (V : Matrix ι ι ℂ) *ᵥ g) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  refine ⟨hm, ?_⟩
  conv_lhs => unfold unitLaw
  rw [Measure.map_map hm (measurePreserving_column i₀).measurable]
  exact ((measurePreserving_column i₀).comp (LC.haar_mp_mul_left V)).map_eq

/-- Right invariance makes the rotated vector law independent of the input vector. -/
theorem measurePreserving_mulVec (i₀ : ι) {g : ι → ℂ} (hg : star g ⬝ᵥ g = 1) :
    MeasurePreserving (fun U : LC.U ι => (U : Matrix ι ι ℂ) *ᵥ g)
      (LC.haar ι) (unitLaw i₀) := by
  obtain ⟨V, hV⟩ := exists_unitary_col hg i₀
  have he : (fun U : LC.U ι => (U : Matrix ι ι ℂ) *ᵥ g) =
      (fun U : LC.U ι => fun i => (U : Matrix ι ι ℂ) i i₀) ∘ (· * V) := by
    funext U i
    change ((U : Matrix ι ι ℂ) *ᵥ g) i =
      ((U : Matrix ι ι ℂ) * (V : Matrix ι ι ℂ)) i i₀
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hV]
  rw [he]
  exact (measurePreserving_column i₀).comp (LC.haar_mp_mul_right V)

/-- Any reference column defines exactly the same normalized Haar vector law. -/
theorem unitLaw_eq (i₀ i₁ : ι) : unitLaw i₀ = unitLaw i₁ := by
  have he : star (Pi.single i₁ (1 : ℂ)) ⬝ᵥ Pi.single i₁ (1 : ℂ) = 1 := by
    simp [dotProduct_single]
  rw [← (measurePreserving_mulVec i₀ he).map_eq]
  unfold unitLaw
  congr 1
  funext U i
  simp [Matrix.mulVec, dotProduct_single]

variable {I K E : Type*} [Fintype I] [Fintype K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (i₀ : ι) {g : I → ι → ℂ} (hg : ∀ i, star (g i) ⬝ᵥ g i = 1)
  {f : (I → ι → ℂ) → E} (hf : StronglyMeasurable f)
  (B : ℝ) (hb : ∀ x : I → ι → ℂ, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)

include hg hf in
/-- Haar lift for all draws that use pairwise distinct rotations. -/
theorem integral_rotated_eq (t : I → K) (ht : Function.Injective t) :
    (∫ U : K → LC.U ι, f (fun i => (U (t i) : Matrix ι ι ℂ) *ᵥ g i) ∂Measure.pi (fun _ : K => LC.haar ι)) =
      ∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀) :=
  lift_iid_integral (fun i (V : LC.U ι) => (V : Matrix ι ι ℂ) *ᵥ g i)
    (fun i => measurePreserving_mulVec i₀ (hg i)) t ht hf

omit [Fintype I] [NormedSpace ℝ E] in
include i₀ hg hf hb in
/-- Repeated rotations need not give independent samples, but the kernel remains integrable. -/
theorem integrable_rotated (t : I → K) :
    Integrable (fun U : K → LC.U ι => f (fun i => (U (t i) : Matrix ι ι ℂ) *ᵥ g i))
      (Measure.pi (fun _ : K => LC.haar ι)) := by
  have hm : Measurable (fun U : K → LC.U ι => fun i =>
      (U (t i) : Matrix ι ι ℂ) *ᵥ g i) :=
    measurable_pi_iff.mpr (fun i => (measurePreserving_mulVec i₀ (hg i)).measurable.comp
      (measurable_pi_apply (t i)))
  exact Integrable.of_bound (hf.comp_measurable hm).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun U => hb _ fun i => LAppDesignAux.unit_mulVec (U (t i)) (hg i))

omit [NormedSpace ℝ E] in
include hf hb in
/-- A bound on unit vectors suffices for integrability in the continuous model. -/
theorem integrable_unitLaw :
    Integrable f (Measure.pi (fun _ : I => unitLaw i₀)) := by
  exact Integrable.of_bound hf.aestronglyMeasurable B
    ((ae_unitLaw_pi i₀ I).mono fun x hx => hb x hx)

end

end Indefinite.LApp.Haar
