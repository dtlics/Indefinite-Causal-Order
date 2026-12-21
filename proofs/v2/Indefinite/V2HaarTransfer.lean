import Indefinite.V2HaarLift
import Indefinite.V2HaarRotMix
import Indefinite.V2HaarCollisions

/-!
# From finite third-moment designs to independent Haar vectors

Use one design consisting of many independently rotated copies of a fixed
design. For a fixed assignment of copy labels, averaging over the rotations
already gives the desired joint law whenever the labels are distinct. The
remaining assignments have vanishing probability. Consequently any closed
convex constraint on the joint design average passes to the continuous Haar
average, with no continuity assumption on the kernel.
-/

set_option autoImplicit false

open MeasureTheory Matrix Filter
open scoped Matrix Topology

namespace Indefinite.LApp.Haar

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (i₀ : ι) (D : Design ι) (f : (I → ι → ℂ) → E) (hf : StronglyMeasurable f)
  (B : ℝ) (hb : ∀ x : I → ι → ℂ, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)

/-- Independent design draws with the full joint kernel applied before averaging. -/
def designAvg : E :=
  ∑ j : I → Fin D.K, (∏ i, D.w (j i)) • f (fun i => D.g (j i))

include hb in
theorem norm_designAvg_le : ‖designAvg D f‖ ≤ B :=
  D.norm_sum_weight_pi_le (f := fun j : I → Fin D.K => f (fun i => D.g (j i)))
    fun j => hb _ fun i => D.g_unit (j i)

variable {K : ℕ}

/-- Conditional design average for a prescribed assignment of copy labels. -/
private def assigned (t : I → Fin K) (U : Fin K → LC.U ι) : E :=
  ∑ j : I → Fin D.K, (∏ i, D.w (j i)) •
    f (fun i => (U (t i) : Matrix ι ι ℂ) *ᵥ D.g (j i))

include i₀ hf hb in
private theorem integrable_assigned (t : I → Fin K) :
    Integrable (assigned D f t) (Measure.pi (fun _ : Fin K => LC.haar ι)) := by
  unfold assigned
  refine integrable_finsetSum _ fun j _ => ?_
  exact (integrable_rotated i₀ (g := fun i => D.g (j i))
    (fun i => D.g_unit (j i)) hf B hb t).smul (∏ i, D.w (j i))

include hb in
private theorem norm_integral_assigned_le (t : I → Fin K) :
    ‖∫ U, assigned D f t U ∂Measure.pi (fun _ : Fin K => LC.haar ι)‖ ≤ B := by
  have hb' : ∀ U : Fin K → LC.U ι, ‖assigned D f t U‖ ≤ B := by
    intro U
    unfold assigned
    refine D.norm_sum_weight_pi_le ?_
    exact fun j => hb _ fun i => LAppDesignAux.unit_mulVec (U (t i)) (D.g_unit (j i))
  simpa using norm_integral_le_of_norm_le_const
    (μ := Measure.pi (fun _ : Fin K => LC.haar ι)) (Filter.Eventually.of_forall hb')

include hf hb in
private theorem integral_assigned_eq (t : I → Fin K) (ht : Function.Injective t) :
    (∫ U, assigned D f t U ∂Measure.pi (fun _ : Fin K => LC.haar ι)) =
      ∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀) := by
  unfold assigned
  rw [integral_finsetSum]
  · calc
      _ = ∑ j : I → Fin D.K, (∏ i, D.w (j i)) •
          (∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_smul]
        congr 1
        exact integral_rotated_eq i₀ (g := fun i => D.g (j i))
          (fun i => D.g_unit (j i)) hf t ht
      _ = _ := by rw [← Finset.sum_smul, D.sum_weight_pi, one_smul]
  · exact fun j _ => (integrable_rotated i₀ (g := fun i => D.g (j i))
      (fun i => D.g_unit (j i)) hf B hb t).smul (∏ i, D.w (j i))

omit [Nonempty ι] in
private theorem designAvg_rotMix [NeZero K] (U : Fin K → LC.U ι) :
    designAvg (D.rotMix U) f =
      (Fintype.card (I → Fin K) : ℝ)⁻¹ • ∑ t : I → Fin K, assigned D f t U :=
  D.rotMix_sum U f

include i₀ hf hb in
/-- The average over the mixed design is integrable as a function of the rotations. -/
theorem integrable_rotMix [NeZero K] :
    Integrable (fun U : Fin K → LC.U ι => designAvg (D.rotMix U) f)
      (Measure.pi (fun _ : Fin K => LC.haar ι)) := by
  simp_rw [designAvg_rotMix]
  exact (integrable_finsetSum _ fun t _ => integrable_assigned i₀ D f hf B hb t).smul
    (Fintype.card (I → Fin K) : ℝ)⁻¹

include hf hb in
/-- The expected joint design average converges to the integral for independent
continuous Haar samples. The sample index type may be empty. -/
theorem integral_rotMix_tendsto :
    Tendsto (fun K : ℕ => ∫ U : Fin (K + 1) → LC.U ι, designAvg (D.rotMix U) f
      ∂Measure.pi (fun _ : Fin (K + 1) => LC.haar ι)) atTop
      (𝓝 (∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀))) := by
  let F := fun (K : ℕ) (t : I → Fin (K + 1)) =>
    ∫ U, assigned D f t U ∂Measure.pi (fun _ : Fin (K + 1) => LC.haar ι)
  refine (collision_mean_tendsto F _ B
    (fun _ t => norm_integral_assigned_le D f B hb t)
    (fun _ t ht => integral_assigned_eq i₀ D f hf B hb t ht)).congr' ?_
  refine Filter.Eventually.of_forall fun K => ?_
  simp_rw [designAvg_rotMix]
  rw [integral_smul, integral_finsetSum _ (fun t _ => integrable_assigned i₀ D f hf B hb t)]

include hf hb in
/-- A closed convex constraint on the averages for all finite 3-designs
holds for the continuous Haar measurement with the identical kernel. -/
theorem integral_mem_of_design [CompleteSpace E] {S : Set E} (hc : Convex ℝ S)
    (hs : IsClosed S)
    (hd : ∀ D : Design ι, (∑ j : I → Fin D.K, (∏ i, D.w (j i)) •
      f (fun i => D.g (j i))) ∈ S) :
    (∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀)) ∈ S := by
  let D := Design.std ι
  refine hs.mem_of_tendsto (integral_rotMix_tendsto i₀ D f hf B hb) ?_
  refine Filter.Eventually.of_forall fun K => ?_
  exact hc.integral_mem hs (Filter.Eventually.of_forall fun U => hd (D.rotMix U))
    (integrable_rotMix i₀ D f hf B hb)

end

end Indefinite.LApp.Haar
