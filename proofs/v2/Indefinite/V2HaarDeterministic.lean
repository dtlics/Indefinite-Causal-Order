import Indefinite.V2HaarTransfer
import Indefinite.V2HaarPairKernel
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Deterministic approximation of entire Haar experiments

The observable can contain every entry of every operator used by a test.
For each number of rotations, select one family of rotations for which the
squared error is no larger than its average. This average tends to zero by
applying the collision argument to two independent copies of the record.
All components use one and the same design in every slot. The argument
allows arbitrary measurable dependence on the full record, including
the spectral cutoff in a sampled inverse.
-/

set_option autoImplicit false

open MeasureTheory Matrix Filter
open scoped Matrix Topology

namespace Indefinite.LApp.Haar

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {I : Type*} [Fintype I] [DecidableEq I]

/-- A centered Hilbert-space observable admits a sequence of finite designs
whose averages converge to zero. Each design is a uniform mixture of
rotations of the prescribed design. -/
theorem exists_rotMix_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (i₀ : ι) (D : Design ι) {f : (I → ι → ℂ) → H}
    (hf : StronglyMeasurable f) (B : ℝ)
    (hb : ∀ x : I → ι → ℂ, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)
    (hz : (∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀)) = 0) :
    ∃ U : ∀ n : ℕ, Fin (n + 1) → LC.U ι,
      Tendsto (fun n => designAvg (D.rotMix (U n)) f) atTop (𝓝 0) := by
  have hp := pairKernel_measurable hf
  have hpB := pairKernel_le (P := fun y : ι → ℂ => star y ⬝ᵥ y = 1) hb
  have hi := integrable_unitLaw i₀ hf B hb
  have ht := integral_rotMix_tendsto i₀ D (pairKernel f) hp (B * B) hpB
  rw [pairKernel_integral hi, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at ht
  choose U hu using fun n : ℕ => exists_le_integral
    (integrable_rotMix (K := n + 1) i₀ D (pairKernel f) hp (B * B) hpB)
  have hd (D' : Design ι) : designAvg D' (pairKernel f) = ‖designAvg D' f‖ ^ 2 :=
    pairKernel_finite D'.w D'.g f
  have hs : Tendsto (fun n => ‖designAvg (D.rotMix (U n)) f‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => sq_nonneg _) ?_
    intro n
    exact (hd (D.rotMix (U n))).symm.le.trans (hu n)
  refine ⟨U, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every bounded measurable finite-dimensional observable of a complete
Haar record can be integrated to arbitrary accuracy by independent draws
from a single finite weighted projective 3-design. -/
theorem exists_design_approx (i₀ : ι) {f : (I → ι → ℂ) → E}
    (hf : StronglyMeasurable f) (B : ℝ)
    (hb : ∀ x : I → ι → ℂ, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B) :
    ∃ D : ℕ → Design ι, Tendsto (fun n => designAvg (D n) f)
      atTop (𝓝 (∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀))) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let T : E ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let μ := Measure.pi (fun _ : I => unitLaw i₀)
  let m := ∫ x, f x ∂μ
  let g := fun x => T (f x - m)
  have hg : StronglyMeasurable g :=
    T.continuous.comp_stronglyMeasurable (hf.sub stronglyMeasurable_const)
  have hgb : ∀ x : I → ι → ℂ, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖g x‖ ≤ ‖T.toContinuousLinearMap‖ * (B + ‖m‖) := by
    intro x hx
    exact (T.toContinuousLinearMap.le_opNorm (f x - m)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_left (hb x hx) _))
        (norm_nonneg _))
  have hi : Integrable f μ := integrable_unitLaw i₀ hf B hb
  have hz : (∫ x, g x ∂μ) = 0 := by
    change (∫ x, T (f x - m) ∂μ) = 0
    rw [T.integral_comp_comm (fun x => f x - m),
      integral_sub hi (integrable_const m), integral_const, probReal_univ, one_smul]
    change T (m - m) = 0
    rw [sub_self, map_zero]
  have hd (D : Design ι) : designAvg D g = T (designAvg D f - m) := by
    simp only [designAvg, g, map_sub, map_sum, map_smul, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, D.sum_weight_pi, one_smul]
  obtain ⟨U, hu⟩ := exists_rotMix_zero i₀ (Design.std ι) hg _ hgb hz
  let Ds := fun n => (Design.std ι).rotMix (U n)
  refine ⟨Ds, ?_⟩
  have ht := ((T.symm.continuous.tendsto 0).comp hu).norm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Function.comp_def, hd, ContinuousLinearEquiv.symm_apply_apply, map_zero,
    norm_zero] using ht

/-- Closed constraints, including simultaneous nonlinear constraints, pass
to the Haar experiment by deterministic approximation. -/
theorem integral_mem_of_design_closed (i₀ : ι) {f : (I → ι → ℂ) → E}
    (hf : StronglyMeasurable f) (B : ℝ)
    (hb : ∀ x : I → ι → ℂ, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖f x‖ ≤ B)
    {S : Set E} (hs : IsClosed S) (hd : ∀ D : Design ι, designAvg D f ∈ S) :
    (∫ x, f x ∂Measure.pi (fun _ : I => unitLaw i₀)) ∈ S := by
  obtain ⟨D, hD⟩ := exists_design_approx i₀ hf B hb
  exact hs.mem_of_tendsto hD (Eventually.of_forall fun n => hd (D n))

end

end Indefinite.LApp.Haar
