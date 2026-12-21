import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# A second moment on two independent records

Evaluate the inner product of the same Hilbert-space observable on two
disjoint records. Its product expectation is the squared norm of the
mean, both for a finite list with weights and for a probability law.
-/

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace

namespace Indefinite.LApp.Haar

noncomputable section

variable {I J X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two summands of the index type correspond to two copies of the record. -/
def pairKernel (f : (I → X) → H) (x : I ⊕ I → X) : ℝ :=
  ⟪f (fun i => x (.inl i)), f (fun i => x (.inr i))⟫

theorem pairKernel_le {f : (I → X) → H} {P : X → Prop} {B : ℝ}
    (hb : ∀ x, (∀ i, P (x i)) → ‖f x‖ ≤ B)
    (x : I ⊕ I → X) (hx : ∀ i, P (x i)) :
    ‖pairKernel f x‖ ≤ B * B := by
  have hl := hb (fun i => x (.inl i)) (fun i => hx (.inl i))
  have hr := hb (fun i => x (.inr i)) (fun i => hx (.inr i))
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul hl hr (norm_nonneg _) ((norm_nonneg _).trans hl))

theorem pairKernel_finite [Fintype I] [DecidableEq I] [Fintype J]
    (w : J → ℝ) (g : J → X) (f : (I → X) → H) :
    (∑ j : I ⊕ I → J, (∏ i, w (j i)) • pairKernel f (fun i => g (j i))) =
    ‖∑ j : I → J, (∏ i, w (j i)) • f (fun i => g (j i))‖ ^ 2 := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow I I J).symm,
    Fintype.sum_prod_type, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.prod_sum_type, smul_eq_mul, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  rfl

variable [MeasurableSpace X]

theorem pairKernel_measurable {f : (I → X) → H} (hf : StronglyMeasurable f) :
    StronglyMeasurable (pairKernel f) := by
  exact (hf.comp_measurable (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inl i : I ⊕ I))).inner
    (hf.comp_measurable (measurable_pi_iff.mpr fun i => measurable_pi_apply (Sum.inr i : I ⊕ I)))

theorem pairKernel_integral [CompleteSpace H] [Fintype I]
    {ν : Measure X} [IsProbabilityMeasure ν] {f : (I → X) → H}
    (hf : Integrable f (Measure.pi (fun _ : I => ν))) :
    (∫ x, pairKernel f x ∂Measure.pi (fun _ : I ⊕ I => ν)) =
      ‖∫ x, f x ∂Measure.pi (fun _ : I => ν)‖ ^ 2 := by
  let μ := Measure.pi (fun _ : I => ν)
  calc
    _ = ∫ p : (I → X) × (I → X), ⟪f p.1, f p.2⟫ ∂μ.prod μ :=
      (measurePreserving_sumPiEquivProdPi (fun _ : I ⊕ I => ν)).integral_comp'
        (fun p => ⟪f p.1, f p.2⟫)
    _ = _ := by
      rw [← real_inner_self_eq_norm_sq]
      exact integral_prod_bilin (innerSL ℝ) hf hf

end

end Indefinite.LApp.Haar
