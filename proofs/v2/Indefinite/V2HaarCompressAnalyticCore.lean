import Indefinite.V2HaarCompressBase
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
The compressed tests are strongly measurable in the whole record of
directions. For a fixed mask the filters range in a compact ball, so the
continuous operations on those filters are uniformly bounded. Summing
over the finitely many masks preserves both properties.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 900000
open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section


section Branches

variable {k L : ℕ} {E : Type*} [NormedAddCommGroup E]
  (A : (Fin L → Bool) → Inputs k L → E) (pat : Fin L → Bool)

/-- One common vector record is evaluated under every mask before averaging. -/
def branchKernel (a : ℝ) (x : Draws k L) : E :=
  ∑ b : Fin L → Bool, A b (inputs pat a b x)

theorem stronglyMeasurable_branch_of (a : ℝ) (b : Fin L → Bool)
    (hc : Continuous (A b)) (hm : Measurable (inputs (k := k) pat a b)) :
    StronglyMeasurable (fun x => A b (inputs pat a b x)) :=
  by
    haveI : BorelSpace (CMatrix (TC.Dat k)) := QIT.Matrix.cMatrixBorelSpace
    haveI : SecondCountableTopology (CMatrix (TC.Dat k)) :=
      inferInstanceAs (SecondCountableTopology (TC.Dat k → TC.Dat k → ℂ))
    haveI : BorelSpace (Fin L → CMatrix (TC.Dat k)) := inferInstance
    haveI : BorelSpace (Inputs k L) := inferInstance
    exact hc.stronglyMeasurable.comp_measurable hm

theorem stronglyMeasurable_branchKernel_of (a : ℝ)
    (hc : ∀ b, Continuous (A b)) (hm : ∀ b, Measurable (inputs (k := k) pat a b)) :
    StronglyMeasurable (branchKernel A pat a) :=
  Finset.stronglyMeasurable_fun_sum
    (f := fun b x => A b (inputs pat a b x)) Finset.univ
    (fun b _ => stronglyMeasurable_branch_of A pat a b (hc b) (hm b))

theorem exists_branch_bound_of (a R : ℝ) (b : Fin L → Bool)
    (hc : Continuous (A b))
    (hi : ∀ x : Draws k L, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖inputs pat a b x‖ ≤ R) :
    ∃ B : ℝ, ∀ x : Draws k L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖A b (inputs pat a b x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Inputs k L) R).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B, fun x hx => hB _ ?_⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hi x hx

theorem exists_branchKernel_bound_of (a R : ℝ)
    (hc : ∀ b, Continuous (A b))
    (hi : ∀ b, ∀ x : Draws k L, (∀ i, star (x i) ⬝ᵥ x i = 1) → ‖inputs pat a b x‖ ≤ R) :
    ∃ B : ℝ, ∀ x : Draws k L, (∀ i, star (x i) ⬝ᵥ x i = 1) →
      ‖branchKernel A pat a x‖ ≤ B := by
  choose C hC using (fun b => exists_branch_bound_of A pat a R b (hc b) (hi b))
  refine ⟨∑ b, C b, fun x hx => ?_⟩
  unfold branchKernel
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hC b x hx)

end Branches

end

end Indefinite.LApp.Haar
