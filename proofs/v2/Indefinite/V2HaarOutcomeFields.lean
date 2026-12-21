import Indefinite.V2HaarMultiplier
import Indefinite.V2HaarBounded
import Indefinite.V2HaarMeasurable
import Indefinite.V2HaarLift
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pointwise tests on square-integrable measurement records

Each mask uses the corresponding earlier-record filters at fixed directions.
On unit vectors the filter inputs all lie in the same compact ball, so every
continuous matrix test of these data gives a bounded multiplication operator
on the outcome space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

open Instrument

variable {k L : ℕ} {Ω : Type*} [Fintype Ω]
  (A : (Fin L → Bool) → Inputs k L → CMatrix Ω) (pat : Fin L → Bool)

/-- At a given sample, each discrete branch acts by its own matrix test. -/
def outcomeField (a : ℝ) (x : Draws k L) (b : Fin L → Bool) : CMatrix Ω :=
  A b (inputs pat a b x)

variable {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k)
  (hc : ∀ b, Continuous (A b))

include hL hlam hc in
theorem admissible_outcomeField :
    Admissible (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀))
      (fun x => blocks (outcomeField A pat HP.a x)) := by
  let F := fun y : (Fin L → Bool) → Inputs k L => blocks (fun b => A b (y b))
  have hF : Continuous F :=
    blocks.continuous.comp (continuous_pi fun b => (hc b).comp (continuous_apply b))
  constructor
  · haveI : BorelSpace (CMatrix (TC.Dat k)) := QIT.Matrix.cMatrixBorelSpace
    haveI : SecondCountableTopology (CMatrix (TC.Dat k)) :=
      inferInstanceAs (SecondCountableTopology (TC.Dat k → TC.Dat k → ℂ))
    haveI : BorelSpace (Fin L → CMatrix (TC.Dat k)) := inferInstance
    haveI : BorelSpace (Inputs k L) := inferInstance
    have hm : Measurable (fun x : Draws k L => fun b => inputs pat HP.a b x) :=
      measurable_pi_iff.mpr (fun b => measurable_inputs pat HP.a b)
    exact (hF.stronglyMeasurable.comp_measurable hm).aestronglyMeasurable
  · obtain ⟨C, hC⟩ := (isCompact_closedBall
      (0 : (Fin L → Bool) → Inputs k L) 3).exists_bound_of_continuousOn hF.continuousOn
    refine ⟨C, ?_⟩
    filter_upwards [ae_unitLaw_pi i₀ (Fin L × Bool)] with x hx
    apply hC (fun b => inputs pat HP.a b x)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    exact fun b => norm_inputs_le HP hL hlam pat b x hx

/-- The bounded pointwise operator used between the isometry and its adjoint. -/
noncomputable def outcomeOperator :=
  (admissible_outcomeField A pat HP hL hlam i₀ hc).multiplier

theorem outcomeOperator_apply
    (v : Lp (EuclideanSpace ℂ ((Fin L → Bool) × Ω)) 2
      (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀))) :
    outcomeOperator A pat HP hL hlam i₀ hc v =ᵐ[Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)]
      (fun x => blocks (outcomeField A pat HP.a x) (v x)) :=
  (admissible_outcomeField A pat HP hL hlam i₀ hc).multiplier_apply v

end

end Indefinite.LApp.Haar
