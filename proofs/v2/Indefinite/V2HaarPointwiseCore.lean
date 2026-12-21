import Indefinite.V2HaarClosedCore
import Indefinite.V2HaarClosedTests
import Mathlib.Analysis.Matrix.Normed

/-!
# Pointwise output estimates are closed under mixing

Fix a pair of hidden gates. Each corrected output depends linearly on its
compressed matrix. Its Euclidean norm is a continuous convex function of
the seven compressed coefficients.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Coeff

noncomputable section

open Indefinite.LC

variable {k D : ℕ} {P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)}

private theorem output_convex_at (M : Coeff k P → CMatrix (OmegaOut2 P k))
    (hl : ∀ x y : Coeff k P, ∀ a b : ℝ, M (a • x + b • y) = a • M x + b • M y)
    (v : OmegaOut2 P k → ℂ) :
    ConvexOn ℝ Set.univ (fun x => Real.sqrt (∑ i, ‖(M x *ᵥ v) i‖ ^ 2)) := by
  have h := convex_rms (Measure.dirac ())
    (fun (x : Coeff k P) (_ : Unit) => M x *ᵥ v) (fun _ => continuous_const)
    (by
      intro x y a b _
      change M (a • x + b • y) *ᵥ v = a • (M x *ᵥ v) + b • (M y *ᵥ v)
      rw [hl, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec])
  simpa [L2] using h

/-- A bound on an output at one fixed vector extends to the closed convex hull. -/
theorem output_pointwise_of_hull (M : Coeff k P → CMatrix (OmegaOut2 P k))
    (hl : ∀ x y : Coeff k P, ∀ a b : ℝ, M (a • x + b • y) = a • M x + b • M y)
    (hc : Continuous M) (v : OmegaOut2 P k → ℂ) {c : ℝ} {T : Set (Coeff k P)} {z : Coeff k P}
    (ht : ∀ x ∈ T, Real.sqrt (∑ i, ‖(M x *ᵥ v) i‖ ^ 2) ≤ c)
    (hz : z ∈ closedConvexHull ℝ T) :
    Real.sqrt (∑ i, ‖(M z *ᵥ v) i‖ ^ 2) ≤ c := by
  have h := output_convex_at M hl v
  have hv : Convex ℝ {x : Coeff k P | Real.sqrt (∑ i, ‖(M x *ᵥ v) i‖ ^ 2) ≤ c} := by
    simpa only [Set.mem_univ, true_and] using h.convex_le c
  have hs : IsClosed {x : Coeff k P | Real.sqrt (∑ i, ‖(M x *ᵥ v) i‖ ^ 2) ≤ c} := by
    refine isClosed_le ?_ continuous_const
    exact (continuous_finsetSum _ (fun i _ =>
      ((continuous_apply i).comp (hc.matrix_mulVec (continuous_const (y := v)))).norm.pow 2)).sqrt
  exact closedConvexHull_min (fun {x} hx => ht x hx) hv hs hz

end

end Indefinite.LApp.Haar.Coeff
