import Mathlib.Analysis.Matrix.Normed
import Indefinite.V2HaarLift
import Indefinite.V2HaarCompressCook

/-!
# The continuous weighted tests

The reference measure consists of independent unit vectors, two per time slot.
The branch operators in `kernel` include all coin amplitudes, Born amplitudes,
and the pass-through of marked calls. The two inverse filters and all test
products are evaluated on a shared classical record inside the integral.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar
noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D)) (S : TC.Sectors k D)

/-- Seven coefficients of the continuous measurement, in the order
`MW, Mfirst, Msecond, BL, BUsum, BVsum, BGsum`. -/
def tests (a : ℝ) (i₀ : TC.Dat k) : Coeff k P :=
  ∫ x, kernel P S a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)

/-- A choice of reference column has no effect on the measurement. -/
theorem tests_eq (a : ℝ) (i₀ i₁ : TC.Dat k) :
    tests P S a i₀ = tests P S a i₁ := by
  unfold tests
  rw [unitLaw_eq i₀ i₁]

end
end Indefinite.LApp.Haar
