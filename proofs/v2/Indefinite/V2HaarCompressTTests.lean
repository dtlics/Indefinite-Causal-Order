import Indefinite.V2HaarCompressTDefs
import Indefinite.V2HaarLift

/-!
The input test averaged over the full classical sample. The two
directions per time slot have the same law as in the seven tests.
-/

set_option autoImplicit false
open MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))

def inputTests (a : ℝ) (i₀ : TC.Dat k) : TCoeff k P.L :=
  ∫ x, kernelT k P.pattern a x ∂Measure.pi (fun _ : Fin P.L × Bool => unitLaw i₀)

theorem inputTests_eq (a : ℝ) (i₀ i₁ : TC.Dat k) :
    inputTests P a i₀ = inputTests P a i₁ := by
  unfold inputTests
  rw [unitLaw_eq i₀ i₁]

end

end Indefinite.LApp.Haar
