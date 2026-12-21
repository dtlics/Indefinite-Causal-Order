import Indefinite.V2HaarJointOperators
import Indefinite.V2HaarUnequalAnalytic

/-!
# Hilbert space interpretation of the unequal-budget tests

The transferred filter on the shorter list changes only the pointwise
record observable. The isometry and its adjoint coincide with those of
the equal-budget experiment.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar.Unequal

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k)

/-- The mark, first-order and second-order output tests are Q W† X W,
where Q is the corresponding control and path projector. -/
theorem output_operator_eq (t : OutputTest) :
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ)
      (t.select P k (tests P S HP i₀)) =
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (t.control P S) ∘L
      (ContinuousLinearMap.adjoint (sampleOut P i₀).toContinuousLinearMap) ∘L
      testAction P S (weights P.pattern (cs.lam / HP.β))
      (continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀ (t.select P k) ∘L
      (sampleOut P i₀).toContinuousLinearMap :=
  t.joint_operator P S (weights P.pattern (cs.lam / HP.β))
      (continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀

/-- Every Pauli coefficient of W, U, V and G equals W† X W, where W here
denotes the reference-environment measurement isometry. -/
theorem variation_operator_eq (t : VariationTest) (H : LC.PIdx k) :
    Matrix.toEuclideanCLM (n := LC.RefEnv2 P.L k) (𝕜 := ℂ)
      (t.select P H (tests P S HP i₀)) =
    (ContinuousLinearMap.adjoint (sampleRef (L := P.L) i₀).toContinuousLinearMap) ∘L
      testAction P S (weights P.pattern (cs.lam / HP.β))
      (continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀ (t.select P H) ∘L
      (sampleRef (L := P.L) i₀).toContinuousLinearMap :=
  t.joint_operator P S (weights P.pattern (cs.lam / HP.β))
      (continuous_weights P.pattern (cs.lam / HP.β)) HP hL hlam i₀ H

end

end Indefinite.LApp.Haar.Unequal
