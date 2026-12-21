import Indefinite.V2HaarJointOperators
import Indefinite.V2HaarHaarTests
import Indefinite.V2HaarCompressTTests

/-!
# Hilbert space interpretation of the manuscript's tests

All three output and four derivative matrices in the Haar average are
exactly the compressions of the tests acting on measurement records.
The same identity holds for the intermediate overlap test at each slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 4096

open Matrix MeasureTheory QIT
open scoped Matrix.Norms.Elementwise

namespace Indefinite.LApp.Haar

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
  (hL : P.L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k)

/-- The mark, first-order and second-order output tests are Q W† X W,
where Q is the corresponding control and path projector. -/
theorem OutputTest.operator_eq (t : OutputTest) :
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ)
      (t.select P k (tests P S HP.a i₀)) =
    Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (t.control P S) ∘L
      (ContinuousLinearMap.adjoint (sampleOut P i₀).toContinuousLinearMap) ∘L
      testAction P S weights continuous_weights HP hL hlam i₀ (t.select P k) ∘L
      (sampleOut P i₀).toContinuousLinearMap :=
  t.joint_operator P S weights continuous_weights HP hL hlam i₀

/-- Every Pauli coefficient of W, U, V and G equals W† X W, where W here
denotes the reference-environment measurement isometry. -/
theorem VariationTest.operator_eq (t : VariationTest) (H : LC.PIdx k) :
    Matrix.toEuclideanCLM (n := LC.RefEnv2 P.L k) (𝕜 := ℂ)
      (t.select P H (tests P S HP.a i₀)) =
    (ContinuousLinearMap.adjoint (sampleRef (L := P.L) i₀).toContinuousLinearMap) ∘L
      testAction P S weights continuous_weights HP hL hlam i₀ (t.select P H) ∘L
      (sampleRef (L := P.L) i₀).toContinuousLinearMap :=
  t.joint_operator P S weights continuous_weights HP hL hlam i₀ H

/-- The intermediate test at slot s uses the identical measurement isometry. -/
theorem input_operator_eq (s : Fin P.L) :
    Matrix.toEuclideanCLM (n := LC.RefEnv2 P.L k) (𝕜 := ℂ) (inputTests P HP.a i₀ s) =
    (ContinuousLinearMap.adjoint (sampleRef (L := P.L) i₀).toContinuousLinearMap) ∘L
      outcomeOperator (fun b y => rawT (weights b y) s)
        P.pattern HP hL hlam i₀ (fun b => continuous_rawT b s) ∘L
      (sampleRef (L := P.L) i₀).toContinuousLinearMap := by
  have he := projected_sandwich P.pattern HP hL hlam i₀
    rawRef (sampleRef (L := P.L) i₀) (sampleRef_apply (L := P.L) i₀)
    (1 : CMatrix (LC.RefEnv2 P.L k))
    (fun b y => rawT (weights b y) s) (fun b => continuous_rawT b s)
    cookT continuous_cookT (inputSelect k s)
    (fun b y => by rw [Matrix.one_mul]; rfl)
  exact Instrument.remove_identity he

end

end Indefinite.LApp.Haar
