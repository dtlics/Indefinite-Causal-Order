import Indefinite.V2HaarSandwich
import Indefinite.V2HaarOutcomeFields
import Indefinite.V2HaarCompressAnalytic

/-!
# Compression of a selected test

The selector is applied after the joint integral over the complete record.
Its linearity lets us identify that matrix with the corresponding bounded
operator compressed by the same measurement isometry.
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

variable {k L : ℕ} {Ω E : Type*} [Fintype Ω] [DecidableEq Ω]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]

local instance matrixContinuousENormSelect : ContinuousENorm (CMatrix Ω) :=
  SeminormedAddGroup.toContinuousENorm

theorem projected_sandwich
    (pat : Fin L → Bool) {cs : TC.HighConsts} (HP : TC.HighParams cs k)
    (hL : L ≤ 2 * HP.m) (hlam : cs.lam ≤ 1 / 8) (i₀ : TC.Dat k)
    (K : (Fin L → Bool) → Draws k L → CMatrix Ω)
    (W : EuclideanSpace ℂ Ω →ₗᵢ[ℂ] Lp (EuclideanSpace ℂ ((Fin L → Bool) × Ω)) 2
      (Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)))
    (hW : ∀ u, W u =ᵐ[Measure.pi (fun _ : Fin L × Bool => unitLaw i₀)] amplitudes K u)
    (Q : CMatrix Ω)
    (A : (Fin L → Bool) → Inputs k L → CMatrix Ω) (hc : ∀ b, Continuous (A b))
    (raw : (Fin L → Bool) → Inputs k L → E) (hr : ∀ b, Continuous (raw b))
    (proj : E →L[ℂ] CMatrix Ω)
    (hproj : ∀ b y, proj (raw b y) = Q * ((K b y.1)ᴴ * A b y * K b y.1)) :
    Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ)
      (proj (∫ x, branchKernel raw pat HP.a x ∂Measure.pi (fun _ : Fin L × Bool => unitLaw i₀))) =
    (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Q) ∘L
      (ContinuousLinearMap.adjoint W.toContinuousLinearMap) ∘L
        outcomeOperator A pat HP hL hlam i₀ hc ∘L W.toContinuousLinearMap := by
  have hi := integrable_branchKernel raw pat HP hL hlam hr i₀
  refine Eq.trans (congrArg (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ))
    (proj.integral_comp_comm hi).symm) ?_
  refine operator_eq_sandwich K W hW Q (outcomeField A pat HP.a)
    (admissible_outcomeField A pat HP hL hlam i₀ hc)
    (proj.integrable_comp hi) ?_
  intro x
  rw [branchKernel, map_sum, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun b _ => hproj b (inputs pat HP.a b x)

end

end Indefinite.LApp.Haar
