import Indefinite.V2HaarInstrument
import Indefinite.V2HaarMultiplier
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Operator identity for the branchwise integral

The matrix obtained by integrating branchwise compressions is the product
of the sampling isometry, an outcome-wise bounded test and the adjoint
isometry. An optional output projector remains on the left.
-/

set_option autoImplicit false

open Matrix MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise InnerProductSpace

namespace Indefinite.LApp.Haar.Instrument

noncomputable section

variable {X B Ω : Type*} [Fintype B] [Fintype Ω]

/-- Matrix element of the branchwise action at a fixed continuous record. -/
theorem inner_blocks (K : B → X → Matrix Ω Ω ℂ)
    (A : B → Matrix Ω Ω ℂ) (u v : EuclideanSpace ℂ Ω) (x : X) :
    ⟪amplitudes K u x, blocks A (amplitudes K v x)⟫_ℂ =
      element u v (∑ b, (K b x)ᴴ * A b * K b x) := by
  rw [blocks_apply, amplitudes, amplitudes, EuclideanSpace.inner_toLp_toLp,
    dotProduct_comm, element_apply, Matrix.sum_mulVec, dotProduct_sum]
  change (∑ z : B × Ω, star ((K z.1 x *ᵥ u.ofLp) z.2) *
    ((A z.1 *ᵥ (K z.1 x *ᵥ v.ofLp)) z.2)) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec]
  rfl

variable [DecidableEq Ω]

theorem element_inner (u v : EuclideanSpace ℂ Ω) (M : Matrix Ω Ω ℂ) :
    element u v M = ⟪u, Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) M v⟫_ℂ := by
  rw [element_apply, dotProduct_comm, EuclideanSpace.inner_eq_star_dotProduct]
  rfl

variable [MeasurableSpace X] {μ : Measure X}

local instance matrixContinuousENormSandwich : ContinuousENorm (Matrix Ω Ω ℂ) :=
  SeminormedAddGroup.toContinuousENorm

/-- The integrated coefficient is exactly the Hilbert space compression,
with a fixed optional output multiplier Q. -/
theorem operator_eq_sandwich
    (K : B → X → Matrix Ω Ω ℂ)
    (W : EuclideanSpace ℂ Ω →ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (B × Ω)) 2 μ)
    (hW : ∀ u, W u =ᵐ[μ] amplitudes K u)
    (Q : Matrix Ω Ω ℂ)
    (A : X → B → Matrix Ω Ω ℂ) (hA : Admissible μ (fun x => blocks (A x)))
    {T : X → Matrix Ω Ω ℂ} (hi : Integrable T μ)
    (hT : ∀ x, T x = Q * ∑ b, (K b x)ᴴ * A x b * K b x) :
    Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (∫ x, T x ∂μ) =
      (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Q) ∘L (ContinuousLinearMap.adjoint W.toContinuousLinearMap)
        ∘L hA.multiplier ∘L W.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [← element_inner]
  refine ((element u v).integral_comp_comm hi).symm.trans ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    L2.inner_def]
  let w := ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) Q) u
  apply integral_congr_ae
  filter_upwards [hW w, hW v, hA.multiplier_apply (W v)] with x hw hv hmult
  change element u v (T x) =
    ⟪(W w) x, hA.multiplier (W v) x⟫_ℂ
  rw [hmult, hw, hv, inner_blocks, hT, element_inner, map_mul,
    ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.adjoint_inner_left,
    ← element_inner]

end

end Indefinite.LApp.Haar.Instrument
