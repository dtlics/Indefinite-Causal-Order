import Indefinite.V2HaarSelectTest
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The final projector and adjoint are contractions

The output projector selects one control sector and one path. It therefore
has norm at most one. An isometry's adjoint has the same upper bound, so
both factors can be removed from a norm upper bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

open Matrix QIT
open scoped Matrix

namespace Indefinite.LApp.Haar

noncomputable section

variable {k D : ℕ} (P : TC.Protocol D (Fin 2 × Fin D) (Fin 2 × Fin D))
  (S : TC.Sectors k D)

theorem OutputTest.control_star_mul (t : OutputTest) :
    star (t.control P S) * t.control P S = t.control P S := by
  cases t <;> simp [OutputTest.control, Matrix.star_eq_conjTranspose,
    LC.outRefOp_conjTranspose, LC.outRefOp_mul, LC.wtCtrlBotProj, LC.wtCtrlPathProj,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_single, ← Matrix.mul_kronecker_mul]

theorem OutputTest.norm_control_le (t : OutputTest) :
    ‖Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (t.control P S)‖ ≤ 1 := by
  let T := Matrix.toEuclideanCLM (n := LC.OmegaOut2 P k) (𝕜 := ℂ) (t.control P S)
  have ht : star T * T = T := by
    unfold T
    rw [← map_star, ← map_mul, t.control_star_mul P S]
  have hn := CStarRing.norm_star_mul_self (x := T)
  rw [ht] at hn
  change ‖T‖ ≤ 1
  nlinarith [norm_nonneg T]

theorem norm_adjoint_compression_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (W : E →ₗᵢ[ℂ] F) (X : F →L[ℂ] F) (u : E) :
    ‖(W.toContinuousLinearMap.adjoint ∘L X ∘L W.toContinuousLinearMap) u‖ ≤ ‖X (W u)‖ := by
  refine (W.toContinuousLinearMap.adjoint.le_opNorm (X (W u))).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) W.norm_toContinuousLinearMap_le

theorem norm_projected_compression_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Q : E →L[ℂ] E) (hQ : ‖Q‖ ≤ 1) (W : E →ₗᵢ[ℂ] F) (X : F →L[ℂ] F) (u : E) :
    ‖(Q ∘L W.toContinuousLinearMap.adjoint ∘L X ∘L W.toContinuousLinearMap) u‖ ≤ ‖X (W u)‖ := by
  refine (Q.le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hQ).trans (norm_adjoint_compression_le W X u)

end

end Indefinite.LApp.Haar
