import Indefinite.HiddenMeasurement
import QIT.States.TraceNorm.Variational

/-!
# Ordinary lower bounds (blueprint), part 5: trace-norm facts

* `abs_re_apply_le_traceNorm` : a diagonal entry is bounded by the trace norm ("the acceptance
  gap is at most the trace distance"): `X a a = Tr (X E_aa)` and `E_aaᴴ E_aa ≤ 1`, so
  `QIT.traceNorm_variational_contraction_abs_trace_le` applies;
* `re_sub_le_traceNorm` : the acceptance gap of two states;
* `traceNorm_sum_smul_le` : convexity (`QIT.traceNorm_sum_le_sum_traceNorm`,
  `QIT.traceNorm_real_smul_le`; a real scalar acts as its complex cast);
* `traceNorm_sub_le_two` : two density matrices are at trace-norm distance at most `2`
  (`QIT.traceNorm_add_le`, `QIT.traceNorm_neg`, `QIT.traceNorm_posSemidef_eq_trace_re`);
* `traceNorm_sub_triangle` : triangle inequality for differences.

Difficulty: easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT

namespace Indefinite
namespace OLB
noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

theorem abs_re_apply_le_traceNorm (X : CMatrix n) (a : n) : |(X a a).re| ≤ traceNorm X := by
  have htr : (X * Matrix.diagonal (fun i => if i = a then (1 : ℂ) else 0)).trace = X a a := by
    simp [Matrix.trace, Matrix.mul_diagonal]
  have hK : (Matrix.diagonal (fun i => if i = a then (1 : ℂ) else 0))ᴴ *
      Matrix.diagonal (fun i => if i = a then (1 : ℂ) else 0) ≤ 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    by_cases h : i = a <;> simp [h]
  have h := traceNorm_variational_contraction_abs_trace_le X _ hK
  rw [htr] at h
  exact (Complex.abs_re_le_norm _).trans h

theorem re_sub_le_traceNorm (X Y : CMatrix n) (a : n) :
    (X a a).re - (Y a a).re ≤ traceNorm (X - Y) := by
  have h := abs_re_apply_le_traceNorm (X - Y) a
  rw [Matrix.sub_apply, Complex.sub_re] at h
  exact (le_abs_self _).trans h

theorem traceNorm_sum_smul_le {ι : Type} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (X : ι → CMatrix n) : traceNorm (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * traceNorm (X i) := by
  calc traceNorm (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, traceNorm (w i • X i) :=
        traceNorm_sum_le_sum_traceNorm s _
    _ ≤ ∑ i ∈ s, w i * traceNorm (X i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hsmul : w i • X i = ((w i : ℂ)) • X i := by
          ext j k
          simp [Complex.real_smul]
        rw [hsmul]
        exact traceNorm_real_smul_le (hw i hi) (X i)

theorem traceNorm_sub_le_two {X Y : CMatrix n} (hX : X.PosSemidef) (hY : Y.PosSemidef)
    (htX : X.trace = 1) (htY : Y.trace = 1) : traceNorm (X - Y) ≤ 2 := by
  have h := traceNorm_add_le X (-Y)
  rw [traceNorm_neg, traceNorm_posSemidef_eq_trace_re X hX,
    traceNorm_posSemidef_eq_trace_re Y hY, htX, htY, ← sub_eq_add_neg] at h
  norm_num at h
  linarith

theorem traceNorm_sub_triangle (X Y Z : CMatrix n) :
    traceNorm (X - Z) ≤ traceNorm (X - Y) + traceNorm (Y - Z) := by
  have h := traceNorm_add_le (X - Y) (Y - Z)
  rwa [sub_add_sub_cancel] at h

end
end OLB
end Indefinite
