import Indefinite.LBNorm
import QIT.States.TraceNorm.Variational

/-!
# Ordinary lower bounds (blueprint), part 6: entrywise averages of matrix-valued functions

`avg μ f` is the matrix of entrywise Bochner integrals, exactly the form of the averaged state in
`hidden_measurement_fixed` (`Matrix.of fun a b => ∫ U, ... a b ∂unitaryHaarMeasure`), so
`avg unitaryHaarMeasure (fun U => ρ U)` unfolds to that matrix by `rfl`.

* linearity: `avg_const`, `avg_sub`, `avg_sum_smul` (`integral_sub`, `integral_finsetSum`,
  `integral_smul`, `integral_const`);
* `traceNorm_avg_le` : convexity of the trace norm, `‖E f‖₁ ≤ sup ‖f‖₁`
  (take the unitary `W` of `QIT.traceNorm_variational_exists_unitary_abs_trace` for `avg μ f`;
  `Tr (avg μ f * W) = ∫ Tr (f ω * W)`; `QIT.traceNorm_variational_unitary_abs_trace_le` and
  `norm_integral_le_of_norm_le_const`), and its corollaries `traceNorm_avg_sub_le`,
  `traceNorm_avg_sub_avg_le`;
* Fubini: `avg_prod` (`MeasureTheory.integral_prod_symm`) and `integrable_avg_left`
  (`MeasureTheory.Integrable.integral_prod_right`);
* `re_avg_apply` (`integral_re`);
* `integral_le_add_measureReal` : a `[0,1]`-valued function that is `≤ c` off `B` has mean at most
  `c + μ(B)` (no measurability of `B` is assumed: pass to `toMeasurable μ B`).

Difficulty: medium.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory

namespace Indefinite
namespace OLB
noncomputable section

/-- The entrywise average of a matrix-valued function. -/
def avg {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {n : Type} (f : Ω → CMatrix n) :
    CMatrix n :=
  Matrix.of fun a b => ∫ ω, f ω a b ∂μ

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n : Type} [Fintype n]
  [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
theorem avg_apply (μ : Measure Ω) (f : Ω → CMatrix n) (a b : n) :
    avg μ f a b = ∫ ω, f ω a b ∂μ := rfl

theorem avg_const (μ : Measure Ω) [IsProbabilityMeasure μ] (X : CMatrix n) :
    avg μ (fun _ => X) = X := by
  ext a b
  simp [avg_apply]

theorem avg_sub (μ : Measure Ω) {f g : Ω → CMatrix n}
    (hf : ∀ a b, Integrable (fun ω => f ω a b) μ) (hg : ∀ a b, Integrable (fun ω => g ω a b) μ) :
    avg μ (fun ω => f ω - g ω) = avg μ f - avg μ g := by
  ext a b
  simp only [avg_apply, Matrix.sub_apply]
  exact integral_sub (hf a b) (hg a b)

theorem avg_sum_smul (μ : Measure Ω) {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (f : ι → Ω → CMatrix n) (hf : ∀ i ∈ s, ∀ a b, Integrable (fun ω => f i ω a b) μ) :
    avg μ (fun ω => ∑ i ∈ s, w i • f i ω) = ∑ i ∈ s, w i • avg μ (f i) := by
  ext a b
  simp only [avg_apply, Matrix.sum_apply, Matrix.smul_apply]
  rw [integral_finsetSum s (f := fun i ω => w i • f i ω a b)
    (fun i hi => (hf i hi a b).smul (w i))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact integral_smul (w i) (fun ω => f i ω a b)

/-- Convexity of the trace norm under averaging. -/
theorem traceNorm_avg_le (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → CMatrix n}
    (hf : ∀ a b, Integrable (fun ω => f ω a b) μ) {K : ℝ} (hK : ∀ ω, traceNorm (f ω) ≤ K) :
    traceNorm (avg μ f) ≤ K := by
  obtain ⟨W, hW⟩ := traceNorm_variational_exists_unitary_abs_trace (avg μ f)
  have htr : (avg μ f * (W : CMatrix n)).trace = ∫ ω, (f ω * (W : CMatrix n)).trace ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, avg_apply]
    rw [integral_finsetSum _ (fun a _ =>
      integrable_finsetSum _ (fun b _ => (hf a b).mul_const ((W : CMatrix n) b a)))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [integral_finsetSum _ (fun b _ => (hf a b).mul_const ((W : CMatrix n) b a))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    exact (integral_mul_const _ _).symm
  have hbd : ∀ ω, ‖(f ω * (W : CMatrix n)).trace‖ ≤ K := fun ω =>
    (traceNorm_variational_unitary_abs_trace_le (f ω) W).trans (hK ω)
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun ω => (f ω * (W : CMatrix n)).trace) (C := K) (Filter.Eventually.of_forall hbd)
  rw [probReal_univ, mul_one] at h
  rw [← hW, htr]
  exact h

/-- A state that is `K`-close to `X` for every `ω` has its average `K`-close to `X`
(`avg_const`, `avg_sub`, `traceNorm_avg_le`). -/
theorem traceNorm_avg_sub_le (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → CMatrix n}
    (hf : ∀ a b, Integrable (fun ω => f ω a b) μ) (X : CMatrix n) {K : ℝ}
    (hK : ∀ ω, traceNorm (f ω - X) ≤ K) : traceNorm (avg μ f - X) ≤ K := by
  have h := avg_sub μ hf (g := fun _ => X) (fun a b => integrable_const (X a b))
  rw [avg_const] at h
  rw [← h]
  exact traceNorm_avg_le μ (fun a b => (hf a b).sub (integrable_const (X a b))) hK

/-- Pointwise `K`-close families have `K`-close averages (`avg_sub`, `traceNorm_avg_le`). -/
theorem traceNorm_avg_sub_avg_le (μ : Measure Ω) [IsProbabilityMeasure μ] {f g : Ω → CMatrix n}
    (hf : ∀ a b, Integrable (fun ω => f ω a b) μ) (hg : ∀ a b, Integrable (fun ω => g ω a b) μ)
    {K : ℝ} (hK : ∀ ω, traceNorm (f ω - g ω) ≤ K) : traceNorm (avg μ f - avg μ g) ≤ K := by
  rw [← avg_sub μ hf hg]
  exact traceNorm_avg_le μ (fun a b => (hf a b).sub (hg a b)) hK

/-- Fubini for entrywise averages: average over `U` first, then over `V`. -/
theorem avg_prod (μ : Measure Ω) (ν : Measure Ω') [SFinite μ] [SFinite ν]
    {f : Ω × Ω' → CMatrix n} (hf : ∀ a b, Integrable (fun ω => f ω a b) (μ.prod ν)) :
    avg (μ.prod ν) f = avg ν (fun V => avg μ (fun U => f (U, V))) := by
  ext a b
  simp only [avg_apply]
  exact integral_prod_symm (fun ω => f ω a b) (hf a b)

theorem integrable_avg_left (μ : Measure Ω) (ν : Measure Ω') [SFinite μ] [SFinite ν]
    {f : Ω × Ω' → CMatrix n} (hf : ∀ a b, Integrable (fun ω => f ω a b) (μ.prod ν)) (a b : n) :
    Integrable (fun V => avg μ (fun U => f (U, V)) a b) ν := by
  simp only [avg_apply]
  exact (hf a b).integral_prod_right

theorem re_avg_apply (μ : Measure Ω) {f : Ω → CMatrix n} {a b : n}
    (hf : Integrable (fun ω => f ω a b) μ) :
    (avg μ f a b).re = ∫ ω, (f ω a b).re ∂μ := by
  rw [avg_apply]
  exact (integral_re hf).symm

/-- A `[0,1]`-valued function that is at most `c` outside `B` has mean at most `c + μ(B)`. -/
theorem integral_le_add_measureReal (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) (h0 : ∀ ω, 0 ≤ g ω) (h1 : ∀ ω, g ω ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    (B : Set Ω) (hB : ∀ ω, ω ∉ B → g ω ≤ c) :
    ∫ ω, g ω ∂μ ≤ c + μ.real B := by
  obtain ⟨T, hBT, hTm, hμT⟩ : ∃ T : Set Ω, B ⊆ T ∧ MeasurableSet T ∧ μ T = μ B :=
    ⟨toMeasurable μ B, subset_toMeasurable μ B, measurableSet_toMeasurable μ B,
      measure_toMeasurable B⟩
  have hind : Integrable (T.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hTm
  have hint : Integrable (fun ω => c + T.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const c).add hind
  have hle : ∀ ω, g ω ≤ c + T.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ T
    · rw [Set.indicator_of_mem hω]
      linarith [h1 ω]
    · rw [Set.indicator_of_notMem hω]
      have hωB : ω ∉ B := fun h => hω (hBT h)
      linarith [hB ω hωB]
  calc ∫ ω, g ω ∂μ ≤ ∫ ω, (c + T.indicator (fun _ => (1 : ℝ)) ω) ∂μ :=
        integral_mono hg hint hle
    _ = c + μ.real T := by
      rw [integral_add (integrable_const c) hind, integral_const, integral_indicator_const _ hTm,
        probReal_univ, smul_eq_mul, smul_eq_mul, one_mul, mul_one]
    _ = c + μ.real B := by
      rw [measureReal_def, measureReal_def, hμT]

end
end OLB
end Indefinite
