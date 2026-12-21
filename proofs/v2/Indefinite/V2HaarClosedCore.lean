import Indefinite.LCResponse
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Convexity of root mean square norms of linear families and affinity of
hidden-parameter scores. The parameter space is compact, so all of the
integrals appearing in the proof satisfy the integrability hypotheses.
-/

set_option autoImplicit false

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.Haar

noncomputable section

variable {Θ Ω E : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ] [CompactSpace Θ]
  [OpensMeasurableSpace Θ] [Fintype Ω] [AddCommGroup E] [Module ℝ E]

/-- Linear combinations before taking the root mean square yield a convex function. -/
theorem convex_rms (μ : Measure Θ) [IsFiniteMeasure μ]
    (f : E → Θ → Ω → ℂ) (hc : ∀ x, Continuous (f x))
    (hl : ∀ x y : E, ∀ a b : ℝ, ∀ θ, f (a • x + b • y) θ = a • f x θ + b • f y θ) :
    ConvexOn ℝ Set.univ (fun x => LC.L2 μ (f x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hs (d : ℝ) (hd : 0 ≤ d) (z : E) :
      LC.L2 μ (fun θ => d • f z θ) = d • LC.L2 μ (f z) := by
    have he : (fun θ => d • f z θ) = (fun θ => (d : ℂ) • f z θ) := by
      funext θ i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [he, LC.L2_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd, smul_eq_mul]
  dsimp only
  rw [funext (hl x y a b), ← hs a ha, ← hs b hb]
  exact LC.L2_add_le μ (continuous_const.smul (hc x)) (continuous_const.smul (hc y))

/-- Real linearity expressed directly in the two-vector combination used in averaging. -/
def MixLinear (f : E → ℝ) : Prop :=
  ∀ x y : E, ∀ a b : ℝ, f (a • x + b • y) = a • f x + b • f y

theorem MixLinear.concave {f : E → ℝ} (h : MixLinear f) : ConcaveOn ℝ Set.univ f :=
  ⟨convex_univ, fun x _ y _ a b _ _ _ => (h x y a b).ge⟩

theorem MixLinear.sub_mul {f g : E → ℝ} (hf : MixLinear f) (hg : MixLinear g) (c : ℝ) :
    MixLinear (fun x => f x - c * g x) := by
  intro x y a b
  dsimp only
  rw [hf x y a b, hg x y a b]
  simp only [smul_eq_mul]
  ring

theorem MixLinear.convex_abs {f : E → ℝ} (h : MixLinear f) :
    ConvexOn ℝ Set.univ (fun x => |f x|) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  dsimp only
  rw [h x y a b]
  simp only [smul_eq_mul]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])

/-- The real expectation of the mark observable varies linearly in its matrix. -/
theorem mix_score (μ : Measure Θ) [IsFiniteMeasure μ] (w : Θ → Ω → ℂ)
    (hw : Continuous w) (Z : CMatrix Ω) (M : E → CMatrix Ω)
    (hl : ∀ x y : E, ∀ a b : ℝ, M (a • x + b • y) = a • M x + b • M y) :
    MixLinear
      (fun x => ∫ θ, (star (w θ) ⬝ᵥ ((Z * M x) *ᵥ w θ)).re ∂μ) := by
  let f (x : E) (θ : Θ) := (star (w θ) ⬝ᵥ ((Z * M x) *ᵥ w θ)).re
  have hc (x : E) : Continuous (f x) :=
    Complex.continuous_re.comp (hw.star.dotProduct (continuous_const.matrix_mulVec hw))
  intro x y a b
  have he : f (a • x + b • y) = (fun θ => a * f x θ + b * f y θ) := by
    funext θ
    simp only [f, hl, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]
  change (∫ θ, f (a • x + b • y) θ ∂μ) = a • (∫ θ, f x θ ∂μ) + b • (∫ θ, f y θ ∂μ)
  rw [he]
  dsimp only
  rw [integral_add]
  · rw [integral_const_mul, integral_const_mul, smul_eq_mul, smul_eq_mul]
  · exact (LC.integrable_compact_of_continuous μ (hc x)).const_mul a
  · exact (LC.integrable_compact_of_continuous μ (hc y)).const_mul b

end

end Indefinite.LApp.Haar
