import Indefinite.LAppLemma9
import Indefinite.LCResponse

/-!
# Controlling the extra control branch in the low-range test

The full observable includes the opposite control sector. Its extra
expectation is bounded by the product of the root mean square norm of
that component of the state and the full variation norm. The choice of
error threshold below keeps this cost within half the tagged-pair score.
-/

set_option autoImplicit false

open Matrix MeasureTheory QIT

namespace Indefinite.LApp.LowFull

noncomputable section

/-- Absolute error constant for the full test on an equal-budget schedule. -/
def c0Full : ℝ :=
  min c0Lemma9 ((κLemma9 ^ 2 * lowConsts9.δ) /
    (4 * CLemma9 ^ 2 * lowConsts9.γ ^ 2))

theorem c0Full_pos : 0 < c0Full := by
  have hκ := κLemma9_pos
  have hC := CLemma9_pos
  have hδ := lowConsts9.δ_pos
  have hγ := lowConsts9.γ_pos
  exact lt_min c0Lemma9_pos (by positivity)

theorem c0Full_le : c0Full ≤ c0Lemma9 :=
  min_le_left _ _

/-- Cauchy–Schwarz over the finite coordinates and the compact gate family. -/
theorem abs_integral_inner_le {Θ Ω : Type*} [MeasurableSpace Θ] [TopologicalSpace Θ]
    [CompactSpace Θ] [OpensMeasurableSpace Θ] [Fintype Ω] (μ : Measure Θ)
    [IsFiniteMeasure μ] {x y : Θ → Ω → ℂ} (hx : Continuous x) (hy : Continuous y) :
    |∫ θ, (star (x θ) ⬝ᵥ y θ).re ∂μ| ≤ LC.L2 μ x * LC.L2 μ y := by
  have cx := (LC.LCResponseAux.continuous_sum_normSq hx).sqrt
  have cy := (LC.LCResponseAux.continuous_sum_normSq hy).sqrt
  have hxy : Continuous (fun θ => (star (x θ) ⬝ᵥ y θ).re) :=
    Complex.continuous_re.comp (hx.star.dotProduct hy)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (LC.integrable_compact_of_continuous μ hxy.norm)
    (LC.integrable_compact_of_continuous μ (cx.mul cy)) ?_).trans ?_
  · intro θ
    dsimp only [Pi.mul_apply]
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (LC.LCResponseAux.norm_star_dotProduct_le _ _)
  · have h := LC.LCResponseAux.integral_mul_le_sqrt μ cx cy
    have hs (v : Ω → ℂ) : Real.sqrt (∑ i, ‖v i‖ ^ 2) ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [hs] at h
    exact h

private theorem absorb_aux {κ C δ γ b ε : ℝ} (hκ : 0 < κ) (hC : 0 < C)
    (hδ : 0 < δ) (hγ : 0 < γ) (hb : 0 < b)
    (he : ε ≤ ((κ ^ 2 * δ) / (4 * C ^ 2 * γ ^ 2)) * (δ / b) * (γ / b) ^ 2) :
    Real.sqrt ε * (C * Real.sqrt b) ≤ κ * (δ / b) / 2 := by
  refine (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt he) (by positivity)).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow C, Real.sq_sqrt hb.le]
  apply le_of_eq
  field_simp
  ring

/-- At the strengthened absolute threshold the wrong-control error consumes
at most half of the tagged-pair contribution. -/
theorem absorb_wrong_control {b ε : ℝ} (hb : 1 ≤ b)
    (hsmall : ε ≤ c0Full * (lowConsts9.δ / b) * (lowConsts9.γ / b) ^ 2) :
    Real.sqrt ε * (CLemma9 * Real.sqrt b) ≤ κLemma9 * (lowConsts9.δ / b) / 2 := by
  have hb' : 0 < b := zero_lt_one.trans_le hb
  refine absorb_aux κLemma9_pos CLemma9_pos lowConsts9.δ_pos lowConsts9.γ_pos hb'
    (hsmall.trans ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg lowConsts9.δ_pos.le hb'.le))
    (sq_nonneg _)

end

end Indefinite.LApp.LowFull
