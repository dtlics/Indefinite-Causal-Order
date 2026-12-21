import Indefinite.LBContinuity
import Indefinite.TwoDevices

/-!
# Ordinary lower bounds (blueprint), part 9: from acceptance probabilities to trace distance

"Success at least `2/3` on every instance requires distance at least `1/3`" (Section 5.2), and for
two devices: "for identical bases the disturbance is zero.  For independent bases
`E[1 - MED²(U,V)] = 2/(d+1)` ... Thus `MED² ≥ 1 - 1/√d` except with probability `O(1/√d)`.  A
test distinguishing zero from squared disturbance at least `1/4` with success `2/3` would
separate the mean outputs by at least `1/3 - o(1)`" (Appendix I).

* `med2_self` : `MED²(U,U) = 0` (as in the private `TwoDevices.med2_self`:
  `ICO.LudersPromise.basis_interference` and `ICO.SwitchObservable.hidden_basis_high`);
* `exists_med2_ge` : for `d ≥ 2` some pair has `MED² ≥ 1/4` (otherwise `1 - MED² > 3/4`
  everywhere, against `mean_one_sub_med2`: `2/(d+1) ≤ 2/3`; a function with nonzero integral is
  integrable, `MeasureTheory.Integrable.of_integral_ne_zero`, or use
  `ICO.LudersPromise.basis_interference_continuous`);
* `single_gap` : mean acceptance `≥ 2/3` against acceptance `≤ 1/3` gives trace distance `≥ 1/3`
  (`re_avg_apply`, `re_sub_le_traceNorm`, `integral_mono`);
* `pair_gap` : the two-device version, with the exceptional set of `med2_large_whp`
  (`integral_le_add_measureReal`; for `d ≥ 2`, `1 - 1/√d ≥ 1/4`).

Difficulty: `pair_gap` medium; the rest easy.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable

namespace Indefinite
namespace OLB
noncomputable section

theorem med2_self {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix.unitaryGroup n ℂ) : med2 (U : CMatrix n) U = 0 := by
  have h := hidden_basis_high (U : Matrix n n ℂ) U.2.1 U.2.2
  rw [ICO.LudersPromise.basis_interference] at h
  unfold med2
  rw [h, sub_self]

theorem exists_med2_ge {d : ℕ} (hd : 2 ≤ d) :
    ∃ U V : Matrix.unitaryGroup (Fin d) ℂ, 1 / 4 ≤ med2 (U : CMatrix (Fin d)) V := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hmean := mean_one_sub_med2 (n := Fin d)
  rw [Fintype.card_fin] at hmean
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hint := Integrable.of_integral_ne_zero (ne_of_eq_of_ne hmean (by positivity))
  have hle := integral_mono (integrable_const (3 / 4 : ℝ)) hint
    (fun UV => show (3 / 4 : ℝ) ≤ 1 - med2 (UV.1 : Matrix (Fin d) (Fin d) ℂ) UV.2 by
      linarith [hcon UV.1 UV.2])
  rw [hmean] at hle
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  rw [le_div_iff₀ (by positivity)] at hle
  linarith

/-- **Distinguishing requires distance.**  If every state `f U` accepts with probability at
least `2/3` and `σ` with probability at most `1/3`, then the average of `f` is at trace-norm
distance at least `1/3` from `σ`. -/
theorem single_gap {d : ℕ} [NeZero d] (f : Matrix.unitaryGroup (Fin d) ℂ → CMatrix Bool)
    (hf : Continuous f) (hyes : ∀ U, 2 / 3 ≤ (f U true true).re) (σ : CMatrix Bool)
    (hno : (σ true true).re ≤ 1 / 3) :
    1 / 3 ≤ traceNorm (avg (unitaryHaarMeasure (a := Fin d)) f - σ) := by
  have hc : Continuous (fun U => f U true true) := hf.matrix_elem true true
  have hint : Integrable (fun U => f U true true) (unitaryHaarMeasure (a := Fin d)) :=
    integrable_haar_of_continuous hc
  have hintre : Integrable (fun U => (f U true true).re) (unitaryHaarMeasure (a := Fin d)) :=
    integrable_haar_of_continuous (Complex.continuous_re.comp hc)
  have hre : (avg (unitaryHaarMeasure (a := Fin d)) f true true).re =
      ∫ U, (f U true true).re ∂(unitaryHaarMeasure (a := Fin d)) :=
    re_avg_apply _ hint
  have hge : (2 / 3 : ℝ) ≤ ∫ U, (f U true true).re ∂(unitaryHaarMeasure (a := Fin d)) := by
    have h := integral_mono (μ := unitaryHaarMeasure (a := Fin d))
      (integrable_const (2 / 3 : ℝ)) hintre hyes
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  have hgap := re_sub_le_traceNorm (avg (unitaryHaarMeasure (a := Fin d)) f) σ true
  linarith

/-- **Two devices: the mean outputs are separated by `1/3 - o(1)`.**  Equal bases accept with
probability at least `2/3`; independent Haar bases have `MED² ≥ 1 - 1/√d ≥ 1/4`, hence accept with
probability at most `1/3`, except with probability at most `2√d/(d+1)` (`med2_large_whp`). -/
theorem pair_gap {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (f : Matrix.unitaryGroup (Fin d) ℂ × Matrix.unitaryGroup (Fin d) ℂ → CMatrix Bool)
    (hf : Continuous f) (h01 : ∀ x, (f x true true).re ∈ Set.Icc (0 : ℝ) 1)
    (hsame : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, 2 / 3 ≤ (f (U, U) true true).re)
    (hfar : ∀ U V : Matrix.unitaryGroup (Fin d) ℂ, 1 / 4 ≤ med2 (U : CMatrix (Fin d)) V →
      (f (U, V) true true).re ≤ 1 / 3)
    (σ : CMatrix Bool) :
    1 / 3 - 2 * Real.sqrt d / (d + 1) ≤
      traceNorm (avg (unitaryHaarMeasure (a := Fin d)) (fun U => f (U, U)) - σ) +
        traceNorm (avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d)))
          f - σ) := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hc : Continuous (fun x => f x true true) := hf.matrix_elem true true
  have hcd : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => f (U, U) true true) :=
    hc.comp (continuous_id.prodMk continuous_id)
  -- identical bases: mean acceptance at least `2/3`
  have hintd : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ => f (U, U) true true)
      (unitaryHaarMeasure (a := Fin d)) := integrable_haar_of_continuous hcd
  have hintdre : Integrable (fun U : Matrix.unitaryGroup (Fin d) ℂ => (f (U, U) true true).re)
      (unitaryHaarMeasure (a := Fin d)) :=
    integrable_haar_of_continuous (Complex.continuous_re.comp hcd)
  have hred : (avg (unitaryHaarMeasure (a := Fin d)) (fun U => f (U, U)) true true).re =
      ∫ U, (f (U, U) true true).re ∂(unitaryHaarMeasure (a := Fin d)) :=
    re_avg_apply _ hintd
  have hge : (2 / 3 : ℝ) ≤ ∫ U, (f (U, U) true true).re ∂(unitaryHaarMeasure (a := Fin d)) := by
    have h := integral_mono (μ := unitaryHaarMeasure (a := Fin d))
      (integrable_const (2 / 3 : ℝ)) hintdre hsame
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  -- independent bases: mean acceptance at most `1/3 + 2√d/(d+1)`
  have hintp : Integrable (fun x => f x true true)
      ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) :=
    integrable_haar_prod_of_continuous hc
  have hintpre : Integrable (fun x => (f x true true).re)
      ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) :=
    integrable_haar_prod_of_continuous (Complex.continuous_re.comp hc)
  have hrep : (avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d)))
      f true true).re = ∫ x, (f x true true).re
        ∂((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) :=
    re_avg_apply _ hintp
  have hwhp := med2_large_whp (n := Fin d)
  simp only [Fintype.card_fin] at hwhp
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsqrt : (4 / 3 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt' (by norm_num)]
    calc (4 / 3 : ℝ) ^ 2 = 16 / 9 := by norm_num
      _ ≤ 2 := by norm_num
      _ ≤ d := hdR
  have hinv : 1 / Real.sqrt d ≤ 3 / 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hle : ∫ x, (f x true true).re
      ∂((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) ≤
      1 / 3 + ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))).real
        {UV | med2 (UV.1 : Matrix (Fin d) (Fin d) ℂ) UV.2 < 1 - 1 / Real.sqrt d} := by
    refine integral_le_add_measureReal _ hintpre (fun x => (h01 x).1) (fun x => (h01 x).2)
      (by norm_num) _ ?_
    intro x hx
    simp only [Set.mem_setOf_eq, not_lt] at hx
    exact hfar x.1 x.2 (by linarith)
  -- the two acceptance gaps
  have hgap1 := re_sub_le_traceNorm
    (avg (unitaryHaarMeasure (a := Fin d)) (fun U => f (U, U))) σ true
  have hgap2 := abs_re_apply_le_traceNorm
    (avg ((unitaryHaarMeasure (a := Fin d)).prod (unitaryHaarMeasure (a := Fin d))) f - σ) true
  rw [Matrix.sub_apply, Complex.sub_re] at hgap2
  have hgap2' := (abs_le.mp hgap2).1
  linarith

end
end OLB
end Indefinite
