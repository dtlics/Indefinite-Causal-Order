import Indefinite.LBTwoDevice
import Indefinite.BlockTest

/-!
# Sampling the switch control on a single input

The unnumbered corollary in the noise section. The same ordinary adaptive
circuit must sample the control bit on every fixed basis and on the
fresh-basis channel. The target is the Born law of the switch on the
plus control and maximally mixed data. False denotes the minus outcome.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 500000

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment
local notation "QTree" => ICO.BudgetQueryTree.Tree

namespace Indefinite.V2
noncomputable section
open Indefinite.OLB

variable {d q : ℕ} [NeZero d] {M : Type} [Fintype M] [DecidableEq M]
  {I : Type} [Fintype I] [DecidableEq I]

/-- Total variation between the circuit's output bit and the actual switch law. -/
def binaryControlTV (T : QTree (Fin d × M) Bool q PUnit)
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) : ℝ :=
  (∑ b : Bool, |(circuitState T K K hK hK b b).re -
    ((controlMeasurement (n := Fin d)).prob (switchedState K K hK hK mixedState) b : ℝ)|) / 2

/-- For a two-point law the entire total variation is visible on the minus event. -/
theorem binaryControlTV_eq_abs_minus (T : QTree (Fin d × M) Bool q PUnit)
    (K : I → CMatrix (Fin d)) (hK : ∑ i, (K i)ᴴ * K i = 1) :
    binaryControlTV T K hK =
      |(circuitState T K K hK hK false false).re - minusProbability K K hK hK| := by
  have hsum := (controlMeasurement (n := Fin d)).sum_prob (switchedState K K hK hK mixedState)
  rw [Fintype.sum_bool] at hsum
  have ht : ((controlMeasurement (n := Fin d)).prob
      (switchedState K K hK hK mixedState) true : ℝ) +
      ((controlMeasurement (n := Fin d)).prob
      (switchedState K K hK hK mixedState) false : ℝ) = 1 := by
    exact_mod_cast hsum
  have hx := congrArg Complex.re (circuitState_trace T K K hK hK)
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, Complex.add_re, Complex.one_re] at hx
  have he : (circuitState T K K hK hK true true).re -
      ((controlMeasurement (n := Fin d)).prob
      (switchedState K K hK hK mixedState) true : ℝ) =
      -((circuitState T K K hK hK false false).re -
      ((controlMeasurement (n := Fin d)).prob
      (switchedState K K hK hK mixedState) false : ℝ)) := by linarith
  unfold binaryControlTV minusProbability
  rw [Fintype.sum_bool, he, abs_neg]
  ring

private theorem hpOne : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩

/-- At p = 1, sampling to tolerance ξ on each instance, before averaging. -/
def SamplesControlBit (T : QTree (Fin d × M) Bool q PUnit) (ξ : ℝ) : Prop :=
  (∀ U : Matrix.unitaryGroup (Fin d) ℂ,
    binaryControlTV T (promiseDephasingKraus 1 (U : CMatrix (Fin d)))
      (promiseDephasingKraus_complete hpOne U) ≤ ξ) ∧
  binaryControlTV T (promiseDepolarizingKraus (n := Fin d) 1)
      (promiseDepolarizingKraus_complete hpOne) ≤ ξ

/-- Ordinary output with a single basis held fixed throughout the circuit. -/
def fixedBitState (T : QTree (Fin d × M) Bool q PUnit)
    (U : Matrix.unitaryGroup (Fin d) ℂ) : CMatrix Bool :=
  circuitState T (promiseDephasingKraus 1 (U : CMatrix (Fin d)))
    (promiseDephasingKraus 1 (U : CMatrix (Fin d)))
    (promiseDephasingKraus_complete hpOne U) (promiseDephasingKraus_complete hpOne U)

/-- Ordinary output with an independently redrawn basis at each call. -/
def freshBitState (T : QTree (Fin d × M) Bool q PUnit) : CMatrix Bool :=
  circuitState T (promiseDepolarizingKraus (n := Fin d) 1)
    (promiseDepolarizingKraus (n := Fin d) 1)
    (promiseDepolarizingKraus_complete hpOne) (promiseDepolarizingKraus_complete hpOne)

/-- Probability of reporting minus in the fresh model minus its fixed-basis Haar mean. -/
def samplerMinusGap (T : QTree (Fin d × M) Bool q PUnit) : ℝ :=
  (freshBitState T false false).re -
    ∫ U, (fixedBitState T U false false).re ∂(unitaryHaarMeasure (a := Fin d))

omit [NeZero d] in
private theorem fixedBitState_continuous (T : QTree (Fin d × M) Bool q PUnit) :
    Continuous (fixedBitState T) :=
  circuitState_continuous T
    (fun U : Matrix.unitaryGroup (Fin d) ℂ => promiseDephasingKraus 1 (U : CMatrix (Fin d)))
    (fun U : Matrix.unitaryGroup (Fin d) ℂ => promiseDephasingKraus 1 (U : CMatrix (Fin d)))
    (fun U => promiseDephasingKraus_complete hpOne U)
    (fun U => promiseDephasingKraus_complete hpOne U)
    (fun i => promiseDephasingKraus_continuous 1 i)
    (fun i => promiseDephasingKraus_continuous 1 i)

/-- The finite-dimensional sampling gap, with one error term per model. -/
theorem control_bit_sampler_gap (hd : 2 ≤ d) (T : QTree (Fin d × M) Bool q PUnit)
    {ξ : ℝ} (h : SamplesControlBit T ξ) :
    ((d : ℝ) - 1) / (2 * (d + 1)) - 2 * ξ ≤ samplerMinusGap T := by
  haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hfixed : ∀ U, (fixedBitState T U false false).re ≤ ξ := by
    intro U
    have h0 := h.1 U
    have hK := ofKraus_promiseDephasingKraus hpOne (U : CMatrix (Fin d))
    rw [binaryControlTV_eq_abs_minus, minusProbability_promiseDephasing hpOne U _ _ _ _ hK hK,
      sub_zero] at h0
    exact le_trans (le_abs_self _) h0
  have hfresh := h.2
  have hK := ofKraus_promiseDepolarizingKraus (n := Fin d) hpOne
  rw [binaryControlTV_eq_abs_minus, minusProbability_promiseDepolarizing hpOne _ _ _ _ hK hK,
    Fintype.card_fin] at hfresh
  have he : -ξ ≤ (freshBitState T false false).re -
      1 ^ 2 / 2 * (((d : ℝ) - 1) / (d + 1)) := (abs_le.mp hfresh).1
  have hc := (fixedBitState_continuous T).matrix_elem false false
  have hm := integral_mono (μ := unitaryHaarMeasure (a := Fin d))
    (integrable_haar_of_continuous (Complex.continuous_re.comp hc)) (integrable_const ξ) hfixed
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Function.comp_apply] at hm
  have hid : ((d : ℝ) - 1) / (2 * (d + 1)) =
      1 ^ 2 / 2 * (((d : ℝ) - 1) / (d + 1)) := by
    field_simp
  unfold samplerMinusGap
  rw [hid]
  linarith only [he, hm]

/-- A uniform comparison bound for the reported bit of any ordinary adaptive circuit. -/
theorem control_bit_sampler_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} [NeZero d] {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
      (T : QTree (Fin d × M) Bool q PUnit), |samplerMinusGap T| ≤ C * q / Real.sqrt d := by
  obtain ⟨C, hC, h⟩ := noisy_same_bound
  refine ⟨C + 1, by positivity, ?_⟩
  intro d _ q M _ _ T
  have hc := (fixedBitState_continuous T).matrix_elem false false
  have hint : Integrable (fun U => fixedBitState T U false false)
      (unitaryHaarMeasure (a := Fin d)) := integrable_haar_of_continuous hc
  have h0 := abs_re_apply_le_traceNorm
    (avg (unitaryHaarMeasure (a := Fin d)) (fixedBitState T) - freshBitState T) false
  rw [Matrix.sub_apply, Complex.sub_re, abs_sub_comm, re_avg_apply _ hint] at h0
  have h1 := h hpOne T
  rw [mul_one] at h1
  exact h0.trans (h1.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)))

/-- For every fixed ξ < 1/4 the worst-case ordinary query budget grows at least as √d. -/
theorem control_bit_sampler_lower_bound {ξ : ℝ} (hξ : ξ < 1 / 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, ∀ (d : ℕ) [NeZero d], d₀ ≤ d →
      ∀ {q : ℕ} {M : Type} [Fintype M] [DecidableEq M]
        (T : QTree (Fin d × M) Bool q PUnit),
        SamplesControlBit T ξ → c * Real.sqrt d ≤ q := by
  obtain ⟨C, hC, hcomp⟩ := control_bit_sampler_comparison
  have ha : 0 < 1 / 4 - ξ := sub_pos.mpr hξ
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / (1 / 4 - ξ))
  refine ⟨(1 / 4 - ξ) / C, div_pos ha hC, max 2 D, ?_⟩
  intro d _ hd q M _ _ T h
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hdD : D ≤ d := (le_max_right _ _).trans hd
  have hD' : (D : ℝ) ≤ d := by exact_mod_cast hdD
  have hsmall : 1 / ((d : ℝ) + 1) ≤ 1 / 4 - ξ := by
    rw [div_le_iff₀ (by positivity)]
    have hlarge : 1 / (1 / 4 - ξ) < (d : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ ha] at hlarge
    linarith
  have hid : ((d : ℝ) - 1) / (2 * (d + 1)) = 1 / 2 - 1 / ((d : ℝ) + 1) := by
    field_simp
    ring
  have hgap := (control_bit_sampler_gap hd2 T h).trans
    ((le_abs_self _).trans (hcomp T))
  rw [hid] at hgap
  have hlow : 1 / 4 - ξ ≤ C * q / Real.sqrt d := by linarith only [hgap, hsmall]
  have hs : 0 < Real.sqrt (d : ℝ) := by positivity
  rw [le_div_iff₀ hs] at hlow
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  linarith

end
end Indefinite.V2
