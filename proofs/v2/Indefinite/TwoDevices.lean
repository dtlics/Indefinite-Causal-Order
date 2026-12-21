import Indefinite.BlockTest

/-!
# Two measurement devices (Appendix "Two measurement devices and an ordinary test", first part)

Each device measures in its own fixed basis `U` or `V` with probability `p` and otherwise does
nothing (`E_{p,U}`, `E_{p,V}`).

* `two_device_blocks` : switching a block of `m` calls to the first device with a block of `m`
  calls to the second gives `2 Pr[X_C = -1] = s² MED²(U,V)` with `s = 1 - (1-p)^m`;
  `two_device_strength` : `s ≥ 1 - e^{-1}` for `m = ⌈1/p⌉`.
* `med2_estimate` : the estimate `2F/s²` from `r ≥ 23/δ²` independent trials (`F` the fraction of
  trials with `X_C = -1`) is within `δ` of `MED²(U,V)` with probability at least `2/3`; this uses
  `2r⌈1/p⌉` calls, `O(1/p)` for fixed accuracy `δ`.
* `mean_one_sub_med2`, `med2_large_whp` : for independent Haar bases
  `E[1 - MED²(U,V)] = 2/(d+1)`, so `MED² ≥ 1 - 1/√d` except with probability `≤ 2√d/(d+1)`.
* `visibility_coin_mixture` : two independent draws from the fair-coin mixture of `Δ_U` and `Δ_V`
  have mean squared disturbance `MED²(U,V)/2`.

The lower bounds of this appendix (an ordinary circuit needs `Ω(√d/p)` calls to tell equal bases
from independent ones, also for the coin device) are in `Indefinite.OrdinaryLowerBound`
(`two_device_lower_bound`, `coin_mixture_lower_bound`); the ordinary test matching them is
`Indefinite.OrdinaryTest`; the call count of `med2_estimate` is in `Indefinite.NoiseExtras`.
-/

open scoped ComplexOrder MatrixOrder
open Matrix QIT MeasureTheory ICO.SwitchObservable ICO.SwitchExperiment ICO.SwitchSampling

namespace Indefinite
noncomputable section

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem id_isTracePreserving :
    MatrixMap.IsTracePreserving (LinearMap.id : MatrixMap n n) :=
  fun _ => rfl

/-- Switching blocks of `m` calls to the two devices: `2 Pr[X_C = -1] = s² MED²(U,V)`. -/
theorem two_device_blocks [Nonempty n] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U V : Matrix.unitaryGroup n ℂ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (hKU : MatrixMap.ofKraus K = promiseDephasing p (U : Matrix n n ℂ))
    (hLV : MatrixMap.ofKraus L = promiseDephasing p (V : Matrix n n ℂ)) (m : ℕ) :
    2 * minusProbability (blockKraus K m) (blockKraus L m) (blockKraus_complete K hK m)
        (blockKraus_complete L hL m) =
      (1 - (1 - p) ^ m) ^ 2 * med2 (U : Matrix n n ℂ) V := by
  rw [two_minusProbability_eq_visibility, ofKraus_blockKraus, ofKraus_blockKraus, hKU, hLV,
    promiseDephasing_pow, promiseDephasing_pow]
  unfold promiseDephasing
  rw [visibility_convex_left, visibility_convex_right, visibility_convex_right,
    visibility_id_left _ id_isTracePreserving,
    visibility_id_left _ (dephasing_isTracePreserving V),
    visibility_id_right _ (dephasing_isTracePreserving U),
    visibility_dephasing_dephasing]
  ring

theorem two_device_strength {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    1 - Real.exp (-1) ≤ 1 - (1 - p) ^ blockLength p := by
  have hm : 1 / p ≤ (blockLength p : ℝ) := by
    unfold blockLength
    exact Nat.le_ceil _
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
  have h3 : (1 - p) ^ blockLength p ≤ Real.exp (-p) ^ blockLength p :=
    pow_le_pow_left₀ h1 h2 _
  have h4 : Real.exp (-p) ^ blockLength p = Real.exp (-(p * blockLength p)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h5 : 1 ≤ p * blockLength p := by
    rw [div_le_iff₀ hp0, mul_comm] at hm
    exact hm
  have h6 : Real.exp (-(p * blockLength p)) ≤ Real.exp (-1) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

/-- The fraction of trials with `X_C = -1`. -/
def minusFraction {r : ℕ} (ω : Fin r → Bool) : ℝ := (∑ i, (1 - outcome i ω)) / r

/-- Numerical core of `med2_estimate`: `2 e^{-2 r η²} ≤ 1/3` for `η = δ s²/2`, `s ≥ 0.632`,
`r δ² ≥ 23`. -/
private theorem two_exp_le_third {r s δ : ℝ} (hs : 0.632 ≤ s) (hδ : 0 < δ)
    (hr : 23 / δ ^ 2 ≤ r) :
    2 * Real.exp (-2 * r * (δ * s ^ 2 / 2) ^ 2) ≤ 1 / 3 := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h23 : 23 ≤ r * δ ^ 2 := by
    rw [div_le_iff₀ hδ2] at hr
    exact hr
  have hs4 : (0.632 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hs 4
  have hs4' : (0.1595 : ℝ) ≤ s ^ 4 := le_trans (by norm_num) hs4
  have hexpo : -2 * r * (δ * s ^ 2 / 2) ^ 2 ≤ -(9 / 5) := by
    have heq : -2 * r * (δ * s ^ 2 / 2) ^ 2 = -((r * δ ^ 2) * s ^ 4) / 2 := by ring
    rw [heq]
    have : (23 : ℝ) * 0.1595 ≤ (r * δ ^ 2) * s ^ 4 :=
      mul_le_mul h23 hs4' (by norm_num) (by linarith)
    linarith
  have h6 : (6 : ℝ) ≤ Real.exp (9 / 5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 5) 8
    norm_num [Finset.sum_range_succ] at h
    linarith
  have h7 : Real.exp (-(9 / 5)) ≤ 1 / 6 := by
    calc Real.exp (-(9 / 5)) = 1 / Real.exp (9 / 5) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h6
  have h8 := Real.exp_le_exp.mpr hexpo
  linarith

/-- A trial record whose estimate `2F/s²` is `δ`-far from `med` has an outcome count
`η = δ s²/2`-far (relative to `r`) from its mean `r q`, where `s² med = 2(1-q)`. -/
private theorem fraction_event {r : ℕ} (hr : 0 < r) (q s med δ : ℝ) (hs : 0 < s)
    (hmed : s ^ 2 * med = 2 * (1 - q)) (ω : Fin r → Bool)
    (hω : δ ≤ |2 * minusFraction ω / s ^ 2 - med|) :
    (r : ℝ) * (q + δ * s ^ 2 / 2) ≤ ∑ i, outcome i ω ∨
      (∑ i, outcome i ω) ≤ (r : ℝ) * (q - δ * s ^ 2 / 2) := by
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hs2 : 0 < s ^ 2 := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, outcome i ω := ⟨_, rfl⟩
  rw [← hS]
  have hF : minusFraction ω = 1 - S / r := by
    unfold minusFraction
    rw [Finset.sum_sub_distrib, ← hS]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [sub_div, div_self hrpos.ne']
  have hmed' : med = 2 * (1 - q) / s ^ 2 :=
    eq_div_of_mul_eq hs2.ne' (by rw [mul_comm]; exact hmed)
  rw [hF, hmed'] at hω
  have key : 2 * (1 - S / r) / s ^ 2 - 2 * (1 - q) / s ^ 2 = (2 / s ^ 2) * (q - S / r) := by
    ring
  rw [key, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / s ^ 2)] at hω
  have h2 : δ * s ^ 2 / 2 ≤ |q - S / r| := by
    have hs2' : s ^ 2 ≠ 0 := hs2.ne'
    calc δ * s ^ 2 / 2 = s ^ 2 / 2 * δ := by ring
      _ ≤ s ^ 2 / 2 * (2 / s ^ 2 * |q - S / r|) :=
        mul_le_mul_of_nonneg_left hω (by positivity)
      _ = |q - S / r| := by field_simp
  have hSr : S = r * (S / r) := by
    have hr' : (r : ℝ) ≠ 0 := hrpos.ne'
    field_simp
  rcases le_abs'.mp h2 with h | h
  · left
    rw [hSr]
    exact mul_le_mul_of_nonneg_left (by linarith) hrpos.le
  · right
    rw [hSr]
    exact mul_le_mul_of_nonneg_left (by linarith) hrpos.le

/-- Hoeffding bound for the estimate `2F/s²` of `med` with `s² med = 2(1-q)`. -/
private theorem estimate_aux {r : ℕ} (q : NNReal) (hq : q ≤ 1) {s med δ : ℝ}
    (hs : 0.632 ≤ s) (hδ : 0 < δ) (hr : 23 / δ ^ 2 ≤ r)
    (hmed : s ^ 2 * med = 2 * (1 - (q : ℝ))) :
    (repetitions r q hq).real {ω | δ ≤ |2 * minusFraction ω / s ^ 2 - med|} ≤ 1 / 3 := by
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hr0 : 0 < r := by exact_mod_cast hrpos
  have hspos : 0 < s := by linarith
  have hηpos : 0 < δ * s ^ 2 / 2 := by positivity
  have hsub : {ω : Fin r → Bool | δ ≤ |2 * minusFraction ω / s ^ 2 - med|} ⊆
      {ω | (r : ℝ) * ((q : ℝ) + δ * s ^ 2 / 2) ≤ ∑ i, outcome i ω} ∪
        {ω | (∑ i, outcome i ω) ≤ (r : ℝ) * ((q : ℝ) - δ * s ^ 2 / 2)} :=
    fun ω hω => fraction_event hr0 (q : ℝ) s med δ hspos hmed ω hω
  have hind := outcomes_independent r q hq
  have hmeas : ∀ i, AEMeasurable (outcome (m := r) i) (repetitions r q hq) :=
    fun i => (outcome_measurable i).aemeasurable
  have hbd : ∀ i, ∀ᵐ ω ∂(repetitions r q hq), outcome (m := r) i ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun i => Filter.Eventually.of_forall (outcome_bounded i)
  have hmean : ∀ i, (∫ ω, outcome (m := r) i ω ∂(repetitions r q hq)) = (q : ℝ) :=
    outcome_mean q hq
  have hup := ICO.SwitchStatistics.upper_tail hr0 (outcome (m := r)) hind hmeas hbd (q : ℝ)
    (δ * s ^ 2 / 2) hmean hηpos.le
  have hlo := ICO.SwitchStatistics.lower_tail hr0 (outcome (m := r)) hind hmeas hbd (q : ℝ)
    (δ * s ^ 2 / 2) hmean hηpos.le
  have hnum := two_exp_le_third hs hδ hr
  calc (repetitions r q hq).real {ω | δ ≤ |2 * minusFraction ω / s ^ 2 - med|}
      ≤ (repetitions r q hq).real
          ({ω | (r : ℝ) * ((q : ℝ) + δ * s ^ 2 / 2) ≤ ∑ i, outcome i ω} ∪
            {ω | (∑ i, outcome i ω) ≤ (r : ℝ) * ((q : ℝ) - δ * s ^ 2 / 2)}) :=
        measureReal_mono hsub
    _ ≤ (repetitions r q hq).real
            {ω | (r : ℝ) * ((q : ℝ) + δ * s ^ 2 / 2) ≤ ∑ i, outcome i ω} +
          (repetitions r q hq).real
            {ω | (∑ i, outcome i ω) ≤ (r : ℝ) * ((q : ℝ) - δ * s ^ 2 / 2)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * (r : ℝ) * (δ * s ^ 2 / 2) ^ 2) +
          Real.exp (-2 * (r : ℝ) * (δ * s ^ 2 / 2) ^ 2) := add_le_add hup hlo
    _ ≤ 1 / 3 := by linarith

/-- Estimating `MED²(U,V)` to additive accuracy `δ` with probability `≥ 2/3` from `r ≥ 23/δ²`
trials of the block switch (`2r⌈1/p⌉` calls). -/
theorem med2_estimate [Nonempty n] {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (U V : Matrix.unitaryGroup n ℂ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (K : ι → Matrix n n ℂ) (L : κ → Matrix n n ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (hL : ∑ j, (L j)ᴴ * L j = 1)
    (hKU : MatrixMap.ofKraus K = promiseDephasing p (U : Matrix n n ℂ))
    (hLV : MatrixMap.ofKraus L = promiseDephasing p (V : Matrix n n ℂ))
    {δ : ℝ} (hδ : 0 < δ) (r : ℕ) (hr : 23 / δ ^ 2 ≤ r) :
    (repetitions r ((controlMeasurement (n := n)).prob
        (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
          (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState) true)
        (POVM.prob_le_one _ _ _)).real
      {ω | δ ≤ |2 * minusFraction ω / (1 - (1 - p) ^ blockLength p) ^ 2 -
        med2 (U : Matrix n n ℂ) V|} ≤ 1 / 3 := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1⟩
  have hblocks := two_device_blocks hp U V K L hK hL hKU hLV (blockLength p)
  unfold minusProbability at hblocks
  have hsum := (controlMeasurement (n := n)).sum_prob
    (switchedState (blockKraus K (blockLength p)) (blockKraus L (blockLength p))
      (blockKraus_complete K hK _) (blockKraus_complete L hL _) mixedState)
  rw [Fintype.sum_bool] at hsum
  have hsumR := congrArg (fun x : NNReal => (x : ℝ)) hsum
  simp only [NNReal.coe_add, NNReal.coe_one] at hsumR
  have hs := two_device_strength hp0 hp1
  have he : Real.exp (-1) < 0.368 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 8
    norm_num [Finset.sum_range_succ] at h
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_lt_iff₀ (Real.exp_pos _)).2
    linarith
  have hs632 : (0.632 : ℝ) ≤ 1 - (1 - p) ^ blockLength p := by linarith
  refine estimate_aux _ _ hs632 hδ hr ?_
  linarith

/-- `1 - MED²(U,V)` is the interference of the two hidden basis measurements. -/
private theorem one_sub_med2_eq [Nonempty n] (U V : Matrix n n ℂ) :
    1 - med2 U V = interference (basisProjection U) (basisProjection V) := by
  rw [ICO.LudersPromise.basis_interference]
  unfold med2
  ring

/-- For independent Haar bases, `E[1 - MED²(U,V)] = 2/(d+1)`. -/
theorem mean_one_sub_med2 [Nontrivial n] :
    ∫ UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ,
        (1 - med2 (UV.1 : Matrix n n ℂ) UV.2)
        ∂(unitaryHaarMeasure (a := n)).prod (unitaryHaarMeasure (a := n)) =
      2 / (Fintype.card n + 1) := by
  simp_rw [one_sub_med2_eq]
  exact ICO.LudersPromise.independent_basis_interference_average

/-- `MED²(U,V) ≥ 1 - 1/√d` except with probability at most `2√d/(d+1)`. -/
theorem med2_large_whp [Nontrivial n] :
    ((unitaryHaarMeasure (a := n)).prod (unitaryHaarMeasure (a := n))).real
        {UV | med2 (UV.1 : Matrix n n ℂ) UV.2 < 1 - 1 / Real.sqrt (Fintype.card n)} ≤
      2 * Real.sqrt (Fintype.card n) / (Fintype.card n + 1) := by
  have hd : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hsq : 0 < Real.sqrt (Fintype.card n) := Real.sqrt_pos.mpr hd
  have hint := (ICO.LudersPromise.basis_interference_continuous (A := n)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
    (μ := (unitaryHaarMeasure (a := n)).prod (unitaryHaarMeasure (a := n)))
  have hnon : 0 ≤ᵐ[(unitaryHaarMeasure (a := n)).prod (unitaryHaarMeasure (a := n))]
      fun UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ =>
        interference (basisProjection (UV.1 : Matrix n n ℂ))
          (basisProjection (UV.2 : Matrix n n ℂ)) :=
    Filter.Eventually.of_forall (fun UV => ICO.LudersPromise.basis_interference_nonneg _ _)
  have hh := mul_meas_ge_le_integral_of_nonneg hnon hint (1 / Real.sqrt (Fintype.card n))
  rw [ICO.LudersPromise.independent_basis_interference_average] at hh
  have hsub : {UV : Matrix.unitaryGroup n ℂ × Matrix.unitaryGroup n ℂ |
      med2 (UV.1 : Matrix n n ℂ) UV.2 < 1 - 1 / Real.sqrt (Fintype.card n)} ⊆
      {UV | 1 / Real.sqrt (Fintype.card n) ≤
        interference (basisProjection (UV.1 : Matrix n n ℂ))
          (basisProjection (UV.2 : Matrix n n ℂ))} := by
    intro UV hUV
    simp only [Set.mem_setOf_eq] at hUV ⊢
    rw [← one_sub_med2_eq]
    linarith
  have hm := measureReal_mono
    (μ := (unitaryHaarMeasure (a := n)).prod (unitaryHaarMeasure (a := n))) hsub
  have key : ∀ P : ℝ, 1 / Real.sqrt (Fintype.card n) * P ≤ 2 / (Fintype.card n + 1) →
      P ≤ 2 * Real.sqrt (Fintype.card n) / (Fintype.card n + 1) := by
    intro P hP
    have e : Real.sqrt (Fintype.card n) * (1 / Real.sqrt (Fintype.card n) * P) = P := by
      rw [← mul_assoc, mul_one_div_cancel hsq.ne', one_mul]
    calc P = Real.sqrt (Fintype.card n) * (1 / Real.sqrt (Fintype.card n) * P) := e.symm
      _ ≤ Real.sqrt (Fintype.card n) * (2 / (Fintype.card n + 1)) :=
        mul_le_mul_of_nonneg_left hP hsq.le
      _ = 2 * Real.sqrt (Fintype.card n) / (Fintype.card n + 1) := by ring
  exact hm.trans (key _ hh)

private theorem med2_self [Nonempty n] (U : Matrix.unitaryGroup n ℂ) :
    med2 (U : Matrix n n ℂ) U = 0 := by
  have h := hidden_basis_high (U : Matrix n n ℂ) U.2.1 U.2.2
  rw [ICO.LudersPromise.basis_interference] at h
  unfold med2
  rw [h, sub_self]

omit [DecidableEq n] in
private theorem med2_comm (U V : Matrix n n ℂ) : med2 V U = med2 U V := by
  have hsum : (∑ i, ∑ j, Complex.normSq ((Vᴴ * U) i j) ^ 2) =
      ∑ i, ∑ j, Complex.normSq ((Uᴴ * V) i j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have h : Vᴴ * U = (Uᴴ * V)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  unfold med2
  rw [hsum]

/-- Two independent draws from the fair-coin mixture of the two measurements have mean squared
disturbance `MED²(U,V)/2`. -/
theorem visibility_coin_mixture [Nonempty n] (U V : Matrix.unitaryGroup n ℂ) :
    visibility ((1 / 2 : ℝ) • dephasing (U : Matrix n n ℂ) + (1 / 2 : ℝ) • dephasing V)
        ((1 / 2 : ℝ) • dephasing (U : Matrix n n ℂ) + (1 / 2 : ℝ) • dephasing V) =
      med2 (U : Matrix n n ℂ) V / 2 := by
  have h : (1 / 2 : ℝ) • dephasing (U : Matrix n n ℂ) + (1 / 2 : ℝ) • dephasing (V : Matrix n n ℂ) =
      (1 - 1 / 2 : ℝ) • dephasing (U : Matrix n n ℂ) +
        (1 / 2 : ℝ) • dephasing (V : Matrix n n ℂ) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  rw [h, visibility_convex_left, visibility_convex_right, visibility_convex_right]
  simp only [visibility_dephasing_dephasing, med2_self]
  rw [med2_comm (U : Matrix n n ℂ) (V : Matrix n n ℂ)]
  ring

end
end Indefinite
