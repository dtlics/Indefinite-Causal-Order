import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Chernoff calculus: elementary bounds, product coins, Jensen, binomial coefficients

First part of the module `LAppChernoff` (sub-project X4, "adaptive Chernoff and MGF bounds").
Plans: Tier C outline Part 5.6 (row `LAppChernoff`) and Part 6 (row X4);
lower-bound appendix outline §5.1 (`LAppChernoff`) and the external result E5 of Part 3.
Consumers import `Indefinite.LAppChernoff`, which re-exports this file.  This part needs no
probability space; the adaptive (record-process) bounds and the MGF tails for measures are in
`LAppChernoff`.

Paper passages served here:
* Appendix C (`app:port`, `sections/locations.tex`), the exceptional-row bound `eq:rows`
  `C(m,a) C(n+a-1,a) (z/n)^a ≤ [e² m z (n+a) / (n a²)]^a` and its joint-list version
  (`eq:jointrow`): `choose_le_exp_mul_div_pow`, `choose_mul_choose_le` (consumer
  `LAppExceptional`, claims [L8], [L9]);
* Appendix F (`app:separate`, `sections/unequal.tex`, "When the longer list can be shortened"):
  the activation coins of the larger box are i.i.d. `Bernoulli(r)`, and the strings with more
  than `3cN/2` active calls have mass `≤ e^{-cN/12}`: `bernoulliMass`, `coinCount`,
  `bernoulli_mul_tail` (consumer `TCRegimeLow`, claim [S4]; with `η = 1/2` the bound is
  `exp(-μ/10) ≤ exp(-μ/12)` for the mean `μ = cN`);
* Appendix E (`app:mark`, `sections/sampling.tex`): "Jensen's inequality gives
  `E[K | ⊥] = O(1 + mp)`" from `f E[2^K | ⊥] ≤ (1+p)^m (2p + ε)`:
  `sum_mul_le_logb_of_sum_mul_two_pow_le` (consumer `LAppMarkCount`, claim [H16]);
* the MGF comparisons used to verify the hypotheses of the sub-gamma tail of `LAppChernoff`
  (Appendix E, `app:counts` and `app:supply`, `eq:gen`: "binomial and gamma concentration"):
  `one_sub_add_mul_pow_le_exp` (a binomial MGF is at most the Poisson one) and
  `one_sub_rpow_neg_le_exp` (the gamma MGF `(1-s)^{-h}` is sub-gamma).

The helpers in `LAppChernoffAAux` are the scalar facts behind the tails of `LAppChernoff`:
convexity of `x ↦ e^{sx}` on `[0,1]`, `log(1+x) ≥ 2x/(2+x)` (multiplicative Chernoff exponent),
the Poisson-form exponent `(eB/t)^t`, the sub-gamma optimisation, and
`min(u²/h, u)/4 ≤ u²/(2(h+u))`.

Proof routes.  `exp_mul_le_one_add_mul`: `convexOn_exp` at the points `s` and `0`.
`two_mul_div_two_add_le_log_one_add`, `neg_log_one_sub_sub_le`: the power series of the logarithm
(`Real.hasSum_log_one_add_inv`: `log(1+x) = ∑ 2/(2k+1) (x/(2+x))^(2k+1)`, keep the first term;
`Real.hasSum_pow_div_log_of_abs_lt_one`: `-log(1-s) - s = ∑_{n≥0} s^(n+2)/(n+2)`, bounded termwise
by the geometric series `∑ |s|^(n+2)/2`); this is why `Mathlib.Analysis.SpecialFunctions.Log.Deriv`
is imported.  `subgamma_exponent`: `θ = t/(v + ct)` if `v > 0`, `θ = 1/(2c)` if `v = 0 < c t`,
`θ = 0` otherwise.  Coins: `Fintype.prod_sum` turns `∑_a ∏_i f i (a i)` into `∏_i ∑_b f i b`;
the tail is Markov's inequality at `s = log(1+η)` with `one_sub_add_mul_pow_le_exp` and
`LAppChernoffAAux.mul_tail_exponent_le`.  Jensen: the tangent line `e^y ≥ e^m (1 + y - m)` at the
weighted mean `m = ∑ w x / ∑ w`.  Binomial coefficients: `Nat.choose_le_pow_div` and
`Real.pow_div_factorial_le_exp` at `x = a`.
-/

namespace Indefinite.LApp

open Finset

noncomputable section

/-! ### Scalar helpers -/

namespace LAppChernoffAAux

/-- Convexity of `x ↦ e^{sx}` on `[0,1]`: `e^{sx} ≤ 1 + (e^s - 1) x` (every real `s`). -/
theorem exp_mul_le_one_add_mul {s x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (s * x) ≤ 1 + (Real.exp s - 1) * x := by
  have h := convexOn_exp.2 (Set.mem_univ s) (Set.mem_univ 0) h0 (sub_nonneg.2 h1)
    (by ring : x + (1 - x) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  calc Real.exp (s * x) = Real.exp (x * s) := by rw [mul_comm]
    _ ≤ x * Real.exp s + (1 - x) := h
    _ = 1 + (Real.exp s - 1) * x := by ring

/-- `log(1 + x) ≥ 2x/(2 + x)` for `x ≥ 0`. -/
theorem two_mul_div_two_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp
  · have hs := Real.hasSum_log_one_add_inv (inv_pos.2 h)
    rw [inv_inv] at hs
    have hx0 : x ≠ 0 := h.ne'
    have hxi : 0 < 2 * x⁻¹ + 1 := by
      have := inv_pos.2 h
      linarith
    have hy : 0 ≤ 1 / (2 * x⁻¹ + 1) := (one_div_pos.2 hxi).le
    -- the first term of the series `log(1 + x) = ∑ 2/(2k+1) (x/(2+x))^(2k+1)` (all terms `≥ 0`)
    have h0 : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * x⁻¹ + 1)) ^ (2 * 0 + 1) ≤
        Real.log (1 + x) :=
      le_hasSum hs 0 (fun j _ => mul_nonneg (mul_nonneg zero_le_two
        (one_div_nonneg.2 (by positivity))) (pow_nonneg hy _))
    have h2 : (2 : ℝ) * x⁻¹ + 1 = (2 + x) / x := by
      rw [eq_div_iff hx0, add_mul, mul_assoc, inv_mul_cancel₀ hx0, mul_one, one_mul]
    have e : (2 : ℝ) * (1 / (2 * ((0 : ℕ) : ℝ) + 1)) * (1 / (2 * x⁻¹ + 1)) ^ (2 * 0 + 1) =
        2 * x / (2 + x) := by
      rw [h2]
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one, mul_one, pow_one, one_div_div]
      ring
    linarith

/-- The multiplicative Chernoff exponent at `s = log(1+η)`:
`-(1+η) μ log(1+η) + η μ ≤ -η² μ/(2+η)`. -/
theorem mul_tail_exponent_le {η μ : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ) :
    -(Real.log (1 + η) * ((1 + η) * μ)) + η * μ ≤ -(η ^ 2 * μ / (2 + η)) := by
  have hl := two_mul_div_two_add_le_log_one_add hη
  have h2 : (2 + η) ≠ 0 := (by linarith : (0 : ℝ) < 2 + η).ne'
  have hX : 0 ≤ (1 + η) * μ := mul_nonneg (by linarith) hμ
  have key : -(Real.log (1 + η) * ((1 + η) * μ)) ≤ -(2 * η / (2 + η) * ((1 + η) * μ)) :=
    neg_le_neg (mul_le_mul_of_nonneg_right hl hX)
  have e : -(2 * η / (2 + η) * ((1 + η) * μ)) + η * μ = -(η ^ 2 * μ / (2 + η)) := by
    field_simp
    ring
  linarith

/-- The Poisson-form exponent at `s = log(t/B)`: for `0 < B ≤ t`,
`exp(-t log(t/B) + (t/B - 1) B) ≤ (eB/t)^t`. -/
theorem poisson_tail_exponent_le {B t : ℝ} (hB : 0 < B) (hBt : B ≤ t) :
    Real.exp (-(Real.log (t / B) * t) + (t / B - 1) * B) ≤ (Real.exp 1 * B / t) ^ t := by
  have ht : 0 < t := lt_of_lt_of_le hB hBt
  have heB : 0 < Real.exp 1 * B := mul_pos (Real.exp_pos 1) hB
  have e : (t / B - 1) * B = t - B := by rw [sub_mul, div_mul_cancel₀ t hB.ne', one_mul]
  rw [e, Real.rpow_def_of_pos (div_pos heB ht), Real.exp_le_exp, Real.log_div heB.ne' ht.ne',
    Real.log_mul (Real.exp_pos 1).ne' hB.ne', Real.log_exp, Real.log_div ht.ne' hB.ne']
  nlinarith

/-- The gamma cumulant is sub-gamma: `-log(1-s) - s ≤ s²/(2(1-|s|))` for `|s| < 1`. -/
theorem neg_log_one_sub_sub_le {s : ℝ} (hs : |s| < 1) :
    -Real.log (1 - s) - s ≤ s ^ 2 / (2 * (1 - |s|)) := by
  -- `-log(1 - s) - s = ∑_{n ≥ 0} s^(n+2)/(n+2) ≤ ∑_{n ≥ 0} |s|^(n+2)/2 = s²/(2(1 - |s|))`
  have h1 := Real.hasSum_pow_div_log_of_abs_lt_one hs
  have h2 : HasSum (fun n : ℕ => s ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1))
      (-Real.log (1 - s) - s) := by
    have := (hasSum_nat_add_iff' 1).2 h1
    convert this using 1
    simp
  have hterm : ∀ n : ℕ, s ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1) ≤ |s| ^ 2 / 2 * |s| ^ n := by
    intro n
    have hn : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have ha : s ^ (n + 1 + 1) ≤ |s| ^ (n + 1 + 1) := by
      rw [← abs_pow]
      exact le_abs_self _
    have hb : 0 ≤ |s| ^ (n + 1 + 1) := pow_nonneg (abs_nonneg s) _
    calc s ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1)
        ≤ |s| ^ (n + 1 + 1) / (((n + 1 : ℕ) : ℝ) + 1) :=
          div_le_div_of_nonneg_right ha (by linarith)
      _ ≤ |s| ^ (n + 1 + 1) / 2 := div_le_div_of_nonneg_left hb (by norm_num) hn
      _ = |s| ^ 2 / 2 * |s| ^ n := by ring
  have h3 := hasSum_le hterm h2
    ((hasSum_geometric_of_lt_one (abs_nonneg s) hs).mul_left (|s| ^ 2 / 2))
  have h4 : |s| ^ 2 / 2 * (1 - |s|)⁻¹ = s ^ 2 / (2 * (1 - |s|)) := by
    rw [sq_abs, ← div_div]
    ring
  linarith

/-- Optimisation of the sub-gamma Chernoff exponent: some `θ ∈ [0, 1/c)` gives
`-θt + vθ²/(2(1-cθ)) ≤ -t²/(2(v+ct))` (the right side is `0` when `v + ct = 0`). -/
theorem subgamma_exponent {v c t : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    ∃ θ : ℝ, 0 ≤ θ ∧ c * θ < 1 ∧
      -(θ * t) + v * θ ^ 2 / (2 * (1 - c * θ)) ≤ -(t ^ 2) / (2 * (v + c * t)) := by
  rcases hv.eq_or_lt with hv0 | hvpos
  · rcases (mul_nonneg hc ht).eq_or_lt with hct | hct
    · -- `v = 0` and `c t = 0`: `θ = 0`
      refine ⟨0, le_rfl, by rw [mul_zero]; exact zero_lt_one, ?_⟩
      rw [← hv0, ← hct]
      simp
    · -- `v = 0 < c t`: `θ = 1/(2c)`
      have hc0 : 0 < c := lt_of_le_of_ne hc fun h => by
        rw [← h, zero_mul] at hct
        exact lt_irrefl 0 hct
      have ht0 : 0 < t := lt_of_le_of_ne ht fun h => by
        rw [← h, mul_zero] at hct
        exact lt_irrefl 0 hct
      have hc0' : c ≠ 0 := hc0.ne'
      have ht0' : t ≠ 0 := ht0.ne'
      refine ⟨1 / (2 * c), by positivity, ?_, ?_⟩
      · rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      · rw [← hv0]
        have e : -(t ^ 2) / (2 * (0 + c * t)) = -(1 / (2 * c) * t) := by
          field_simp
          ring
        rw [e, zero_mul, zero_div, add_zero]
  · -- `v > 0`: `θ = t/(v + c t)`, with equality
    have hD : 0 < v + c * t := by positivity
    refine ⟨t / (v + c * t), by positivity, ?_, le_of_eq ?_⟩
    · rw [mul_div_assoc', div_lt_one hD]
      linarith
    · have hv0 : v ≠ 0 := hvpos.ne'
      have hD0 : v + c * t ≠ 0 := hD.ne'
      have h1 : 1 - c * (t / (v + c * t)) = v / (v + c * t) := by
        field_simp
        ring
      rw [h1]
      field_simp
      ring

/-- Comparison of the two gamma-tail exponents: `min(u²/h, u)/4 ≤ u²/(2(h+u))`. -/
theorem min_div_four_le {h u : ℝ} (hh : 0 < h) (hu : 0 ≤ u) :
    min (u ^ 2 / h) u / 4 ≤ u ^ 2 / (2 * (h + u)) := by
  have hhu : 0 < 2 * (h + u) := by linarith
  rcases le_total u h with h1 | h1
  · have hm : u ^ 2 / h ≤ u := by
      rw [div_le_iff₀ hh]; nlinarith [mul_nonneg hu (sub_nonneg.2 h1)]
    have h4 : 0 < h * 4 := by linarith
    rw [min_eq_left hm, div_div, div_le_div_iff₀ h4 hhu]
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.2 h1)]
  · have hm : u ≤ u ^ 2 / h := by
      rw [le_div_iff₀ hh]; nlinarith [mul_nonneg hu (sub_nonneg.2 h1)]
    rw [min_eq_right hm, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hhu]
    nlinarith [mul_nonneg hu (sub_nonneg.2 h1)]

end LAppChernoffAAux

/-! ### MGF comparisons -/

/-- A binomial-type MGF is at most the Poisson-type one: `(1 - q + q y)^l ≤ exp(l q (y - 1))` for
`q ∈ [0,1]` and `y ≥ 0` (use `y = e^s` for a count, `y = (1-s)⁻¹` for the directional shape
`n + Bin(l, 1/n)` of `eq:gen`). -/
theorem one_sub_add_mul_pow_le_exp {q y : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hy : 0 ≤ y) (l : ℕ) :
    (1 - q + q * y) ^ l ≤ Real.exp (l * q * (y - 1)) := by
  have hqy : 0 ≤ q * y := mul_nonneg hq0 hy
  have h0 : 0 ≤ 1 - q + q * y := by linarith
  have h1 : 1 - q + q * y ≤ Real.exp (q * (y - 1)) := by
    linarith [Real.add_one_le_exp (q * (y - 1))]
  calc (1 - q + q * y) ^ l ≤ Real.exp (q * (y - 1)) ^ l := pow_le_pow_left₀ h0 h1 l
    _ = Real.exp (l * q * (y - 1)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- The gamma MGF is sub-gamma with variance factor `h` and scale `1`:
`(1 - s)^{-h} ≤ exp(s h + h s²/(2(1 - |s|)))` for `|s| < 1` and `h ≥ 0` (the MGF of a unit-scale
gamma variable of shape `h` is `(1-s)^{-h}`, [H12]). -/
theorem one_sub_rpow_neg_le_exp {h s : ℝ} (hh : 0 ≤ h) (hs : |s| < 1) :
    (1 - s) ^ (-h) ≤ Real.exp (s * h + h * s ^ 2 / (2 * (1 - |s|))) := by
  have h1 : 0 < 1 - s := by linarith [le_abs_self s]
  have h2 := mul_le_mul_of_nonneg_left (LAppChernoffAAux.neg_log_one_sub_sub_le hs) hh
  have e : h * (s ^ 2 / (2 * (1 - |s|))) = h * s ^ 2 / (2 * (1 - |s|)) := by ring
  rw [Real.rpow_def_of_pos h1, Real.exp_le_exp]
  linarith

/-! ### Independent coins -/

section Coins

variable {ι : Type*} [Fintype ι]

/-- The product Bernoulli weight of a coin string `a : ι → Bool`: the coins are independent and
each shows `true` with probability `r` (the activation strings of `unequal.tex`, [S4]). -/
def bernoulliMass (r : ℝ) (a : ι → Bool) : ℝ :=
  ∏ i, if a i then r else 1 - r

/-- The number of coins of the string `a` that show `true` (active calls). -/
def coinCount (a : ι → Bool) : ℕ :=
  (Finset.univ.filter fun i => a i = true).card

theorem bernoulliMass_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (a : ι → Bool) :
    0 ≤ bernoulliMass r a := by
  unfold bernoulliMass
  exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

variable [DecidableEq ι]

/-- The product Bernoulli weights sum to one. -/
theorem sum_bernoulliMass (r : ℝ) : ∑ a : ι → Bool, bernoulliMass r a = 1 := by
  have h := Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then r else 1 - r)
  unfold bernoulliMass
  rw [← h]
  simp

/-- The MGF of the number of `true` coins: `∑_a P(a) e^{s·#a} = (1 - r + r e^s)^{|ι|}`. -/
theorem sum_bernoulliMass_mul_exp (r s : ℝ) :
    ∑ a : ι → Bool, bernoulliMass r a * Real.exp (s * coinCount a) =
      (1 - r + r * Real.exp s) ^ Fintype.card ι := by
  have key : ∀ a : ι → Bool, bernoulliMass r a * Real.exp (s * coinCount a) =
      ∏ i, (if a i then r * Real.exp s else 1 - r) := by
    intro a
    have hexp : Real.exp (s * coinCount a) = ∏ i, (if a i then Real.exp s else 1) := by
      rw [← Finset.prod_filter, Finset.prod_const, coinCount, mul_comm s, Real.exp_nat_mul]
    rw [hexp, bernoulliMass, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun a _ => key a,
    ← Fintype.prod_sum (fun (_ : ι) (b : Bool) => if b then r * Real.exp s else 1 - r)]
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, Finset.prod_const,
    Finset.card_univ]
  congr 1
  ring

/-- **Multiplicative Chernoff bound for independent coins** ([S4]): if the mean number of `true`
coins is at most `μ` (`|ι| r ≤ μ`), the strings with at least `(1+η)μ` of them have total mass
at most `exp(-η²μ/(2+η))`, for every `η ≥ 0`. -/
theorem bernoulli_mul_tail {r μ η : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hμ : Fintype.card ι * r ≤ μ) (hη : 0 ≤ η) :
    ∑ a ∈ Finset.univ.filter (fun a : ι → Bool => (1 + η) * μ ≤ coinCount a),
        bernoulliMass r a ≤ Real.exp (-(η ^ 2 * μ / (2 + η))) := by
  -- Markov's inequality at `s = log(1 + η)`
  have hs : 0 ≤ Real.log (1 + η) := Real.log_nonneg (by linarith)
  have hes : Real.exp (Real.log (1 + η)) = 1 + η := Real.exp_log (by linarith)
  have hμ0 : 0 ≤ μ := le_trans (mul_nonneg (Nat.cast_nonneg _) hr0) hμ
  have hm : ∀ a : ι → Bool, 0 ≤ bernoulliMass r a := bernoulliMass_nonneg hr0 hr1
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (-(Real.log (1 + η) * ((1 + η) * μ))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact (Real.exp_pos _).le
  have h1 : ∀ a ∈ Finset.univ.filter (fun a : ι → Bool => (1 + η) * μ ≤ coinCount a),
      bernoulliMass r a ≤
        c * (bernoulliMass r a * Real.exp (Real.log (1 + η) * coinCount a)) := by
    intro a ha
    rw [Finset.mem_filter] at ha
    have h2 : 1 ≤ c * Real.exp (Real.log (1 + η) * coinCount a) := by
      rw [hc, ← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [mul_le_mul_of_nonneg_left ha.2 hs]
    calc bernoulliMass r a = bernoulliMass r a * 1 := (mul_one _).symm
      _ ≤ bernoulliMass r a * (c * Real.exp (Real.log (1 + η) * coinCount a)) :=
          mul_le_mul_of_nonneg_left h2 (hm a)
      _ = c * (bernoulliMass r a * Real.exp (Real.log (1 + η) * coinCount a)) := by ring
  calc ∑ a ∈ Finset.univ.filter (fun a : ι → Bool => (1 + η) * μ ≤ coinCount a),
        bernoulliMass r a
      ≤ ∑ a ∈ Finset.univ.filter (fun a : ι → Bool => (1 + η) * μ ≤ coinCount a),
          c * (bernoulliMass r a * Real.exp (Real.log (1 + η) * coinCount a)) :=
        Finset.sum_le_sum h1
    _ ≤ ∑ a : ι → Bool, c * (bernoulliMass r a * Real.exp (Real.log (1 + η) * coinCount a)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => mul_nonneg hc0 (mul_nonneg (hm a) (Real.exp_pos _).le))
    _ = c * (1 - r + r * Real.exp (Real.log (1 + η))) ^ Fintype.card ι := by
        rw [← Finset.mul_sum, sum_bernoulliMass_mul_exp]
    _ ≤ c * Real.exp (Fintype.card ι * r * (Real.exp (Real.log (1 + η)) - 1)) :=
        mul_le_mul_of_nonneg_left (one_sub_add_mul_pow_le_exp hr0 hr1 (Real.exp_pos _).le _) hc0
    _ ≤ Real.exp (-(η ^ 2 * μ / (2 + η))) := by
        rw [hc, ← Real.exp_add, Real.exp_le_exp, hes]
        have := LAppChernoffAAux.mul_tail_exponent_le hη hμ0
        nlinarith [mul_le_mul_of_nonneg_right hμ hη]

end Coins

/-! ### Jensen's inequality for finite weights -/

/-- Jensen for the exponential with finite nonnegative weights, in the form used for conditional
expectations: if `∑ w e^x ≤ B ∑ w` then `∑ w x ≤ (log B) ∑ w` (both sides vanish when
`∑ w = 0`). -/
theorem sum_mul_le_log_of_sum_mul_exp_le {ι : Type*} (s : Finset ι) (w x : ι → ℝ) {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hB : ∑ i ∈ s, w i * Real.exp (x i) ≤ B * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * x i ≤ Real.log B * ∑ i ∈ s, w i := by
  have hW0 : 0 ≤ ∑ i ∈ s, w i := Finset.sum_nonneg hw
  rcases hW0.eq_or_lt with h0 | hpos
  · have hz : ∀ i ∈ s, w i = 0 := (Finset.sum_eq_zero_iff_of_nonneg hw).1 h0.symm
    rw [← h0, mul_zero]
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul])
  · -- the weighted mean `m` of `x` satisfies `e^m ∑ w ≤ ∑ w e^x`
    -- (tangent line `e^y ≥ e^m (1 + y - m)`)
    obtain ⟨m, hm⟩ : ∃ m, m = (∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i := ⟨_, rfl⟩
    have hsum : ∑ i ∈ s, w i * x i = m * ∑ i ∈ s, w i := by
      rw [hm, div_mul_cancel₀ _ hpos.ne']
    have key : Real.exp m * ∑ i ∈ s, w i ≤ ∑ i ∈ s, w i * Real.exp (x i) := by
      have h1 : ∀ i ∈ s, w i * (Real.exp m * (1 + (x i - m))) ≤ w i * Real.exp (x i) := by
        intro i hi
        refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
        calc Real.exp m * (1 + (x i - m)) ≤ Real.exp m * Real.exp (x i - m) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (x i - m)])
                (Real.exp_pos m).le
          _ = Real.exp (x i) := by
              rw [← Real.exp_add]
              congr 1
              ring
      have h2 : ∑ i ∈ s, w i * (Real.exp m * (1 + (x i - m))) = Real.exp m * ∑ i ∈ s, w i := by
        have e : ∀ i ∈ s, w i * (Real.exp m * (1 + (x i - m))) =
            Real.exp m * w i + Real.exp m * (w i * x i) - Real.exp m * m * w i :=
          fun i _ => by ring
        rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
        ring
      rw [← h2]
      exact Finset.sum_le_sum h1
    have hmB : Real.exp m ≤ B := le_of_mul_le_mul_right (key.trans hB) hpos
    have hBpos : 0 < B := lt_of_lt_of_le (Real.exp_pos m) hmB
    have hmlog : m ≤ Real.log B := by
      rw [← Real.exp_le_exp, Real.exp_log hBpos]
      exact hmB
    rw [hsum]
    exact mul_le_mul_of_nonneg_right hmlog hW0

/-- Jensen for `2^K` ([H16]): if `∑ w 2^K ≤ B ∑ w` then `∑ w K ≤ (log₂ B) ∑ w`; with `w` the
weights of the histories on `⊥` and `B = (1+p)^m (2p+ε)/f`, this is `E[K | ⊥] ≤ log₂ B`. -/
theorem sum_mul_le_logb_of_sum_mul_two_pow_le {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (K : ι → ℕ) {B : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hB : ∑ i ∈ s, w i * 2 ^ K i ≤ B * ∑ i ∈ s, w i) :
    ∑ i ∈ s, w i * K i ≤ Real.logb 2 B * ∑ i ∈ s, w i := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hB' : ∑ i ∈ s, w i * Real.exp (K i * Real.log 2) ≤ B * ∑ i ∈ s, w i := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans_le hB
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  have h := sum_mul_le_log_of_sum_mul_exp_le s w (fun i => K i * Real.log 2) hw hB'
  rw [Real.logb, div_mul_eq_mul_div, le_div_iff₀ h2]
  calc (∑ i ∈ s, w i * K i) * Real.log 2 = ∑ i ∈ s, w i * (K i * Real.log 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := h

/-! ### Binomial coefficients -/

/-- `C(m, a) ≤ (e m / a)^a` (also for `a = 0` and `a > m`). -/
theorem choose_le_exp_mul_div_pow (m a : ℕ) : (m.choose a : ℝ) ≤ (Real.exp 1 * m / a) ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
    have ha0 : (a : ℝ) ≠ 0 := ha'.ne'
    have h1 : (m.choose a : ℝ) ≤ (m : ℝ) ^ a / a.factorial := Nat.choose_le_pow_div a m
    have h2 : (a : ℝ) ^ a / a.factorial ≤ Real.exp a :=
      Real.pow_div_factorial_le_exp (a : ℝ) ha'.le a
    calc (m.choose a : ℝ) ≤ (m : ℝ) ^ a / a.factorial := h1
      _ = ((m : ℝ) / a) ^ a * ((a : ℝ) ^ a / a.factorial) := by
          rw [div_pow, div_mul_div_comm, mul_comm ((m : ℝ) ^ a),
            mul_div_mul_left _ _ (pow_ne_zero a ha0)]
      _ ≤ ((m : ℝ) / a) ^ a * Real.exp a := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (Real.exp 1 * m / a) ^ a := by
          rw [← Real.exp_one_pow, ← mul_pow]
          congr 1
          ring

/-- The exceptional-row bound `eq:rows` of `app:port` ([L8]):
`C(m,a) C(n+a-1,a) (z/n)^a ≤ [e² m z (n+a) / (n a²)]^a` for `z ≥ 0` (all `m, n, a`; for the
joint list of [L9] take `(m, n, z) = (ℓ, N, N/n)`). -/
theorem choose_mul_choose_le (m n a : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (m.choose a : ℝ) * ((n + a - 1).choose a : ℝ) * (z / n) ^ a ≤
      (Real.exp 2 * m * z * (n + a) / (n * a ^ 2)) ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow ha.ne']
  have ha' : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ha0 : (a : ℝ) ≠ 0 := ha'.ne'
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  have h1 := choose_le_exp_mul_div_pow m a
  have h2 := choose_le_exp_mul_div_pow (n + a - 1) a
  have h3 : (((n + a - 1 : ℕ) : ℝ)) ≤ (n : ℝ) + a := by
    have : n + a - 1 ≤ n + a := Nat.sub_le _ _
    exact_mod_cast this
  have h2' : (((n + a - 1).choose a : ℕ) : ℝ) ≤ (Real.exp 1 * (n + a) / a) ^ a :=
    h2.trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Real.exp_pos 1).le) ha'.le) a)
  calc (m.choose a : ℝ) * ((n + a - 1).choose a : ℝ) * (z / n) ^ a
      ≤ (Real.exp 1 * m / a) ^ a * (Real.exp 1 * (n + a) / a) ^ a * (z / n) ^ a :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 h2' (Nat.cast_nonneg _) (by positivity))
          (pow_nonneg (div_nonneg hz hn'.le) a)
    _ = (Real.exp 2 * m * z * (n + a) / (n * a ^ 2)) ^ a := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        rw [show Real.exp 2 = Real.exp 1 * Real.exp 1 by rw [← Real.exp_add]; norm_num]
        field_simp

end

end Indefinite.LApp
