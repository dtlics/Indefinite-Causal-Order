import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Proposition 13 blueprint: the parameters of the ordinary test

For `d ≥ 2` and `0 < p ≤ 1` the test of Proposition 13 (`ordinary_test`) uses

* `r = max(2, ⌊√d / 2⌋)` list entries (`otR`),
* `t = ⌈(2r/p) log(64 d)⌉` calls per run (`otT`),
* `L = C(r,2)` address pairs and `λ = L/d` (`otLam`),
* `m = 16·10⁶` independent runs (`otReps`) with acceptance threshold `⌈m·58λ/64⌉` (`otThr`).

One run accepts with probability `≥ 59λ/64` in the complete case and `≤ 57λ/64` in the sound
case.  The threshold sits in the middle, and `m ≥ 3/(λ/64)²` runs separate the two cases
(Chebyshev, `OTBinom`).  The query budget is `m·t ≤ 22 m √d log d / p` (`otConst = 22 m`).

Facts used later:
* `2 ≤ r ≤ d`;
* `8 (L - 1) ≤ d` (so the second moment of the number of collisions is small);
* `1/36 ≤ λ ≤ 1/2`;
* `η := (1 - p/(2r))^t ≤ 1/(64 d)`;
* `m ≥ 3/(λ/64)²`.
-/

namespace Indefinite
namespace OrdTest

noncomputable section

/-- `r = max(2, ⌊√d/2⌋)`: the number of list entries. -/
def otR (d : ℕ) : ℕ := max 2 (Nat.sqrt d / 2)

/-- `t = ⌈(2r/p) log(64 d)⌉`: the number of calls of one run of the test. -/
def otT (d : ℕ) (p : ℝ) : ℕ := ⌈2 * (otR d : ℝ) / p * Real.log (64 * (d : ℝ))⌉₊

/-- The number `m` of independent runs. -/
def otReps : ℕ := 16000000

/-- `λ = C(r,2)/d`. -/
def otLam (d : ℕ) : ℝ := ((otR d).choose 2 : ℝ) / d

/-- The acceptance threshold `⌈m · 58λ/64⌉` on the number of accepting runs. -/
def otThr (d : ℕ) : ℕ := ⌈(otReps : ℝ) * (58 * otLam d / 64)⌉₊

/-- The constant `C = 22 m` of Proposition 13. -/
def otConst : ℝ := 22 * (otReps : ℝ)

/-! ### Auxiliary facts (private) -/

/-- `C(n,2)·2 + n = n²`. -/
private lemma choose_two_mul_add (n : ℕ) : n.choose 2 * 2 + n = n * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ' k 1
    rw [h, Nat.choose_one_right]
    nlinarith [ih]

/-- The two regimes of `r = max(2, ⌊√d⌋/2)`: either `r = 2` and `d < 36`, or `r ≥ 3` and
`4r² ≤ d < 4(r+1)²`. -/
private lemma otR_cases (d : ℕ) :
    (otR d = 2 ∧ d < 36) ∨
      (3 ≤ otR d ∧ 4 * (otR d * otR d) ≤ d ∧ d < 4 * ((otR d + 1) * (otR d + 1))) := by
  have hs1 : Nat.sqrt d * Nat.sqrt d ≤ d := Nat.sqrt_le d
  have hs2 : d < (Nat.sqrt d + 1) * (Nat.sqrt d + 1) := Nat.lt_succ_sqrt d
  unfold otR
  obtain ⟨s, hs⟩ : ∃ s, Nat.sqrt d = s := ⟨_, rfl⟩
  rw [hs] at hs1 hs2 ⊢
  rcases Nat.lt_or_ge 2 (s / 2) with h | h
  · right
    rw [max_eq_right h.le]
    have h1 : 2 * (s / 2) ≤ s := by omega
    have h2 : s + 1 ≤ 2 * (s / 2) + 2 := by omega
    have h3 : 3 ≤ s / 2 := by omega
    obtain ⟨r, hr⟩ : ∃ r, s / 2 = r := ⟨_, rfl⟩
    rw [hr] at h1 h2 h3 ⊢
    have h4 := Nat.mul_le_mul h1 h1
    have h5 := Nat.mul_le_mul h2 h2
    exact ⟨h3, by nlinarith, by nlinarith⟩
  · left
    refine ⟨max_eq_left h, ?_⟩
    have h5 : s + 1 ≤ 6 := by omega
    have h6 := Nat.mul_le_mul h5 h5
    nlinarith

/-- `8 C(r,2) ≤ d + 8`. -/
private lemma L_nat (d : ℕ) : 8 * (otR d).choose 2 ≤ d + 8 := by
  have hc := choose_two_mul_add (otR d)
  rcases otR_cases d with ⟨h, -⟩ | ⟨-, h4, -⟩
  · rw [h, Nat.choose_self]
    omega
  · nlinarith

/-- `d ≤ 36 C(r,2)` and `2 C(r,2) ≤ d`. -/
private lemma lam_nat {d : ℕ} (hd : 2 ≤ d) :
    d ≤ 36 * (otR d).choose 2 ∧ 2 * (otR d).choose 2 ≤ d := by
  have hc := choose_two_mul_add (otR d)
  rcases otR_cases d with ⟨h, h36⟩ | ⟨h3, h4, h5⟩
  · rw [h, Nat.choose_self]
    exact ⟨by omega, by omega⟩
  · have h6 : 3 * otR d ≤ otR d * otR d := Nat.mul_le_mul h3 le_rfl
    exact ⟨by nlinarith, by nlinarith⟩

/-- `r² ≤ 2d`. -/
private lemma otR_sq_le {d : ℕ} (hd : 2 ≤ d) : otR d * otR d ≤ 2 * d := by
  rcases otR_cases d with ⟨h, -⟩ | ⟨-, h4, -⟩
  · rw [h]
    omega
  · nlinarith

/-- `(1 - x)^n ≤ e^{-xn} ≤ 1/A` as soon as `x ≤ 1` and `log A ≤ x n`. -/
private lemma one_sub_pow_le {x : ℝ} (hx1 : x ≤ 1) {A : ℝ} (hA : 0 < A) (n : ℕ)
    (hn : Real.log A ≤ x * n) : (1 - x) ^ n ≤ 1 / A := by
  calc (1 - x) ^ n ≤ (Real.exp (-x)) ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)]) n
    _ = Real.exp (-(x * n)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
    _ ≤ Real.exp (-Real.log A) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / A := by rw [Real.exp_neg, Real.exp_log hA, one_div]

/-- `r ≥ 2`. -/
theorem otR_two_le (d : ℕ) : 2 ≤ otR d := by
  unfold otR
  exact le_max_left _ _

instance otR_neZero (d : ℕ) : NeZero (otR d) := ⟨by have := otR_two_le d; omega⟩

/-- `r ≤ d` for `d ≥ 2` (`r = 2 ≤ d`, or `r = ⌊√d/2⌋ ≤ √d ≤ d`). -/
theorem otR_le {d : ℕ} (hd : 2 ≤ d) : otR d ≤ d := by
  unfold otR
  exact max_le hd ((Nat.div_le_self _ _).trans (Nat.sqrt_le_self d))

/-- `8 (L - 1) ≤ d` with `L = C(r,2)`.  If `r = 2` then `L = 1`; otherwise `r = ⌊s/2⌋` with
`s = ⌊√d⌋`, so `4r² ≤ s² ≤ d` and `8L = 4r(r-1) < d`. -/
theorem otL_le {d : ℕ} (hd : 2 ≤ d) : 8 * (((otR d).choose 2 : ℝ) - 1) ≤ d := by
  have h : 8 * ((otR d).choose 2 : ℝ) ≤ d + 8 := by exact_mod_cast L_nat d
  linarith

/-- `1/36 ≤ λ ≤ 1/2`.  If `r = 2` then `λ = 1/d` and `2 ≤ d ≤ 35` (since `⌊√d⌋ ≤ 5`).
If `r ≥ 3` then `s ≤ 2r + 1`, `d < (2r+2)²`, so `λ > r(r-1)/(8(r+1)²) ≥ 3/64`; and
`4r² ≤ d` gives `λ ≤ 1/8`. -/
theorem otLam_bounds {d : ℕ} (hd : 2 ≤ d) : 1 / 36 ≤ otLam d ∧ otLam d ≤ 1 / 2 := by
  obtain ⟨h1, h2⟩ := lam_nat hd
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have h1' : (d : ℝ) ≤ 36 * ((otR d).choose 2 : ℝ) := by exact_mod_cast h1
  have h2' : 2 * ((otR d).choose 2 : ℝ) ≤ d := by exact_mod_cast h2
  unfold otLam
  constructor
  · rw [le_div_iff₀ hdpos]
    linarith
  · rw [div_le_iff₀ hdpos]
    linarith

/-- `η = (1 - p/(2r))^t ≤ e^{-pt/(2r)} ≤ 1/(64 d)`, because `t ≥ (2r/p) log(64 d)`. -/
theorem otEta_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (1 - p / (2 * (otR d : ℝ))) ^ otT d p ≤ 1 / (64 * (d : ℝ)) := by
  have hr2 : (2 : ℝ) ≤ otR d := by exact_mod_cast otR_two_le d
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h2r : (0 : ℝ) < 2 * (otR d : ℝ) := by linarith
  have hx0 : 0 ≤ p / (2 * (otR d : ℝ)) := div_nonneg hp0.le h2r.le
  have hone : p / (2 * (otR d : ℝ)) * (2 * (otR d : ℝ) / p) = 1 := by
    rw [div_mul_div_comm, mul_comm p, div_self (mul_ne_zero h2r.ne' hp0.ne')]
  refine one_sub_pow_le ?_ (by linarith) _ ?_
  · rw [div_le_iff₀ h2r]
    linarith
  · have h1 : 2 * (otR d : ℝ) / p * Real.log (64 * (d : ℝ)) ≤ otT d p := by
      unfold otT
      exact Nat.le_ceil _
    calc Real.log (64 * (d : ℝ))
        = p / (2 * (otR d : ℝ)) * (2 * (otR d : ℝ) / p * Real.log (64 * (d : ℝ))) := by
          linear_combination (-(Real.log (64 * (d : ℝ)))) * hone
      _ ≤ p / (2 * (otR d : ℝ)) * otT d p := mul_le_mul_of_nonneg_left h1 hx0

/-- `m = 16·10⁶ ≥ 3·(64·36)² ≥ 3/(λ/64)²`. -/
theorem otReps_large {d : ℕ} (hd : 2 ≤ d) : 3 / (otLam d / 64) ^ 2 ≤ (otReps : ℝ) := by
  have hl := (otLam_bounds hd).1
  have hl0 : 0 < otLam d := lt_of_lt_of_le (by norm_num) hl
  have hpos : 0 < (otLam d / 64) ^ 2 := pow_pos (div_pos hl0 (by norm_num)) 2
  have hsq : 1 / 36 * (1 / 36) ≤ otLam d * otLam d := mul_le_mul hl hl (by norm_num) hl0.le
  have hm : (otReps : ℝ) = 16000000 := by norm_num [otReps]
  have he : (16000000 : ℝ) * (otLam d / 64) ^ 2 = 15625 / 4 * (otLam d * otLam d) := by ring
  rw [div_le_iff₀ hpos, hm, he]
  linarith

/-- The budget `m·t ≤ 22 m √d log d / p`.  Indeed `r ≤ √2·√d`, `log(64 d) ≤ 7 log d`, hence
`t ≤ 14√2 √d log d / p + 1`, and `√d log d / p ≥ √2 log 2 ≥ 1/2`. -/
theorem otBudget_le {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ((otReps * otT d p : ℕ) : ℝ) ≤ otConst * Real.sqrt d * Real.log d / p := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hrsq : (otR d : ℝ) * otR d ≤ 2 * d := by exact_mod_cast otR_sq_le hd
  -- `√d ≥ 7/5` and `2r ≤ (29/10) √d` (from `r² ≤ 2d`)
  have hsd0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsd2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdpos.le
  have hsd : (7 / 5 : ℝ) ≤ Real.sqrt d :=
    (mul_self_le_mul_self_iff (by norm_num) hsd0).2 (by nlinarith)
  have hr : 2 * (otR d : ℝ) ≤ 29 / 10 * Real.sqrt d :=
    (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 (by nlinarith)
  -- `log(64 d) = 6 log 2 + log d ≤ 7 log d`
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogd : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd'
  have h64' : Real.log (64 : ℝ) = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
    norm_num
  have h64 : Real.log (64 * (d : ℝ)) = 6 * Real.log 2 + Real.log d := by
    rw [Real.log_mul (show (64 : ℝ) ≠ 0 by norm_num) hdpos.ne', h64']
  have hL : Real.log (64 * (d : ℝ)) ≤ 7 * Real.log d := by
    rw [h64]
    linarith
  have hL0 : 0 ≤ Real.log (64 * (d : ℝ)) := by
    rw [h64]
    linarith
  -- `t < (2r/p) log(64 d) + 1 ≤ 22 √d log d / p`
  have hT : (otT d p : ℝ) < 2 * (otR d : ℝ) / p * Real.log (64 * (d : ℝ)) + 1 := by
    unfold otT
    exact Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (by positivity) hp0.le) hL0)
  have P1 : 2 * (otR d : ℝ) * Real.log (64 * (d : ℝ))
      ≤ 29 / 10 * Real.sqrt d * Real.log (64 * (d : ℝ)) :=
    mul_le_mul_of_nonneg_right hr hL0
  have P2 : 29 / 10 * Real.sqrt d * Real.log (64 * (d : ℝ))
      ≤ 29 / 10 * Real.sqrt d * (7 * Real.log d) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have P3 : 7 / 5 * (69 / 100) ≤ Real.sqrt d * Real.log d :=
    mul_le_mul hsd (by linarith) (by norm_num) hsd0
  have hT2 : 2 * (otR d : ℝ) / p * Real.log (64 * (d : ℝ)) + 1
      ≤ 22 * Real.sqrt d * Real.log d / p := by
    rw [le_div_iff₀ hp0]
    have hq : 2 * (otR d : ℝ) / p * p = 2 * (otR d : ℝ) := div_mul_cancel₀ _ hp0.ne'
    have hexp : (2 * (otR d : ℝ) / p * Real.log (64 * (d : ℝ)) + 1) * p
        = 2 * (otR d : ℝ) * Real.log (64 * (d : ℝ)) + p := by
      linear_combination Real.log (64 * (d : ℝ)) * hq
    rw [hexp]
    linarith
  have hT3 : (otT d p : ℝ) ≤ 22 * Real.sqrt d * Real.log d / p := hT.le.trans hT2
  calc ((otReps * otT d p : ℕ) : ℝ) = (otReps : ℝ) * (otT d p : ℝ) := Nat.cast_mul _ _
    _ ≤ (otReps : ℝ) * (22 * Real.sqrt d * Real.log d / p) :=
        mul_le_mul_of_nonneg_left hT3 (Nat.cast_nonneg _)
    _ = otConst * Real.sqrt d * Real.log d / p := by
        unfold otConst
        ring

/-- `C > 0`. -/
theorem otConst_pos : 0 < otConst := by
  norm_num [otConst, otReps]

end

end OrdTest
end Indefinite
