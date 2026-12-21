import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 13 blueprint: amplification by independent repetition

`otBinom a k g c = E[g(c + Bin(k, a))]`, written by first-step recursion so that it matches the
recursive circuit `otRep` (each run adds `1` to the counter with probability `a`).

The two amplification statements are Chebyshev's inequality for `Bin(m, a)` with the moments
`E[n] = c + k a` and `E[(n - μ)²] = (c + k a - μ)² + k a (1 - a)`: with `m ≥ 3/ε²` runs and
threshold `T = ⌈m θ⌉`,
* `a ≥ θ + ε` gives `Pr[n ≥ T] ≥ 1 - 1/(4 m ε²) ≥ 2/3`,
* `a ≤ θ - ε` gives `Pr[n ≥ T] ≤ 1/(4 m ε²) ≤ 1/3`.
-/

namespace Indefinite
namespace OrdTest

noncomputable section

/-- `otBinom a k g c = E[g(c + Bin(k, a))]`, by first-step recursion. -/
def otBinom (a : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, g, c => g c
  | k + 1, g, c => a * otBinom a k g (c + 1) + (1 - a) * otBinom a k g c

/-- Monotonicity in `g` (for `0 ≤ a ≤ 1`). -/
theorem otBinom_mono {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g h : ℕ → ℝ} (hgh : ∀ n, g n ≤ h n)
    (k c : ℕ) : otBinom a k g c ≤ otBinom a k h c := by
  induction k generalizing c with
  | zero => simpa only [otBinom] using hgh c
  | succ k ih =>
    simp only [otBinom]
    have h1 : 0 ≤ 1 - a := by linarith
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (c + 1)) ha0)
      (mul_le_mul_of_nonneg_left (ih c) h1)

/-- Linearity in `g`. -/
theorem otBinom_linear (a x y : ℝ) (g h : ℕ → ℝ) (k c : ℕ) :
    otBinom a k (fun n => x * g n + y * h n) c = x * otBinom a k g c + y * otBinom a k h c := by
  induction k generalizing c with
  | zero => simp only [otBinom]
  | succ k ih =>
    simp only [otBinom, ih]
    ring

/-- Constants are preserved. -/
theorem otBinom_const (a x : ℝ) (k c : ℕ) : otBinom a k (fun _ => x) c = x := by
  induction k generalizing c with
  | zero => simp only [otBinom]
  | succ k ih =>
    simp only [otBinom, ih]
    ring

/-- First moment: `E[c + Bin(k,a)] = c + k a`. -/
theorem otBinom_id (a : ℝ) (k c : ℕ) : otBinom a k (fun n => (n : ℝ)) c = c + k * a := by
  induction k generalizing c with
  | zero => simp [otBinom]
  | succ k ih =>
    simp only [otBinom, ih]
    push_cast
    ring

/-- Second moment about `μ`: `E[(n - μ)²] = (c + k a - μ)² + k a (1 - a)`. -/
theorem otBinom_sq (a μ : ℝ) (k c : ℕ) :
    otBinom a k (fun n => ((n : ℝ) - μ) ^ 2) c = ((c : ℝ) + k * a - μ) ^ 2 + k * a * (1 - a) := by
  induction k generalizing c with
  | zero => simp [otBinom]
  | succ k ih =>
    simp only [otBinom, ih]
    push_cast
    ring

/-- Expectation of a quadratic centred at the mean `m a` of `Bin(m, a)`. -/
private theorem otBinom_quad (a x y : ℝ) (m : ℕ) :
    otBinom a m (fun n => x * 1 + y * ((n : ℝ) - m * a) ^ 2) 0 = x + y * (m * a * (1 - a)) := by
  have h : otBinom a m (fun n => x * 1 + y * ((n : ℝ) - m * a) ^ 2) 0 =
      x * otBinom a m (fun _ => (1 : ℝ)) 0 + y * otBinom a m (fun n => ((n : ℝ) - m * a) ^ 2) 0 :=
    otBinom_linear a x y (fun _ => (1 : ℝ)) (fun n => ((n : ℝ) - m * a) ^ 2) m 0
  rw [h, otBinom_const, otBinom_sq]
  push_cast
  ring

/-- `δ ≤ u` with `δ > 0` gives `u² / δ² ≥ 1` (the Chebyshev comparison). -/
private theorem otBinom_one_le_sq_div {δ u : ℝ} (hδ : 0 < δ) (hu : δ ≤ u) :
    1 ≤ (1 / δ ^ 2) * u ^ 2 := by
  have h2 : δ ^ 2 ≤ u ^ 2 := by nlinarith
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith

/-- Common numeric facts for the two amplification bounds: `m > 0`, `δ = m ε > 0` and the
Chebyshev error `Var / δ² = m a (1 - a) / (m ε)² ≤ 1/3`. -/
private theorem otBinom_setup {a ε : ℝ} {m : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hε : 0 < ε)
    (hm : 3 / ε ^ 2 ≤ (m : ℝ)) :
    0 < (m : ℝ) ∧ 0 < (m : ℝ) * ε ∧ (1 / ((m : ℝ) * ε) ^ 2) * (m * a * (1 - a)) ≤ 1 / 3 := by
  have hε2 : 0 < ε ^ 2 := by positivity
  have h3 : (0 : ℝ) < 3 / ε ^ 2 := by positivity
  have hm0 : 0 < (m : ℝ) := lt_of_lt_of_le h3 hm
  have hmε : 3 ≤ (m : ℝ) * ε ^ 2 := (div_le_iff₀ hε2).mp hm
  have hδ0 : 0 < (m : ℝ) * ε := mul_pos hm0 hε
  refine ⟨hm0, hδ0, ?_⟩
  have hδ2 : 0 < ((m : ℝ) * ε) ^ 2 := by positivity
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hδ2]
  have ha' : a * (1 - a) ≤ 1 := by nlinarith
  have k1 : (m : ℝ) * 3 ≤ m * (m * ε ^ 2) := mul_le_mul_of_nonneg_left hmε hm0.le
  have k2 : (m : ℝ) * (a * (1 - a)) ≤ m * 1 := mul_le_mul_of_nonneg_left ha' hm0.le
  nlinarith [k1, k2]

/-- Completeness of the amplified test: if each run accepts with probability `a ≥ θ + ε` and
`m ≥ 3/ε²`, at least `⌈mθ⌉` of `m` runs accept with probability `≥ 2/3`. -/
theorem otBinom_high {a θ ε : ℝ} {m : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hε : 0 < ε)
    (hm : 3 / ε ^ 2 ≤ (m : ℝ)) (ha : θ + ε ≤ a) :
    2 / 3 ≤ otBinom a m (fun n => if ⌈(m : ℝ) * θ⌉₊ ≤ n then 1 else 0) 0 := by
  obtain ⟨hm0, hδ0, hvar⟩ := otBinom_setup ha0 ha1 hε hm
  have hlow : ∀ n : ℕ, 1 * 1 + (-(1 / ((m : ℝ) * ε) ^ 2)) * ((n : ℝ) - m * a) ^ 2 ≤
      (if ⌈(m : ℝ) * θ⌉₊ ≤ n then (1 : ℝ) else 0) := by
    intro n
    split_ifs with hn
    · have : 0 ≤ (1 / ((m : ℝ) * ε) ^ 2) * ((n : ℝ) - m * a) ^ 2 := by positivity
      linarith
    · have hn' : (n : ℝ) < m * θ := Nat.lt_ceil.mp (not_le.mp hn)
      have hma : (m : ℝ) * (θ + ε) ≤ m * a := mul_le_mul_of_nonneg_left ha hm0.le
      have h1 : (m : ℝ) * ε ≤ m * a - n := by linarith
      have h3 := otBinom_one_le_sq_div hδ0 h1
      have h4 : ((m : ℝ) * a - n) ^ 2 = ((n : ℝ) - m * a) ^ 2 := by ring
      rw [h4] at h3
      linarith
  have hmono := otBinom_mono ha0 ha1 hlow m 0
  rw [otBinom_quad] at hmono
  linarith

/-- Soundness of the amplified test: if each run accepts with probability `a ≤ θ - ε` and
`m ≥ 3/ε²`, at least `⌈mθ⌉` of `m` runs accept with probability `≤ 1/3`. -/
theorem otBinom_low {a θ ε : ℝ} {m : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hε : 0 < ε)
    (hm : 3 / ε ^ 2 ≤ (m : ℝ)) (ha : a ≤ θ - ε) :
    otBinom a m (fun n => if ⌈(m : ℝ) * θ⌉₊ ≤ n then 1 else 0) 0 ≤ 1 / 3 := by
  obtain ⟨hm0, hδ0, hvar⟩ := otBinom_setup ha0 ha1 hε hm
  have hup : ∀ n : ℕ, (if ⌈(m : ℝ) * θ⌉₊ ≤ n then (1 : ℝ) else 0) ≤
      0 * 1 + (1 / ((m : ℝ) * ε) ^ 2) * ((n : ℝ) - m * a) ^ 2 := by
    intro n
    split_ifs with hn
    · have hn' : (m : ℝ) * θ ≤ n := Nat.ceil_le.mp hn
      have hma : (m : ℝ) * a ≤ m * (θ - ε) := mul_le_mul_of_nonneg_left ha hm0.le
      have h1 : (m : ℝ) * ε ≤ n - m * a := by linarith
      have h3 := otBinom_one_le_sq_div hδ0 h1
      linarith
    · have : 0 ≤ (1 / ((m : ℝ) * ε) ^ 2) * ((n : ℝ) - m * a) ^ 2 := by positivity
      linarith
  have hmono := otBinom_mono ha0 ha1 hup m 0
  rw [otBinom_quad] at hmono
  linarith

end

end OrdTest
end Indefinite
