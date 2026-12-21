import Indefinite.HiddenMeasurement

/-!
# Ordinary lower bounds (blueprint), part 10: solving for the number of calls

* `lower_from_gap` : `1/3 ≤ C p q/√d` gives `q ≥ √d/(3(C+1)p)`;
* `lower_from_two` : the two-device bound, `1/3 - 2√d/(d+1) ≤ C p q/√d` (useful for large `d`,
  where `2√d/(d+1) ≤ 1/6`, `two_sqrt_div_le`) together with `1/3 ≤ 2pq` (the all-identity event,
  useful for `d < 144`, where `√d < 12`) gives `q ≥ √d/(72(C+1)p)`.

Difficulty: easy.
-/

namespace Indefinite
namespace OLB

theorem lower_const_pos {C : ℝ} (hC : 0 ≤ C) {k : ℝ} (hk : 0 < k) : 0 < 1 / (k * (C + 1)) := by
  have hC1 : 0 < C + 1 := by linarith
  exact div_pos one_pos (mul_pos hk hC1)

theorem lower_from_gap {d q : ℕ} {p C : ℝ} (hp : 0 < p) (hd : 0 < d) (hC : 0 ≤ C)
    (h : 1 / 3 ≤ C * p * q / Real.sqrt d) : 1 / (3 * (C + 1)) * Real.sqrt d / p ≤ q := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hden : (0 : ℝ) < 3 * (C + 1) := by linarith
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hpq : 0 ≤ p * q := mul_nonneg hp.le hq
  -- `√d/3 ≤ C p q`
  have h' : 1 / 3 * Real.sqrt d ≤ C * p * q := (le_div_iff₀ hs).mp h
  have hx : 1 / (3 * (C + 1)) * Real.sqrt d = Real.sqrt d / (3 * (C + 1)) := by ring
  rw [div_le_iff₀ hp, hx, div_le_iff₀ hden]
  -- `√d ≤ 3 C p q ≤ 3 (C + 1) p q`
  nlinarith [mul_nonneg hC hpq]

theorem two_sqrt_div_le {d : ℕ} (hd : 144 ≤ d) : 2 * Real.sqrt d / (d + 1) ≤ 1 / 6 := by
  have hd' : (144 : ℝ) ≤ d := by exact_mod_cast hd
  have hs0 : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  -- `√d ≥ 12`, since `(√d)^2 = d ≥ 144`
  have hs12 : (12 : ℝ) ≤ Real.sqrt d := by nlinarith
  have hpos : (0 : ℝ) < d + 1 := by positivity
  rw [div_le_iff₀ hpos]
  -- `12 √d ≤ (√d)^2 = d ≤ d + 1`
  nlinarith [mul_nonneg (sub_nonneg.mpr hs12) hs0]

theorem lower_from_two {d q : ℕ} {p C : ℝ} (hd : 2 ≤ d) (hp : 0 < p) (hC : 0 ≤ C)
    (h1 : 1 / 3 - 2 * Real.sqrt d / (d + 1) ≤ C * p * q / Real.sqrt d)
    (h2 : 1 / 3 ≤ 2 * p * q) : 1 / (72 * (C + 1)) * Real.sqrt d / p ≤ q := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0.le
  have hden : (0 : ℝ) < 72 * (C + 1) := by linarith
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hpq : 0 ≤ p * q := mul_nonneg hp.le hq
  have hCpq : 0 ≤ C * (p * q) := mul_nonneg hC hpq
  have key : Real.sqrt d ≤ 72 * (C + 1) * (q * p) := by
    rcases le_or_gt 144 d with hbig | hsmall
    · -- large `d`: the gap is at least `1/3 - 1/6 = 1/6`, so `√d ≤ 6 C p q`
      have hgap := two_sqrt_div_le hbig
      have h1' : 1 / 6 ≤ C * p * q / Real.sqrt d := by linarith
      have h1'' : 1 / 6 * Real.sqrt d ≤ C * p * q := (le_div_iff₀ hs).mp h1'
      nlinarith
    · -- small `d`: `√d < 12` and `p q ≥ 1/6`
      have hd' : (d : ℝ) < 144 := by exact_mod_cast hsmall
      have hs12 : Real.sqrt d < 12 := by nlinarith
      nlinarith
  have hx : 1 / (72 * (C + 1)) * Real.sqrt d = Real.sqrt d / (72 * (C + 1)) := by ring
  rw [div_le_iff₀ hp, hx, div_le_iff₀ hden]
  nlinarith

end OLB
end Indefinite
