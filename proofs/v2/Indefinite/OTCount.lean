import Indefinite.OTPairs

/-!
# Proposition 13 blueprint: the birthday bound

For a uniformly random list `j : Fin r → Fin d` (`r ≤ d`), the probability of at least one
collision is at least `L/d - L(L-1)/(2d²)` with `L = C(r,2)`.  Route: `otColl j = 0` iff `j` is
injective; there are `d.descFactorial r` injective lists; and
`Π_{i<r} (1 - i/d) ≤ 1 - S + T` with `S = Σ_i i/d = L/d` and
`T = Σ_{i<k} ik/d² ≤ L(L-1)/(2d²)` (Bonferroni for products, using also `Π (1 - x_i) ≥ 1 - S`
in the induction; `Σ i² ≥ Σ i`).
-/

open Matrix

namespace Indefinite
namespace OrdTest

noncomputable section

variable {d r : ℕ}

/-- `otColl j ≤ C(r,2)`. -/
theorem otColl_le (j : Fin r → Fin d) : otColl j ≤ r.choose 2 := by
  unfold otColl
  exact (Finset.card_filter_le _ _).trans otPairs_card.le

/-- A list has no collision iff it is injective. -/
theorem otColl_eq_zero_iff (j : Fin r → Fin d) : otColl j = 0 ↔ Function.Injective j := by
  unfold otColl
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h (x := (a, b)) (by simp [otPairs, hlt]) hab
    · exact h (x := (b, a)) (by simp [otPairs, hlt]) hab.symm
  · intro hinj ab hab heq
    simp only [otPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hab
    exact (ne_of_lt hab) (hinj heq)

/-- The number of non-injective lists is `d^r - d(d-1)⋯(d-r+1)`. -/
theorem otCount_noninj :
    (Finset.univ.filter (fun j : Fin r → Fin d => ¬ Function.Injective j)).card =
      d ^ r - d.descFactorial r := by
  have hinj : (Finset.univ.filter (fun j : Fin r → Fin d => Function.Injective j)).card =
      d.descFactorial r := by
    rw [← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin r) (Fin d)),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin r → Fin d))) (Function.Injective (α := Fin r) (β := Fin d))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hinj] at htot
  exact Nat.eq_sub_of_add_eq' htot

/-- `k(k-1) ≥ 0` for a natural number `k`, cast to `ℝ`. -/
private theorem otCountAux_natCast_mul_pred_nonneg (k : ℕ) : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h
    simp
  · have h1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr h
    exact mul_nonneg (by linarith) (by linarith)

/-- One step of the Bonferroni induction in real variables: with
`U(L) = 1 - L/D + L(L-1)/(2D²)`, `P ≤ U(L)` gives `P (D-N)/D ≤ U(L+N)`, because
`U(L+N) - U(L)(1 - N/D) = N(N-1)/(2D²) + N L(L-1)/(2D³) ≥ 0`. -/
private theorem otCountAux_step {D L N P : ℝ} (hD : 0 < D) (hND : N ≤ D) (hN : 0 ≤ N)
    (hL : 0 ≤ L * (L - 1)) (hN1 : 0 ≤ N * (N - 1))
    (hP : P ≤ 1 - L / D + L * (L - 1) / (2 * D ^ 2)) :
    P * ((D - N) / D) ≤ 1 - (L + N) / D + (L + N) * ((L + N) - 1) / (2 * D ^ 2) := by
  have hfac : (D - N) / D = 1 - N / D := by rw [sub_div, div_self hD.ne']
  rw [hfac]
  have hfac0 : 0 ≤ 1 - N / D := by
    rw [← hfac]
    exact div_nonneg (by linarith) hD.le
  have h1 := mul_le_mul_of_nonneg_right hP hfac0
  have key : (1 - (L + N) / D + (L + N) * ((L + N) - 1) / (2 * D ^ 2)) -
      (1 - L / D + L * (L - 1) / (2 * D ^ 2)) * (1 - N / D) =
      N * (N - 1) / (2 * D ^ 2) + N * (L * (L - 1)) / (2 * D ^ 3) := by
    ring
  have hD2 : 0 < 2 * D ^ 2 := by
    have := pow_pos hD 2
    linarith
  have hD3 : 0 < 2 * D ^ 3 := by
    have := pow_pos hD 3
    linarith
  have h2 : 0 ≤ N * (N - 1) / (2 * D ^ 2) := div_nonneg hN1 hD2.le
  have h3 : 0 ≤ N * (L * (L - 1)) / (2 * D ^ 3) := div_nonneg (mul_nonneg hN hL) hD3.le
  linarith

/-- The Bonferroni bound `∏_{i<n} (1 - i/d) ≤ 1 - C(n,2)/d + C(n,2)(C(n,2)-1)/(2d²)` for
`n ≤ d`, by induction on `n` (`C(n+1,2) = C(n,2) + n`). -/
private theorem otCountAux_descFactorial (hd : 0 < d) (n : ℕ) (hn : n ≤ d) :
    (d.descFactorial n : ℝ) / (d : ℝ) ^ n ≤
      1 - (n.choose 2 : ℝ) / d + (n.choose 2 : ℝ) * ((n.choose 2 : ℝ) - 1) / (2 * (d : ℝ) ^ 2) := by
  induction n with
  | zero =>
    have h0 : Nat.choose 0 2 = 0 := by decide
    simp [h0]
  | succ n ih =>
    have hnd : n ≤ d := Nat.le_of_succ_le hn
    have hD : (0 : ℝ) < d := by exact_mod_cast hd
    have hnD : (n : ℝ) ≤ d := by exact_mod_cast hnd
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      have h := Nat.choose_succ_succ' n 1
      rw [Nat.choose_one_right] at h
      exact h.trans (Nat.add_comm _ _)
    have hratio : (d.descFactorial (n + 1) : ℝ) / (d : ℝ) ^ (n + 1) =
        ((d.descFactorial n : ℝ) / (d : ℝ) ^ n) * (((d : ℝ) - n) / d) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hnd]
      ring
    rw [hratio, hch, Nat.cast_add]
    exact otCountAux_step hD hnD (Nat.cast_nonneg n)
      (otCountAux_natCast_mul_pred_nonneg (n.choose 2)) (otCountAux_natCast_mul_pred_nonneg n)
      (ih hnd)

/-- `d(d-1)⋯(d-r+1)/d^r ≤ 1 - L/d + L(L-1)/(2d²)` for `r ≤ d`. -/
theorem otDescFactorial_bound (hd : 0 < d) (hrd : r ≤ d) :
    (d.descFactorial r : ℝ) / (d : ℝ) ^ r ≤
      1 - (r.choose 2 : ℝ) / d + (r.choose 2 : ℝ) * ((r.choose 2 : ℝ) - 1) / (2 * (d : ℝ) ^ 2) :=
  otCountAux_descFactorial hd r hrd

/-- The birthday bound: `d^{-r} Σ_j min(otColl j, 1) ≥ L/d - L(L-1)/(2d²)`. -/
theorem otCount_bound (hd : 0 < d) (hrd : r ≤ d) :
    (r.choose 2 : ℝ) / d - (r.choose 2 : ℝ) * ((r.choose 2 : ℝ) - 1) / (2 * (d : ℝ) ^ 2) ≤
      ((d : ℝ) ^ r)⁻¹ * ∑ j : Fin r → Fin d, min (otColl j : ℝ) 1 := by
  have hmin : ∀ j : Fin r → Fin d,
      min (otColl j : ℝ) 1 = if ¬ Function.Injective j then 1 else 0 := by
    intro j
    by_cases hj : Function.Injective j
    · rw [if_neg (not_not.2 hj), (otColl_eq_zero_iff j).2 hj, Nat.cast_zero]
      exact min_eq_left zero_le_one
    · rw [if_pos hj]
      have h1 : 1 ≤ otColl j :=
        Nat.one_le_iff_ne_zero.2 (fun h => hj ((otColl_eq_zero_iff j).1 h))
      exact min_eq_right (by exact_mod_cast h1)
  have hsum : ∑ j : Fin r → Fin d, min (otColl j : ℝ) 1 =
      ((d ^ r - d.descFactorial r : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun j _ => hmin j), Finset.sum_boole, otCount_noninj]
  have hcast : ((d ^ r - d.descFactorial r : ℕ) : ℝ) = (d : ℝ) ^ r - (d.descFactorial r : ℝ) := by
    rw [Nat.cast_sub (Nat.descFactorial_le_pow d r), Nat.cast_pow]
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  have hpow : (0 : ℝ) < (d : ℝ) ^ r := pow_pos hD r
  have heq : ((d : ℝ) ^ r)⁻¹ * ((d : ℝ) ^ r - (d.descFactorial r : ℝ)) =
      1 - (d.descFactorial r : ℝ) / (d : ℝ) ^ r := by
    rw [mul_sub, inv_mul_cancel₀ hpow.ne', div_eq_inv_mul]
  rw [hsum, hcast, heq]
  have hb := otDescFactorial_bound hd hrd
  linarith

end

end OrdTest
end Indefinite
