import Indefinite.LCBernstein
import Mathlib.Algebra.Polynomial.Bivariate

/-!
# The mixed coefficient of a bivariate polynomial (`TCBernstein2`)

Tier C shared module (wave 1), namespace `Indefinite.TC`.  It imports `Indefinite.LCBernstein`
(Bernstein's inequality at the center, `LC.bernstein_coeff_one`, and the constant
`LC.C_B = 25`) and Mathlib (`Polynomial.evalEval` on `ℝ[X][Y]`), and no other project module.

**Paper.** Appendix F (`sections/unequal.tex`, the lower bound for separate budgets, Theorem 6
for bounded `d`): the two qubit boxes get independent overlaps `r_A`, `r_B` and a common phase,
and the ideal expectation of `X_C` on input `0` is `r_A r_B`.  The deviation of the
phase-averaged expectation from `r_A r_B` is bounded by `4ε` and has degree at most `m` in `r_A`
and at most `ℓ` in `r_B`; its `r_A r_B` coefficient is `2 Re⟨v₀|X_C T|v₀⟩ - 1`, and Bernstein's
inequality in each variable bounds it by `O(mℓε)`.  (The paper writes `r_A = sin x`,
`r_B = sin y` and uses trigonometric degrees.)  This is the two-box version of the overlap
experiment of Appendix A (`sections/bit.tex`), which Proposition 8 uses in one variable.

**Plan.** Tier C outline §5.1, row `TCBernstein2`
(`bivariate_mixed : |coeff₁₁ E| ≤ C_B²·m·ℓ·sup`), resolution R8 and external fact X11 (the
bivariate case by applying the univariate inequality twice); lower-bound appendix outline E7 (the
route on top of `LCBernstein`: the degrees are taken in `r_A`, `r_B` directly, since the boxes
are affine in `r`) and §5.1 `LAppTrigBernstein` (`bivariate_mixed`); lower-bound outline E10
(shared with `[cE7]`).  Consumer: `LAppQubitPair` (lower-appendix §5.5, `[S2]` step 3:
`error_poly` and `mixed_coefficient : 1 - C·M_A·M_B·ε ≤ 2 Re⟨v₀|X_C T|v₀⟩`), which applies
`bivariate_mixed_sub` (or its complex form) with `m = M_A`, `ℓ = M_B`, `S = 4ε`.

## Route (Bernstein in `x`, then in `y`)
For fixed `y ∈ [-1,1]`, `x ↦ ∑_{a ≤ m} (∑_{b ≤ ℓ} p a b y^b) x^a` is a polynomial of degree
`≤ m` bounded by `S` on `[-1,1]`, so its linear coefficient `∑_{b ≤ ℓ} p 1 b y^b` is at most
`C_B·m·S` in absolute value (`bernstein_sum_coeff_one`).  That is a polynomial of degree `≤ ℓ`
in `y`, bounded by `C_B·m·S` on `[-1,1]`, so its linear coefficient `p 1 1` is at most
`C_B·ℓ·(C_B·m·S)` in absolute value (`bivariate_mixed_sum`).  The other forms are corollaries:
`bivariate_mixed` by `evalEval_eq_sum_range`, the `_sub` forms by
`TCBernstein2Aux.sum_sub_mul_eq`, the complex form by a rotation and real parts.

## Main statements
* `bernstein_coeff_one_le`, `bernstein_sum_coeff_one`: `|P.coeff 1| ≤ C_B·k·S` (without the
  `max k 1` of `LC.bernstein_coeff_one`), for a polynomial and for a coefficient array;
* `bivariate_mixed_sum`: `|p 1 1| ≤ C_B²·m·ℓ·S` when
  `|∑_{a ≤ m} ∑_{b ≤ ℓ} p a b x^a y^b| ≤ S` on `[-1,1]²` (`1 ≤ m`, `1 ≤ ℓ`);
* `bivariate_mixed`: the plan's form, `|(E.coeff 1).coeff 1| ≤ C_B²·m·ℓ·S` for `E : ℝ[X][Y]`
  with `degX E ≤ m`, `degY E ≤ ℓ` and `|E(x,y)| ≤ S` on `[-1,1]²` (all `m`, `ℓ`);
* `bivariate_mixed_sub`: the form of `[S2]` step 3, with the ideal value `x·y` subtracted:
  `|∑∑ p a b x^a y^b - x y| ≤ S` on `[-1,1]²` gives `|p 1 1 - 1| ≤ C_B²·m·ℓ·S`;
* `bivariate_mixed_sum_complex`, `bivariate_mixed_sub_complex`: the same for complex
  coefficients `p : ℕ → ℕ → ℂ` and real arguments `x, y ∈ [-1,1]`.

## Deviations from the plan's pseudocode
* Algebraic instead of trigonometric polynomials: the variables are `x = r_A` and `y = r_B` on
  `[-1,1]` (lower-appendix E7, the cheaper route), so the substitution `r = sin x` of the paper
  is not needed; the univariate input is `LC.bernstein_coeff_one` (Bernstein at the center).
* The constant is `C_B² = 625` instead of the paper's `1` (`4mℓε` becomes `625·mℓ·4ε`); any
  absolute constant works (R8).
* The plan's `degX E ≤ m`, `degY E ≤ l`, `|eval₂ E x y| ≤ M` and `coeff₁₁ E` are written
  `∀ j, (E.coeff j).natDegree ≤ m`, `E.natDegree ≤ ℓ`, `|E.evalEval x y| ≤ S` and
  `(E.coeff 1).coeff 1`; the outer variable of `ℝ[X][Y]` is `y`, the inner one is `x`.
* No `max`: `bivariate_mixed` holds with `m * ℓ` for all `m, ℓ` (the mixed coefficient vanishes
  when `m = 0` or `ℓ = 0`).  The coefficient-array forms assume `1 ≤ m` and `1 ≤ ℓ`, since
  otherwise `p 1 1` does not occur in the sum and is unconstrained.
* New (for the consumer): the coefficient-array forms over `Finset.range (m + 1)` and
  `Finset.range (ℓ + 1)` (the convention of `QCAnalysis.qc_markov_endpoint`), the `_sub` forms
  and the complex forms; the helpers `bernstein_coeff_one_le`, `bernstein_sum_coeff_one`,
  `evalEval_eq_sum_range` and `TCBernstein2Aux.sum_sub_mul_eq`.
-/

namespace Indefinite.TC

open Polynomial
open scoped Polynomial.Bivariate

/-! ### One variable: the linear coefficient -/

/-- **Bernstein at the center for the linear coefficient, without `max`**: if `natDegree P ≤ k`
and `|P(x)| ≤ S` on `[-1,1]`, then `|P.coeff 1| ≤ C_B·k·S`.  For `k = 0` the coefficient
vanishes; for `k ≥ 1` this is `LC.bernstein_coeff_one` (`max k 1 = k`). -/
theorem bernstein_coeff_one_le {k : ℕ} {S : ℝ} (P : ℝ[X]) (hP : P.natDegree ≤ k)
    (hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ S) :
    |P.coeff 1| ≤ LC.C_B * k * S := by
  rcases Nat.lt_or_ge k 1 with hk | hk
  · have h0 : P.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    obtain rfl : k = 0 := by omega
    rw [h0]
    simp
  · have h := LC.bernstein_coeff_one P hP hS
    rwa [max_eq_left hk] at h

/-- **Bernstein at the center for a coefficient array** (the convention of
`QCAnalysis.qc_markov_endpoint`): if `k ≥ 1` and `|∑_{a ≤ k} p a x^a| ≤ S` for `x ∈ [-1,1]`,
then `|p 1| ≤ C_B·k·S`.
Route: the polynomial `P = ∑_{a ≤ k} C (p a) * X^a` has `natDegree P ≤ k`
(`natDegree_sum_le_of_forall_le`, `natDegree_C_mul_X_pow_le`), the values
`P.eval x = ∑_{a ≤ k} p a x^a` (`eval_finsetSum`) and `P.coeff 1 = p 1` (`finsetSum_coeff`,
`coeff_C_mul_X_pow`, `Finset.sum_eq_single 1`, using `1 < k + 1`), as in
`QCAnalysisAux.exists_poly`; apply `bernstein_coeff_one_le`. -/
theorem bernstein_sum_coeff_one {k : ℕ} (hk : 1 ≤ k) (p : ℕ → ℝ) {S : ℝ}
    (hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |∑ a ∈ Finset.range (k + 1), p a * x ^ a| ≤ S) :
    |p 1| ≤ LC.C_B * k * S := by
  have hdeg : (∑ a ∈ Finset.range (k + 1), C (p a) * X ^ a).natDegree ≤ k :=
    natDegree_sum_le_of_forall_le (Finset.range (k + 1)) (fun a => C (p a) * X ^ a)
      fun a ha => (natDegree_C_mul_X_pow_le (p a) a).trans
        (by have := Finset.mem_range.mp ha; omega)
  have heval : ∀ x : ℝ, (∑ a ∈ Finset.range (k + 1), C (p a) * X ^ a).eval x =
      ∑ a ∈ Finset.range (k + 1), p a * x ^ a := by
    intro x
    rw [eval_finsetSum]
    exact Finset.sum_congr rfl fun a _ => by rw [eval_mul, eval_C, eval_pow, eval_X]
  have hcoeff : (∑ a ∈ Finset.range (k + 1), C (p a) * X ^ a).coeff 1 = p 1 := by
    rw [finsetSum_coeff, Finset.sum_eq_single 1]
    · rw [coeff_C_mul_X_pow, if_pos rfl]
    · intro b _ hb
      rw [coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have h := bernstein_coeff_one_le (S := S) _ hdeg fun x hx => by
    rw [heval]
    exact hS x hx
  rwa [hcoeff] at h

/-! ### Two variables: coefficient arrays -/

/-- **The mixed coefficient of a bivariate coefficient array**: if `1 ≤ m`, `1 ≤ ℓ` and
`|∑_{a ≤ m} ∑_{b ≤ ℓ} p a b x^a y^b| ≤ S` for all `x, y ∈ [-1,1]`, then
`|p 1 1| ≤ C_B²·m·ℓ·S`.
Route (Bernstein in `x`, then in `y`): for fixed `y ∈ [-1,1]`, rewrite the double sum as
`∑_{a ≤ m} (∑_{b ≤ ℓ} p a b y^b) x^a` (`Finset.sum_mul`) and apply `bernstein_sum_coeff_one`
in `x` with the array `a ↦ ∑_{b ≤ ℓ} p a b y^b`: `|∑_{b ≤ ℓ} p 1 b y^b| ≤ C_B·m·S`.  Then
apply `bernstein_sum_coeff_one` in `y` with the array `p 1`:
`|p 1 1| ≤ C_B·ℓ·(C_B·m·S) = C_B²·m·ℓ·S` (`ring`). -/
theorem bivariate_mixed_sum {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (p : ℕ → ℕ → ℝ) {S : ℝ}
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1), p a b * x ^ a * y ^ b| ≤ S) :
    |p 1 1| ≤ LC.C_B ^ 2 * m * ℓ * S := by
  have hstep : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |∑ b ∈ Finset.range (ℓ + 1), p 1 b * y ^ b| ≤ LC.C_B * m * S := by
    intro y hy
    refine bernstein_sum_coeff_one hm (fun a => ∑ b ∈ Finset.range (ℓ + 1), p a b * y ^ b)
      fun x hx => ?_
    have heq : ∑ a ∈ Finset.range (m + 1),
          (∑ b ∈ Finset.range (ℓ + 1), p a b * y ^ b) * x ^ a =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1), p a b * x ^ a * y ^ b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    show |∑ a ∈ Finset.range (m + 1), (∑ b ∈ Finset.range (ℓ + 1), p a b * y ^ b) * x ^ a| ≤ S
    rw [heq]
    exact hp x hx y hy
  have h := bernstein_sum_coeff_one hℓ (p 1) hstep
  calc |p 1 1| ≤ LC.C_B * ℓ * (LC.C_B * m * S) := h
    _ = LC.C_B ^ 2 * m * ℓ * S := by ring

/-- **The mixed coefficient for complex coefficients** and real arguments: if `1 ≤ m`, `1 ≤ ℓ`
and `‖∑_{a ≤ m} ∑_{b ≤ ℓ} p a b x^a y^b‖ ≤ S` for all real `x, y ∈ [-1,1]`, then
`‖p 1 1‖ ≤ C_B²·m·ℓ·S`.
Route (rotation and real parts): put `u = star (p 1 1) / ‖p 1 1‖` (so `‖u‖ ≤ 1` and
`u * p 1 1 = ‖p 1 1‖`, also when `p 1 1 = 0`).  The real array `a b ↦ (u * p a b).re` has the
values `(u * ∑∑ p a b x^a y^b).re` at real `x, y` (`Complex.re_sum`, `Complex.re_mul_ofReal`,
`Complex.ofReal_pow`), which are at most `‖u‖·S ≤ S` in absolute value
(`Complex.abs_re_le_norm`); apply `bivariate_mixed_sum` and use `(u * p 1 1).re = ‖p 1 1‖`. -/
theorem bivariate_mixed_sum_complex {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (p : ℕ → ℕ → ℂ)
    {S : ℝ}
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
          p a b * (x : ℂ) ^ a * (y : ℂ) ^ b‖ ≤ S) :
    ‖p 1 1‖ ≤ LC.C_B ^ 2 * m * ℓ * S := by
  obtain ⟨u, hu, huz⟩ := Complex.exists_norm_eq_mul_self (p 1 1)
  have h : |(u * p 1 1).re| ≤ LC.C_B ^ 2 * m * ℓ * S := by
    refine bivariate_mixed_sum hm hℓ (fun a b => (u * p a b).re) fun x hx y hy => ?_
    have hterm : ∀ a b : ℕ, (u * (p a b * (x : ℂ) ^ a * (y : ℂ) ^ b)).re =
        (u * p a b).re * x ^ a * y ^ b := by
      intro a b
      have hmul : u * (p a b * (x : ℂ) ^ a * (y : ℂ) ^ b) =
          u * p a b * ((x ^ a * y ^ b : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hmul, Complex.re_mul_ofReal]
      ring
    have hre : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
          (u * p a b).re * x ^ a * y ^ b =
        (u * ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
          p a b * (x : ℂ) ^ a * (y : ℂ) ^ b).re := by
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun b _ => (hterm a b).symm
    show |∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
        (u * p a b).re * x ^ a * y ^ b| ≤ S
    rw [hre]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hu, one_mul]
    exact hp x hx y hy
  rwa [← huz, Complex.ofReal_re, abs_norm] at h

namespace TCBernstein2Aux

/-- Subtracting the ideal value `x·y`: with `δ a = [a = 1]`, the array `p a b - δ a δ b` has the
values `∑∑ p a b x^a y^b - x y` (for `1 ≤ m`, `1 ≤ ℓ`, over any commutative ring). -/
theorem sum_sub_mul_eq {R : Type*} [CommRing R] {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    (p : ℕ → ℕ → R) (x y : R) :
    ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
        (p a b - (if a = 1 then 1 else 0) * (if b = 1 then 1 else 0)) * x ^ a * y ^ b =
      ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1), p a b * x ^ a * y ^ b -
        x * y := by
  have hx : ∑ a ∈ Finset.range (m + 1), (if a = 1 then (1 : R) else 0) * x ^ a = x := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro a _ ha
      rw [if_neg ha, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hy : ∑ b ∈ Finset.range (ℓ + 1), (if b = 1 then (1 : R) else 0) * y ^ b = y := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      rw [if_neg hb, zero_mul]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hxy : x * y = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
      (if a = 1 then (1 : R) else 0) * (if b = 1 then (1 : R) else 0) * x ^ a * y ^ b := by
    calc x * y = (∑ a ∈ Finset.range (m + 1), (if a = 1 then (1 : R) else 0) * x ^ a) *
          ∑ b ∈ Finset.range (ℓ + 1), (if b = 1 then (1 : R) else 0) * y ^ b := by
          rw [hx, hy]
      _ = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
          (if a = 1 then (1 : R) else 0) * (if b = 1 then (1 : R) else 0) * x ^ a * y ^ b := by
          rw [Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hxy, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

end TCBernstein2Aux

/-- **The form of `[S2]` step 3** (ideal value `x·y` subtracted): if `1 ≤ m`, `1 ≤ ℓ` and
`|∑_{a ≤ m} ∑_{b ≤ ℓ} p a b x^a y^b - x y| ≤ S` for all `x, y ∈ [-1,1]`, then
`|p 1 1 - 1| ≤ C_B²·m·ℓ·S`.  (`bivariate_mixed_sum` for the array `p a b - [a = 1][b = 1]`.) -/
theorem bivariate_mixed_sub {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (p : ℕ → ℕ → ℝ) {S : ℝ}
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      |∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1), p a b * x ^ a * y ^ b -
        x * y| ≤ S) :
    |p 1 1 - 1| ≤ LC.C_B ^ 2 * m * ℓ * S := by
  have h := bivariate_mixed_sum hm hℓ
    (fun a b => p a b - (if a = 1 then 1 else 0) * (if b = 1 then 1 else 0)) (S := S)
    (fun x hx y hy => ((congrArg (fun t : ℝ => |t|)
      (TCBernstein2Aux.sum_sub_mul_eq hm hℓ p x y)).le).trans (hp x hx y hy))
  simpa using h

/-- **The form of `[S2]` step 3 for complex coefficients**: if `1 ≤ m`, `1 ≤ ℓ` and
`‖∑_{a ≤ m} ∑_{b ≤ ℓ} p a b x^a y^b - x y‖ ≤ S` for all real `x, y ∈ [-1,1]`, then
`‖p 1 1 - 1‖ ≤ C_B²·m·ℓ·S`.  (`bivariate_mixed_sum_complex` for the array
`p a b - [a = 1][b = 1]`.) -/
theorem bivariate_mixed_sub_complex {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (p : ℕ → ℕ → ℂ)
    {S : ℝ}
    (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      ‖∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
          p a b * (x : ℂ) ^ a * (y : ℂ) ^ b - (x : ℂ) * (y : ℂ)‖ ≤ S) :
    ‖p 1 1 - 1‖ ≤ LC.C_B ^ 2 * m * ℓ * S := by
  have h := bivariate_mixed_sum_complex hm hℓ
    (fun a b => p a b - (if a = 1 then 1 else 0) * (if b = 1 then 1 else 0)) (S := S)
    (fun x hx y hy => ((congrArg (fun t : ℂ => ‖t‖)
      (TCBernstein2Aux.sum_sub_mul_eq hm hℓ p (x : ℂ) (y : ℂ))).le).trans (hp x hx y hy))
  simpa using h

/-! ### Two variables: `ℝ[X][Y]` -/

/-- **A bivariate polynomial as a coefficient array**: if every coefficient `E.coeff j ∈ ℝ[X]`
has `natDegree ≤ m` and `E.natDegree ≤ ℓ`, then
`E(x, y) = ∑_{a ≤ m} ∑_{b ≤ ℓ} (E.coeff b).coeff a · x^a y^b`
(`eval_eq_sum_range'` in `y`, then in `x`, and `Finset.sum_comm`). -/
theorem evalEval_eq_sum_range {m ℓ : ℕ} (E : ℝ[X][Y]) (hx : ∀ j, (E.coeff j).natDegree ≤ m)
    (hy : E.natDegree ≤ ℓ) (x y : ℝ) :
    E.evalEval x y = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (ℓ + 1),
      (E.coeff b).coeff a * x ^ a * y ^ b := by
  rw [Polynomial.evalEval, eval_eq_sum_range' (p := E) (n := ℓ + 1) (Nat.lt_succ_of_le hy),
    eval_finsetSum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eval_mul, eval_pow, eval_C,
    eval_eq_sum_range' (p := E.coeff b) (n := m + 1) (Nat.lt_succ_of_le (hx b)), Finset.sum_mul]

/-- **Bivariate Bernstein inequality for the mixed coefficient** (the plan's `bivariate_mixed`):
for `E : ℝ[X][Y]` of degree `≤ m` in `x` (every `E.coeff j` has `natDegree ≤ m`) and `≤ ℓ` in
`y` (`E.natDegree ≤ ℓ`), with `|E(x, y)| ≤ S` on `[-1,1]²`, the coefficient of `x y` satisfies
`|(E.coeff 1).coeff 1| ≤ C_B²·m·ℓ·S`.  If `m = 0` or `ℓ = 0` the coefficient vanishes;
otherwise this is `bivariate_mixed_sum` for the array `a b ↦ (E.coeff b).coeff a`
(`evalEval_eq_sum_range`). -/
theorem bivariate_mixed {m ℓ : ℕ} {S : ℝ} (E : ℝ[X][Y])
    (hx : ∀ j, (E.coeff j).natDegree ≤ m) (hy : E.natDegree ≤ ℓ)
    (hS : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ y ∈ Set.Icc (-1 : ℝ) 1, |E.evalEval x y| ≤ S) :
    |(E.coeff 1).coeff 1| ≤ LC.C_B ^ 2 * m * ℓ * S := by
  rcases Nat.lt_or_ge m 1 with hm | hm
  · have h0 : (E.coeff 1).coeff 1 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by have := hx 1; omega)
    obtain rfl : m = 0 := by omega
    rw [h0]
    simp
  rcases Nat.lt_or_ge ℓ 1 with hℓ | hℓ
  · have h0 : E.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    obtain rfl : ℓ = 0 := by omega
    rw [h0]
    simp
  exact bivariate_mixed_sum hm hℓ (fun a b => (E.coeff b).coeff a) fun x hx' y hy' =>
    ((congrArg (fun t : ℝ => |t|) (evalEval_eq_sum_range E hx hy x y)).symm.le).trans
      (hS x hx' y hy')

end Indefinite.TC
